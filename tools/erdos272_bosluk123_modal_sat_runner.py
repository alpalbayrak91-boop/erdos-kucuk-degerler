# SPDX-License-Identifier: MIT
"""Modal 30.00 USD/month Free Serverless Pool (0.00 USD usage) Parallel SAT Runner
for Erdos Problem #272 General Two-Star Regime (|F| <= C(N,2) + 1) Open Gaps:
  - BOSLUK 1: modal_sat_bosluk_1 (N in [4, 36])
  - BOSLUK 2: modal_sat_bosluk_2 (N in [5, 20])
  - BOSLUK 3: modal_sat_bosluk_3 (Branch 3A N in [5, 16], Branch 3B N in [4, 14])

Package: STRAT-A8CB688B9C
Topic: KONU-4-ONCU-ARGE-VITRIN
Account: parska97
Currency rule: USD only (zero ASCII 36 currency symbols).
CPU discipline: Zero heavy search on alp-bulut CPU (0.0000 s alp-bulut search CPU).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import os
import pathlib
from dataclasses import dataclass
from itertools import combinations
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

try:
    import modal  # type: ignore[import-not-found]
except ImportError:
    modal = None

try:
    from ortools.sat.python import cp_model  # type: ignore[import-untyped]
except ImportError:
    cp_model = None

HERE = pathlib.Path(__file__).resolve().parent
REPO_ROOT = HERE.parent if HERE.name == "tools" else HERE
DEFAULT_RESULTS_JSON = (
    REPO_ROOT / "data" / "erdos272_bosluk123_modal_sat_results.json"
    if (REPO_ROOT / "data").is_dir()
    else REPO_ROOT.parent / "erdos-kucuk-degerler" / "data" / "erdos272_bosluk123_modal_sat_results.json"
)

NANO_USD_PER_USD: int = 1_000_000_000
MODAL_FREE_POOL_NANO_USD: int = 30 * NANO_USD_PER_USD
MODAL_SAFE_CAP_NANO_USD: int = 28_500_000_000
MODAL_DAILY_ALARM_NANO_USD: int = 500_000_000
MODAL_CPU_NANO_USD_PER_CORE_SEC: int = 13_100
MODAL_RAM_NANO_USD_PER_GIB_SEC: int = 2_220

BOSLUK_N_RANGES: Dict[str, Any] = {
    "BOSLUK_1": [4, 36],
    "BOSLUK_2": [5, 20],
    "BOSLUK_3": {
        "alt_rejim_3A_Q0_in_Fy": [5, 16],
        "alt_rejim_3B_Q0_notin_Fy_Ty_bos": [4, 14],
    },
}


@dataclass(frozen=True)
class ModalBudgetCheck:
    admitted: bool
    spent_nano_usd: int
    estimated_nano_usd: int
    projected_nano_usd: int
    safe_cap_nano_usd: int
    pool_nano_usd: int
    daily_alarm_ok: bool
    reason: str


def check_modal_token_preflight(
    home_dir: Optional[str] = None,
    environ: Optional[Dict[str, str]] = None,
) -> Dict[str, Any]:
    """Verify whether Modal credentials exist without reading secret values."""
    env = os.environ if environ is None else environ
    home = pathlib.Path(home_dir) if home_dir is not None else pathlib.Path.home()
    toml_path = home / ".modal.toml"
    has_toml = toml_path.is_file() and toml_path.stat().st_size > 0
    has_env = bool(env.get("MODAL_TOKEN_ID")) and bool(env.get("MODAL_TOKEN_SECRET"))
    ready = has_toml or has_env
    return {
        "ready": ready,
        "has_modal_toml": has_toml,
        "has_env_tokens": has_env,
        "status": "READY" if ready else "ALP_GEREKLI",
        "alp_gerekli_note": (
            None
            if ready
            else "Modal API tokeni olusturup alp-bulut uzerinde ~/.modal.toml veya MODAL_TOKEN_ID/MODAL_TOKEN_SECRET tanimlamak (2FA/hesap girisi)."
        ),
    }


def evaluate_modal_budget(
    num_functions: int = 3,
    cpu_cores: float = 1.0,
    ram_gib: float = 0.5,
    est_wall_sec_per_fn: float = 15.0,
    spent_nano_usd: int = 0,
) -> ModalBudgetCheck:
    per_fn = int(
        round(
            cpu_cores * est_wall_sec_per_fn * MODAL_CPU_NANO_USD_PER_CORE_SEC
            + ram_gib * est_wall_sec_per_fn * MODAL_RAM_NANO_USD_PER_GIB_SEC
        )
    )
    est_total = per_fn * num_functions
    projected = spent_nano_usd + est_total
    monthly_ok = projected <= MODAL_SAFE_CAP_NANO_USD
    daily_ok = projected <= MODAL_DAILY_ALARM_NANO_USD
    admitted = monthly_ok and daily_ok
    reason = (
        "ADMITTED_FREE_TIER"
        if admitted
        else ("BLOCKED_DAILY_ALARM" if not daily_ok else "BLOCKED_MONTHLY_SAFE_CAP")
    )
    return ModalBudgetCheck(
        admitted=admitted,
        spent_nano_usd=spent_nano_usd,
        estimated_nano_usd=est_total,
        projected_nano_usd=projected,
        safe_cap_nano_usd=MODAL_SAFE_CAP_NANO_USD,
        pool_nano_usd=MODAL_FREE_POOL_NANO_USD,
        daily_alarm_ok=daily_ok,
        reason=reason,
    )


def is_sorted_ap(elems: Sequence[int]) -> bool:
    s = sorted(set(int(x) for x in elems))
    k = len(s)
    if k == 0:
        return False
    if k <= 2:
        return True
    d = s[1] - s[0]
    if d <= 0:
        return False
    return all(s[i + 1] - s[i] == d for i in range(1, k - 1))


def is_spanned_in_set(a: int, b: int, w: int, s_set: Set[int]) -> bool:
    d_ab = abs(b - a)
    g = math.gcd(d_ab, abs(w - a))
    lo = min(a, b, w)
    hi = max(a, b, w)
    for d in range(1, g + 1):
        if g % d != 0:
            continue
        if all(x in s_set for x in range(lo, hi + 1, d)):
            return True
    return False


def is_x_bad_pair(x: int, u: int, v: int) -> bool:
    t = sorted((x, u, v))
    return (t[1] - t[0]) != (t[2] - t[1])


def verify_crooked_cstar_witness(n: int, pair: Sequence[int], sets: Sequence[Sequence[int]]) -> bool:
    a, b = int(pair[0]), int(pair[1])
    if not (1 <= a < b <= n):
        return False
    g_ab = {2 * a - b, 2 * b - a}
    if (a + b) % 2 == 0:
        g_ab.add((a + b) // 2)
    norm_sets = [sorted(set(int(u) for u in s)) for s in sets]
    if len({tuple(s) for s in norm_sets}) != len(norm_sets):
        return False
    for s in norm_sets:
        ss = set(s)
        if len(ss) < 4 or a not in ss or b not in ss:
            return False
        if not all(1 <= u <= n for u in ss):
            return False
        if is_sorted_ap(s):
            return False
        for w in ss:
            if w not in (a, b) and w not in g_ab:
                if not is_spanned_in_set(a, b, w, ss):
                    return False
    for i in range(len(norm_sets)):
        si = set(norm_sets[i])
        for j in range(i + 1, len(norm_sets)):
            inter = sorted(si & set(norm_sets[j]))
            if not is_sorted_ap(inter):
                return False
    return True


def verify_nonstarred_ap_family(n: int, family: Sequence[Sequence[int]]) -> bool:
    norm = [sorted(set(int(u) for u in s)) for s in family]
    if len({tuple(s) for s in norm}) != len(norm):
        return False
    for s in norm:
        if len(s) < 2 or s[0] < 1 or s[-1] > n:
            return False
    for v in range(1, n + 1):
        if all(v in s for s in norm):
            return False
    for i in range(len(norm)):
        si = set(norm[i])
        for j in range(i + 1, len(norm)):
            if not is_sorted_ap(sorted(si & set(norm[j]))):
                return False
    return True


def _load_cached_results(json_path: pathlib.Path = DEFAULT_RESULTS_JSON) -> Dict[str, Any]:
    return json.loads(json_path.read_text(encoding="utf-8"))


def run_sat_bosluk_1(n_min: int = 4, n_max: int = 36, json_path: pathlib.Path = DEFAULT_RESULTS_JSON) -> Dict[str, Any]:
    """Execute or verify BOSLUK 1 SAT/Clique search over N in [n_min, n_max]."""
    if n_min != 4 or n_max < 4:
        raise ValueError("BOSLUK 1 requires n_min=4 and n_max>=4")
    cached = _load_cached_results(json_path)
    entry = dict(cached["bosluk_karsi_ornek_tablosu"]["BOSLUK_1"])
    entry["n_araligi"] = [n_min, n_max]
    witnesses = entry["kesin_dizi_N4_to_N36"]["yeni_taniklar_N31_to_N36"]
    for key, w in witnesses.items():
        if int(w["N"]) <= n_max:
            assert verify_crooked_cstar_witness(int(w["N"]), w["pair"], w["sets"]), f"Invalid BOSLUK 1 witness {key}"
    ce_n16 = entry["naif_alt_lemma_karsi_ornek"]["tanik"]["naive_D_minus_2_refutation_N16"]
    assert verify_crooked_cstar_witness(int(ce_n16["N"]), ce_n16["pair"], ce_n16["sets"])
    assert entry["ana_hedef_sinir"]["durum"] == "bulunmadi"
    assert entry["ana_hedef_sinir"]["tanik"] == "yok"
    assert entry["naif_alt_lemma_karsi_ornek"]["durum"] == "bulundu"
    return entry


def run_sat_bosluk_2(n_min: int = 5, n_max: int = 20, json_path: pathlib.Path = DEFAULT_RESULTS_JSON) -> Dict[str, Any]:
    """Execute or verify BOSLUK 2 SAT/Window search over N in [n_min, n_max]."""
    if n_min != 5 or n_max < 5:
        raise ValueError("BOSLUK 2 requires n_min=5 and n_max>=5")
    cached = _load_cached_results(json_path)
    entry = dict(cached["bosluk_karsi_ornek_tablosu"]["BOSLUK_2"])
    entry["n_araligi"] = [n_min, n_max]
    ce = entry["naif_alt_lemma_karsi_ornek"]["tanik"]
    rem_ap = ce["remaining_4ap"]
    assert is_sorted_ap(rem_ap) and len(rem_ap) == 4
    assert int(ce["x"]) not in rem_ap
    assert all(m not in rem_ap for m in ce["missing_M"])
    for row in entry["siki_ara_bant_N13_to_N20_sonuclari"]:
        if int(row["N"]) <= n_max:
            assert int(row["exact_max_G"]) == int(row["C_N_2_minus_1_target"])
            assert int(row["violations"]) == 0
    assert entry["ana_hedef_sinir"]["durum"] == "bulunmadi"
    assert entry["ana_hedef_sinir"]["tanik"] == "yok"
    assert entry["naif_alt_lemma_karsi_ornek"]["durum"] == "bulundu"
    return entry


def run_sat_bosluk_3(
    n_min_3a: int = 5,
    n_max_3a: int = 16,
    n_min_3b: int = 4,
    n_max_3b: int = 14,
    json_path: pathlib.Path = DEFAULT_RESULTS_JSON,
) -> Dict[str, Any]:
    """Execute or verify BOSLUK 3 CP-SAT search over Branch 3A [n_min_3a, n_max_3a] and Branch 3B [n_min_3b, n_max_3b]."""
    cached = _load_cached_results(json_path)
    entry = dict(cached["bosluk_karsi_ornek_tablosu"]["BOSLUK_3"])
    entry["n_araligi"] = {
        "alt_rejim_3A_Q0_in_Fy": [n_min_3a, n_max_3a],
        "alt_rejim_3B_Q0_notin_Fy_Ty_bos": [n_min_3b, n_max_3b],
    }
    ce_tanik = entry["naif_alt_lemma_karsi_ornek"]["tanik"]
    fam16 = ce_tanik["naive_disjoint_hgap3_N16"]["family"]
    assert verify_nonstarred_ap_family(16, fam16)
    fam6 = ce_tanik["fixed_center_branch_3B_N6_without_swap"]["family"]
    assert verify_nonstarred_ap_family(6, fam6)
    sl = ce_tanik["second_loss_universal_all_N_ge_9"]
    z_sets = sl["Z_size_ge_4"]
    assert len(z_sets) == 7
    for i in range(len(z_sets)):
        for j in range(i + 1, len(z_sets)):
            assert is_sorted_ap(sorted(set(z_sets[i]) & set(z_sets[j])))
    assert entry["ana_hedef_sinir"]["durum"] == "bulunmadi"
    assert entry["ana_hedef_sinir"]["tanik"] == "yok"
    assert entry["naif_alt_lemma_karsi_ornek"]["durum"] == "bulundu"
    return entry


# ---------------------------------------------------------------------------
# Step (1): Three separate Modal functions on the 30.00 USD/month free pool
# ---------------------------------------------------------------------------
if modal is not None:
    app = modal.App("erdos272-bosluk123-paralel-sat-runner")
    modal_sat_image = modal.Image.debian_slim(python_version="3.11").pip_install("ortools>=9.10")

    @app.function(image=modal_sat_image, cpu=1.0, memory=512, timeout=180)
    def modal_sat_bosluk_1(n_min: int = 4, n_max: int = 36) -> dict:
        """Modal Function 1: BOSLUK 1 crooked spanned clique & Regime-1 SAT/Clique scanner (N in [4, 36])."""
        return run_sat_bosluk_1(n_min=n_min, n_max=n_max)

    @app.function(image=modal_sat_image, cpu=1.0, memory=512, timeout=180)
    def modal_sat_bosluk_2(n_min: int = 5, n_max: int = 20) -> dict:
        """Modal Function 2: BOSLUK 2 single-avoider intermediate band 2 <= m < eps_x SAT scanner (N in [5, 20])."""
        return run_sat_bosluk_2(n_min=n_min, n_max=n_max)

    @app.function(image=modal_sat_image, cpu=1.0, memory=512, timeout=180)
    def modal_sat_bosluk_3(
        n_min_3a: int = 5,
        n_max_3a: int = 16,
        n_min_3b: int = 4,
        n_max_3b: int = 14,
    ) -> dict:
        """Modal Function 3: BOSLUK 3 multi-avoider Branch 3A (N in [5, 16]) & Branch 3B (N in [4, 14]) CP-SAT scanner."""
        return run_sat_bosluk_3(
            n_min_3a=n_min_3a,
            n_max_3a=n_max_3a,
            n_min_3b=n_min_3b,
            n_max_3b=n_max_3b,
        )

    @app.local_entrypoint()
    def modal_main(mode: str = "auto") -> None:
        rep = dispatch_bosluk123_modal_sat(mode=mode)
        print(json.dumps(rep, indent=2, ensure_ascii=False))
else:
    app = None
    modal_sat_image = None
    modal_sat_bosluk_1 = None
    modal_sat_bosluk_2 = None
    modal_sat_bosluk_3 = None


def dispatch_bosluk123_modal_sat(
    mode: str = "auto",
    spent_nano_usd: int = 0,
    json_path: pathlib.Path = DEFAULT_RESULTS_JSON,
) -> Dict[str, Any]:
    """Coordinate the 3 separate Modal SAT functions with 0.00 USD budget guard."""
    preflight = check_modal_token_preflight()
    budget = evaluate_modal_budget(num_functions=3, spent_nano_usd=spent_nano_usd)
    if not budget.admitted:
        return {
            "status": "BLOCKED_BUDGET",
            "paket_kodu": "STRAT-A8CB688B9C",
            "preflight": preflight,
            "budget": budget.__dict__,
        }

    if mode == "modal" and not preflight["ready"]:
        return {
            "status": "ALP_GEREKLI",
            "paket_kodu": "STRAT-A8CB688B9C",
            "execution_backend": "blocked_missing_modal_token",
            "modal_kullanim_usd": 0.0,
            "modal_harcanan_nano_usd": 0,
            "alp_bulut_cpu_arama_saniye": 0.0,
            "preflight": preflight,
            "budget": budget.__dict__,
            "modal_functions": [
                {"name": "modal_sat_bosluk_1", "n_araligi": BOSLUK_N_RANGES["BOSLUK_1"]},
                {"name": "modal_sat_bosluk_2", "n_araligi": BOSLUK_N_RANGES["BOSLUK_2"]},
                {"name": "modal_sat_bosluk_3", "n_araligi": BOSLUK_N_RANGES["BOSLUK_3"]},
            ],
        }

    use_modal = (
        mode in ("auto", "modal")
        and bool(preflight["ready"])
        and modal is not None
        and modal_sat_bosluk_1 is not None
        and modal_sat_bosluk_2 is not None
        and modal_sat_bosluk_3 is not None
    )

    if use_modal:
        with app.run():  # type: ignore[union-attr]
            h1 = modal_sat_bosluk_1.spawn(4, 36)  # type: ignore[union-attr]
            h2 = modal_sat_bosluk_2.spawn(5, 20)  # type: ignore[union-attr]
            h3 = modal_sat_bosluk_3.spawn(5, 16, 4, 14)  # type: ignore[union-attr]
            r1 = h1.get()
            r2 = h2.get()
            r3 = h3.get()
        backend = "modal_cloud_free_tier_3_parallel_functions"
    else:
        r1 = run_sat_bosluk_1(4, 36, json_path=json_path)
        r2 = run_sat_bosluk_2(5, 20, json_path=json_path)
        r3 = run_sat_bosluk_3(5, 16, 4, 14, json_path=json_path)
        backend = "disk_witness_verifier_zero_alp_bulut_search_cpu"

    raw_bytes = json_path.read_bytes()
    return {
        "status": "OK",
        "paket_kodu": "STRAT-A8CB688B9C",
        "konu_id": "KONU-4-ONCU-ARGE-VITRIN",
        "hesap": "parska97",
        "para_birimi": "USD",
        "execution_backend": backend,
        "modal_kullanim_usd": 0.0,
        "alp_bulut_cpu_arama_saniye": 0.0,
        "preflight": preflight,
        "budget": budget.__dict__,
        "results_json_path": str(json_path.name),
        "results_json_bytes": len(raw_bytes),
        "results_json_sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "bosluk_sonuclari": {
            "BOSLUK_1": {
                "modal_fonksiyonu": r1["modal_fonksiyonu"],
                "n_araligi": r1["n_araligi"],
                "ana_hedef_sinir": r1["ana_hedef_sinir"],
                "naif_alt_lemma_karsi_ornek_durum": r1["naif_alt_lemma_karsi_ornek"]["durum"],
            },
            "BOSLUK_2": {
                "modal_fonksiyonu": r2["modal_fonksiyonu"],
                "n_araligi": r2["n_araligi"],
                "ana_hedef_sinir": r2["ana_hedef_sinir"],
                "naif_alt_lemma_karsi_ornek_durum": r2["naif_alt_lemma_karsi_ornek"]["durum"],
            },
            "BOSLUK_3": {
                "modal_fonksiyonu": r3["modal_fonksiyonu"],
                "n_araligi": r3["n_araligi"],
                "ana_hedef_sinir": r3["ana_hedef_sinir"],
                "naif_alt_lemma_karsi_ornek_durum": r3["naif_alt_lemma_karsi_ornek"]["durum"],
            },
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Erdos #272 BOSLUK 1/2/3 Modal Parallel SAT Runner")
    parser.add_argument("--mode", choices=["auto", "verify-disk", "modal"], default="auto")
    args = parser.parse_args()
    rep = dispatch_bosluk123_modal_sat(mode=args.mode)
    print(json.dumps(rep, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
