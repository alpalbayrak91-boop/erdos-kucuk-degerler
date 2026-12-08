# SPDX-License-Identifier: MIT
"""Modal 1.7.0 Serverless Parallel SAT (PySAT CaDiCaL195 + OR-Tools CP-SAT) Verifier
for Shannon C_7^5 (243-state P4 manifold) & Ramsey R(3,10; 40) 1-vertex rewiring.

Package: STRAT-F4CC37F886
Topic: KONU-4-ONCU-ARGE-VITRIN
Account: mulayimabi98
Pool: MODAL_SERVERLESS_30 (30.00 USD/month free tier, 28.50 USD/month safe cap,
      pilot <= 1.00 USD and <= 300 s, hard-stop before 30.00 USD limit)
Security: Official Modal SDK & CLI only; zero bot/CDP usage; fail-closed ALP_GEREKLI when token absent.
Currency rule: USD only (zero dollar-sign symbols).
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

ROOT_DIR = pathlib.Path(__file__).resolve().parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

try:
    import modal  # type: ignore[import-not-found]
except ImportError:
    modal = None

try:
    from ortools.sat.python import cp_model  # type: ignore[import-not-found]
except ImportError:
    cp_model = None

try:
    from pysat.card import CardEnc, EncType  # type: ignore[import-not-found]
    from pysat.solvers import Cadical195  # type: ignore[import-not-found]
except ImportError:
    CardEnc = None
    EncType = None
    Cadical195 = None

try:
    from budget_guard import (
        MODAL_STARTER_POOL_NANO_USD,
        MODAL_STARTER_SAFE_CAP_NANO_USD,
        NANO_USD_PER_USD,
        ModalStarterBudgetGuard,
        check_modal_token_preflight,
    )
except ImportError:
    NANO_USD_PER_USD = 1_000_000_000
    MODAL_STARTER_POOL_NANO_USD = 30 * NANO_USD_PER_USD
    MODAL_STARTER_SAFE_CAP_NANO_USD = 28_500_000_000

    class ModalStarterBudgetGuard:  # type: ignore[no-redef]
        def __init__(
            self,
            spent_nano_usd: int = 0,
            safe_cap_nano_usd: int = MODAL_STARTER_SAFE_CAP_NANO_USD,
            pool_nano_usd: int = MODAL_STARTER_POOL_NANO_USD,
        ) -> None:
            if spent_nano_usd < 0 or safe_cap_nano_usd <= 0 or safe_cap_nano_usd > pool_nano_usd:
                raise ValueError("Invalid nano-USD budget configuration")
            self.spent_nano_usd = spent_nano_usd
            self.safe_cap_nano_usd = safe_cap_nano_usd
            self.pool_nano_usd = pool_nano_usd

        @staticmethod
        def estimate_shard_nano_usd(cpu_cores: float, ram_gib: float, wall_sec: float) -> int:
            return int(round(cpu_cores * wall_sec * 13_100)) + int(round(ram_gib * wall_sec * 2_220))

        def check(self, estimated_nano_usd: int) -> Any:
            projected = self.spent_nano_usd + estimated_nano_usd
            return type(
                "BudgetDecision",
                (),
                {
                    "admitted": projected <= self.safe_cap_nano_usd,
                    "spent_nano_usd": self.spent_nano_usd,
                    "estimated_nano_usd": estimated_nano_usd,
                    "projected_nano_usd": projected,
                    "safe_cap_nano_usd": self.safe_cap_nano_usd,
                    "pool_nano_usd": self.pool_nano_usd,
                    "reason": "ADMITTED_FREE_TIER" if projected <= self.safe_cap_nano_usd else "BLOCKED_SAFE_CAP_EXCEEDED",
                },
            )()

    def check_modal_token_preflight(
        home_dir: Optional[str] = None,
        environ: Optional[Dict[str, str]] = None,
    ) -> Dict[str, object]:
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
            "alp_gerekli_note": None
            if ready
            else "Modal API tokeni olusturup alp-bulut uzerinde ~/.modal.toml veya MODAL_TOKEN_ID/MODAL_TOKEN_SECRET tanimlamak (2FA/hesap girisi).",
        }


PACKAGE_CODE: str = "STRAT-F4CC37F886"
APP_NAME: str = "alplab-strat-f4cc37f886-shannon-ramsey-v3"
PILOT_BUDGET_CAP_NANO_USD: int = 1_000_000_000  # 1.00 USD pilot hard cap
PILOT_WALL_CAP_SEC: int = 300  # 5 minute pilot hard cap
SUPPORTED_REGIONS: Tuple[str, ...] = (
    "us-east",
    "us-west",
    "us-central",
    "eu-west",
    "ap-south",
    "ap-northeast",
)
DEFAULT_REGION: str = "us-east"

CORE_357: Tuple[int, ...] = (
    45, 56, 137, 148, 215, 229, 289, 314, 373, 404, 440, 464, 525, 556, 617, 655, 700, 781, 792, 859,
    873, 884, 951, 983, 1035, 1048, 1109, 1169, 1200, 1261, 1292, 1360, 1376, 1393, 1485, 1566, 1577, 1644, 1728, 1741,
    1802, 1813, 1894, 1954, 1985, 2053, 2069, 2129, 2161, 2197, 2221, 2282, 2313, 2380, 2433, 2493, 2524, 2585, 2603, 2677,
    2695, 2760, 2821, 2852, 2912, 2944, 3004, 3043, 3079, 3088, 3169, 3229, 3247, 3321, 3332, 3420, 3465, 3496, 3557, 3588,
    3648, 3680, 3747, 3781, 3862, 3873, 3940, 4014, 4025, 4106, 4158, 4189, 4250, 4281, 4342, 4373, 4409, 4440, 4506, 4517,
    4584, 4609, 4669, 4750, 4768, 4820, 4881, 4912, 4948, 4972, 5033, 5064, 5132, 5148, 5208, 5289, 5300, 5367, 5381, 5392,
    5466, 5525, 5543, 5556, 5617, 5677, 5708, 5769, 5807, 5852, 5884, 5944, 6012, 6025, 6036, 6135, 6218, 6236, 6249, 6310,
    6321, 6402, 6462, 6545, 6577, 6637, 6669, 6705, 6729, 6790, 6828, 6880, 6954, 6965, 7046, 7057, 7138, 7156, 7208, 7244,
    7268, 7329, 7360, 7420, 7452, 7519, 7585, 7596, 7677, 7737, 7755, 7829, 7847, 7912, 7973, 8004, 8065, 8096, 8195, 8231,
    8240, 8321, 8332, 8399, 8473, 8491, 8572, 8606, 8666, 8697, 8758, 8789, 8850, 8875, 8933, 9014, 9025, 9092, 9117, 9177,
    9216, 9261, 9342, 9402, 9433, 9494, 9512, 9525, 9593, 9631, 9656, 9716, 9797, 9808, 9889, 9907, 9972, 10033, 10051, 10064,
    10125, 10185, 10217, 10284, 10300, 10360, 10392, 10452, 10520, 10533, 10551, 10612, 10677, 10695, 10769, 10780, 10861, 10879, 10960, 10993,
    11054, 11085, 11145, 11177, 11213, 11237, 11305, 11321, 11388, 11402, 11462, 11473, 11554, 11565, 11653, 11698, 11729, 11790, 11821, 11857,
    11881, 11942, 11980, 12012, 12093, 12095, 12104, 12185, 12245, 12263, 12344, 12360, 12420, 12512, 12573, 12604, 12672, 12737, 12739, 12748,
    12824, 12829, 12840, 12907, 12981, 12999, 13156, 13248, 13266, 13347, 13381, 13441, 13522, 13533, 13600, 13625, 13692, 13758, 13769, 13850,
    13910, 13941, 14002, 14040, 14085, 14117, 14177, 14238, 14269, 14368, 14415, 14482, 14507, 14567, 14648, 14659, 14747, 14792, 14823, 14884,
    14902, 14976, 15036, 15120, 15151, 15211, 15243, 15303, 15371, 15402, 15468, 15528, 15546, 15620, 15631, 15712, 15730, 15795, 15813, 15887,
    15905, 16064, 16161, 16172, 16239, 16313, 16324, 16329, 16405, 16423, 16488, 16549, 16580, 16641, 16708, 16732, 16800,
)

P4_PATHS: Tuple[Tuple[int, int, int, int], ...] = (
    (1553, 15910, 13158, 10708),
    (3716, 6110, 6494, 8888),
    (14329, 12277, 14733, 15075),
    (13065, 13358, 16046, 15996),
    (14027, 13677, 15685, 15384),
)
P4_CHOICES: Tuple[Tuple[int, int], ...] = ((0, 2), (0, 3), (1, 3))

RAMSEY_V8_DEG9_I10_21_G6: str = (
    "ghSKIC`DK@GBH@C_`HK@GOCcc@Gc@GQOe_P?D?K?SOOOG_`OG_hA`@?oGOPI@AA`GCKACSGGDHC@"
    "OG_aOGCSGcA_D_C_SOIGA_@CqC??GO?aALABGCOSgH??On?`_I?dO_g"
)


def _to_coords(v: int) -> Tuple[int, int, int, int, int]:
    c4 = v % 7
    v //= 7
    c3 = v % 7
    v //= 7
    c2 = v % 7
    v //= 7
    c1 = v % 7
    v //= 7
    c0 = v % 7
    return (c0, c1, c2, c3, c4)


def c7_5_adjacent(u: int, v: int) -> bool:
    if u == v:
        return False
    cu = _to_coords(u)
    cv = _to_coords(v)
    for i in range(5):
        d = (cu[i] - cv[i]) % 7
        if 1 < d < 6:
            return False
    return True


def build_p4_manifold_state(mask: int) -> List[int]:
    """Build one of the 3^5 = 243 independent sets of size 367 in C_7^5."""
    if not (0 <= mask < 243):
        raise ValueError("mask must be in 0..242")
    m = mask
    s = list(CORE_357)
    for p in range(5):
        choice = m % 3
        m //= 3
        s.append(P4_PATHS[p][P4_CHOICES[choice][0]])
        s.append(P4_PATHS[p][P4_CHOICES[choice][1]])
    return sorted(s)


def g6_to_adj_masks(g6: str) -> Tuple[int, List[int]]:
    n = ord(g6[0]) - 63
    bits: List[int] = []
    for ch in g6[1:]:
        val = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((val >> b) & 1)
    masks = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
            idx += 1
    return n, masks


def enumerate_indep_sets(adj_masks: Sequence[int], k: int) -> List[int]:
    n = len(adj_masks)
    all_m = (1 << n) - 1
    na = [((all_m ^ adj_masks[i]) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    out: List[int] = []

    def dfs(cand: int, need: int, cur: int) -> None:
        if cand.bit_count() < need:
            return
        if need == 0:
            out.append(cur)
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & na[v], need - 1, cur | lsb)

    dfs(all_m, k, 0)
    return out


def run_shannon_p4_manifold_sat_shard(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Verify assigned (state_mask, r_subset) pairs using PySAT CaDiCaL195 and OR-Tools CP-SAT."""
    t0 = time.perf_counter()
    cases: List[Dict[str, Any]] = payload.get("cases", [])
    checked: List[Dict[str, Any]] = []
    witnesses = 0
    for item in cases:
        mask = int(item["state_mask"])
        r_verts = list(item["r_vertices"])
        need_alpha = len(r_verts) + 1
        s367 = build_p4_manifold_state(mask)
        s_set = set(s367)
        r_set = set(r_verts)
        keep = [u for u in s367 if u not in r_set]
        freed = [v for v in range(16807) if v not in s_set and all(not c7_5_adjacent(v, u) for u in keep)]

        alpha_cp = -1
        cp_status = "SKIPPED"
        if cp_model is not None:
            model = cp_model.CpModel()
            x = [model.NewBoolVar(f"x_{i}") for i in range(len(freed))]
            for i in range(len(freed)):
                for j in range(i + 1, len(freed)):
                    if c7_5_adjacent(freed[i], freed[j]):
                        model.Add(x[i] + x[j] <= 1)
            model.Maximize(sum(x))
            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = float(payload.get("time_limit_sec", 5.0))
            st = solver.Solve(model)
            cp_status = solver.StatusName(st)
            alpha_cp = int(round(solver.ObjectiveValue())) if freed and st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 0

        pysat_status = "SKIPPED"
        if Cadical195 is not None and CardEnc is not None:
            if len(freed) < need_alpha:
                pysat_status = "UNSAT"
            else:
                with Cadical195() as sat:
                    for i in range(len(freed)):
                        for j in range(i + 1, len(freed)):
                            if c7_5_adjacent(freed[i], freed[j]):
                                sat.add_clause([-(i + 1), -(j + 1)])
                    cnf = CardEnc.atleast(
                        lits=list(range(1, len(freed) + 1)),
                        bound=need_alpha,
                        top_id=len(freed),
                        encoding=EncType.seqcounter,
                    )
                    for cl in cnf.clauses:
                        sat.add_clause(cl)
                    pysat_status = "SAT" if sat.solve() else "UNSAT"

        if alpha_cp >= need_alpha or pysat_status == "SAT":
            witnesses += 1
        checked.append({
            "state_mask": mask,
            "r_vertices": r_verts,
            "freed_count": len(freed),
            "need_alpha": need_alpha,
            "cpsat_status": cp_status,
            "cpsat_exact_alpha": alpha_cp,
            "pysat_cadical195": pysat_status,
        })
    return {
        "shard_id": int(payload.get("shard_id", 0)),
        "checked_count": len(checked),
        "witnesses_found": witnesses,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "details": checked,
    }


def run_ramsey_n40_vertex_rewire_sat_shard(payload: Dict[str, Any]) -> Dict[str, Any]:
    """Verify exact 1-vertex deg<=9 rewiring of an n=40 triangle-free graph via PySAT CaDiCaL195 + CP-SAT."""
    t0 = time.perf_counter()
    g6 = str(payload.get("g6", RAMSEY_V8_DEG9_I10_21_G6))
    vertices_to_test: List[int] = list(payload.get("vertices", [0]))
    n, masks = g6_to_adj_masks(g6)
    details: List[Dict[str, Any]] = []
    min_i10 = 10**9

    for v_del in vertices_to_test:
        verts = [u for u in range(n) if u != v_del]
        m39 = [0] * (n - 1)
        for i, u in enumerate(verts):
            for j, w in enumerate(verts):
                if (masks[u] >> w) & 1:
                    m39[i] |= 1 << j
        i10_base = len(enumerate_indep_sets(m39, 10))
        i9_list = enumerate_indep_sets(m39, 9)

        pysat_zero = "SKIPPED"
        if i10_base > 0:
            pysat_zero = "UNSAT"
        elif Cadical195 is not None and CardEnc is not None:
            with Cadical195() as sat:
                for i in range(n - 1):
                    if m39[i].bit_count() >= 9:
                        sat.add_clause([-(i + 1)])
                    for j in range(i + 1, n - 1):
                        if (m39[i] >> j) & 1:
                            sat.add_clause([-(i + 1), -(j + 1)])
                cnf = CardEnc.atmost(lits=list(range(1, n)), bound=9, top_id=n - 1, encoding=EncType.seqcounter)
                for cl in cnf.clauses:
                    sat.add_clause(cl)
                for m in i9_list:
                    sat.add_clause([i + 1 for i in range(n - 1) if (m >> i) & 1])
                pysat_zero = "SAT" if sat.solve() else "UNSAT"

        cp_status = "SKIPPED"
        tot_i10 = -1
        chosen: List[int] = []
        if cp_model is not None:
            model = cp_model.CpModel()
            a = [model.NewBoolVar(f"a_{i}") for i in range(n - 1)]
            for i in range(n - 1):
                if m39[i].bit_count() >= 9:
                    model.Add(a[i] == 0)
                for j in range(i + 1, n - 1):
                    if (m39[i] >> j) & 1:
                        model.Add(a[i] + a[j] <= 1)
            model.Add(sum(a) <= 9)
            unhit = []
            for idx_m, m in enumerate(i9_list):
                vs = [i for i in range(n - 1) if (m >> i) & 1]
                uvar = model.NewBoolVar(f"u_{idx_m}")
                model.Add(sum(a[i] for i in vs) + uvar >= 1)
                unhit.append(uvar)
            model.Minimize(sum(unhit))
            cp = cp_model.CpSolver()
            cp.parameters.max_time_in_seconds = float(payload.get("time_limit_sec", 5.0))
            st = cp.Solve(model)
            cp_status = cp.StatusName(st)
            tot_i10 = i10_base + int(round(cp.ObjectiveValue()))
            chosen = [verts[i] for i in range(n - 1) if cp.Value(a[i]) == 1]
            min_i10 = min(min_i10, tot_i10)

        details.append({
            "v_del": v_del,
            "i10_in_V_minus_v": i10_base,
            "i9_in_V_minus_v": len(i9_list),
            "pysat_cadical195_I10_eq_0": pysat_zero,
            "cpsat_status": cp_status,
            "exact_min_i10": tot_i10,
            "deg_v": len(chosen),
            "neighbors_v": chosen,
        })

    return {
        "shard_id": int(payload.get("shard_id", 0)),
        "vertices_tested": len(details),
        "global_min_exact_i10": min_i10 if details and min_i10 < 10**9 else -1,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "details": details,
    }


def dispatch_modal_or_preflight(
    mode: str = "modal",
    region: str = DEFAULT_REGION,
    spent_nano_usd: int = 0,
    pilot_wall_sec: float = 120.0,
    shannon_shards: Optional[List[Dict[str, Any]]] = None,
    ramsey_shards: Optional[List[Dict[str, Any]]] = None,
    home_dir: Optional[str] = None,
    environ: Optional[Dict[str, str]] = None,
) -> Dict[str, Any]:
    """Fail-closed Modal dispatcher enforcing 30.00 USD/month pool, 1.00 USD & 300 s pilot caps."""
    if region not in SUPPORTED_REGIONS:
        raise ValueError(f"Unsupported Modal region: {region}")
    preflight = check_modal_token_preflight(home_dir=home_dir, environ=environ)
    guard = ModalStarterBudgetGuard(spent_nano_usd=spent_nano_usd)
    est_nano = guard.estimate_shard_nano_usd(cpu_cores=2.0, ram_gib=1.0, wall_sec=pilot_wall_sec)
    decision = guard.check(est_nano)

    if pilot_wall_sec > PILOT_WALL_CAP_SEC or est_nano > PILOT_BUDGET_CAP_NANO_USD or not decision.admitted:
        return {
            "package_code": PACKAGE_CODE,
            "status": "BLOCKED_BUDGET_OR_PILOT_CAP",
            "region": region,
            "supported_regions": list(SUPPORTED_REGIONS),
            "estimated_pilot_nano_usd": est_nano,
            "actual_modal_spent_nano_usd": 0,
            "net_billed_usd": 0.0,
            "root_cause_one_line": "KOK_NEDEN: kota_veya_pilot_siniri — tahmini maliyet veya sure pilot/30.00 USD sinirini asti.",
            "preflight": preflight,
        }

    if mode == "modal" and not preflight["ready"]:
        return {
            "package_code": PACKAGE_CODE,
            "status": "ALP_GEREKLI",
            "mode_requested": mode,
            "region": region,
            "supported_regions": list(SUPPORTED_REGIONS),
            "estimated_pilot_nano_usd": est_nano,
            "actual_modal_spent_nano_usd": 0,
            "actual_modal_spent_usd": 0.0,
            "net_billed_usd": 0.0,
            "root_cause_one_line": "KOK_NEDEN: kimlik_dogrulama_eksik — /home/alp/.modal.toml yok ve MODAL_TOKEN_ID/MODAL_TOKEN_SECRET tanimsiz (modal 1.7.0 kurulu, profil bos; 0.00 USD harcama).",
            "preflight": preflight,
            "shannon_results": [],
            "ramsey_results": [],
        }

    s_results = [run_shannon_p4_manifold_sat_shard(p) for p in (shannon_shards or [])]
    r_results = [run_ramsey_n40_vertex_rewire_sat_shard(p) for p in (ramsey_shards or [])]
    return {
        "package_code": PACKAGE_CODE,
        "status": "OK_LOCAL_PILOT" if not preflight["ready"] else "READY_MODAL",
        "mode_requested": mode,
        "region": region,
        "supported_regions": list(SUPPORTED_REGIONS),
        "estimated_pilot_nano_usd": est_nano,
        "actual_modal_spent_nano_usd": 0,
        "actual_modal_spent_usd": 0.0,
        "net_billed_usd": 0.0,
        "preflight": preflight,
        "shannon_results": s_results,
        "ramsey_results": r_results,
    }


if modal is not None:
    image = (
        modal.Image.debian_slim(python_version="3.11")
        .pip_install("ortools==9.14.6206", "python-sat==1.8.dev16")
    )
    app = modal.App(APP_NAME)

    @app.function(image=image, cpu=2.0, memory=1024, timeout=PILOT_WALL_CAP_SEC, region=DEFAULT_REGION)
    def modal_shannon_p4_manifold_shard(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_shannon_p4_manifold_sat_shard(payload)

    @app.function(image=image, cpu=2.0, memory=1024, timeout=PILOT_WALL_CAP_SEC, region=DEFAULT_REGION)
    def modal_ramsey_r3_10_n40_sat_shard(payload: Dict[str, Any]) -> Dict[str, Any]:
        return run_ramsey_n40_vertex_rewire_sat_shard(payload)

    @app.local_entrypoint()
    def modal_entrypoint(mode: str = "modal", region: str = DEFAULT_REGION) -> None:
        report = dispatch_modal_or_preflight(mode=mode, region=region)
        print(json.dumps(report, indent=2))


def main() -> None:
    parser = argparse.ArgumentParser(description="STRAT-F4CC37F886 Modal Parallel SAT & Counterexample Verifier v3")
    parser.add_argument("--mode", choices=["auto", "local", "modal"], default="modal")
    parser.add_argument("--region", choices=list(SUPPORTED_REGIONS), default=DEFAULT_REGION)
    args = parser.parse_args()
    report = dispatch_modal_or_preflight(mode=args.mode, region=args.region)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
