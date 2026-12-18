#!/usr/bin/env python3
"""
Independent COI=0 stdlib verifier for STRAT-C8EF7EC91E v40 (faruki985310@gmail.com / Carbon)
Colab Pro/Ultra and Modal v12 artifacts.
Zero assert statements; all failures raise RuntimeError explicitly.
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
from collections import Counter

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
COMBINED_JSON = REPO_ROOT / "colab-tanik-20261218-v40-faruki985310.json"
SHANNON_JSON = REPO_ROOT / "data" / "verified_witnesses" / "strat_c8ef7ec91e_shannon_c7_5_v40_faruki985310_colab_live.json"
RAMSEY_JSON = REPO_ROOT / "data" / "verified_witnesses" / "strat_c8ef7ec91e_ramsey_r3_10_v40_faruki985310_colab_live.json"
MODAL_WIT_JSON = REPO_ROOT / "data" / "verified_witnesses" / "strat_c8ef7ec91e_faruki985310_modal_shannon_ramsey_v12.json"
UNVER_JSON = REPO_ROOT / "unverified" / "STRAT-C8EF7EC91E" / "strat_c8ef7ec91e_faruki985310_unverified_targets.json"
HATA_JSON = REPO_ROOT / "logs" / "strat_c8ef7ec91e_v40_faruki985310_acik_hata_kaydi.json"
SHANNON_NB = REPO_ROOT / "notebooks" / "colab_shannon_c7_5_v40_faruki985310_strat_c8ef7ec91e.ipynb"
RAMSEY_NB = REPO_ROOT / "notebooks" / "colab_ramsey_r3_10_v40_faruki985310_strat_c8ef7ec91e.ipynb"


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_sidecar(path: pathlib.Path) -> str:
    if not path.exists():
        raise RuntimeError(f"Missing artifact: {path}")
    sidecar = pathlib.Path(str(path) + ".sha256")
    if not sidecar.exists():
        raise RuntimeError(f"Missing sha256 sidecar: {sidecar}")
    actual = sha256_file(path)
    expected = sidecar.read_text(encoding="utf-8").strip().split()[0]
    if actual != expected:
        raise RuntimeError(f"SHA-256 mismatch for {path.name}: actual={actual} expected={expected}")
    return actual


def check_kural3(path: pathlib.Path) -> None:
    raw = path.read_text(encoding="utf-8")
    if chr(36) in raw:
        raise RuntimeError(f"KURAL-3 violation (forbidden currency character) in {path}")


def c7_dist(a: int, b: int) -> int:
    d = abs(a - b)
    return d if d <= 3 else 7 - d


def is_c7_5_confusable(u: tuple, v: tuple) -> bool:
    for a, b in zip(u, v):
        if c7_dist(a, b) > 1:
            return False
    return True


def verify_shannon_codewords(codewords_raw, expected_sha=None, expected_lee_hash=None) -> dict:
    if not isinstance(codewords_raw, list) or len(codewords_raw) == 0:
        raise RuntimeError("Shannon codewords list is empty or invalid")
    codewords = [tuple(int(x) for x in w) for w in codewords_raw]
    n = len(codewords)
    seen = set()
    for w in codewords:
        if len(w) != 5:
            raise RuntimeError(f"Codeword dimension != 5: {w}")
        for x in w:
            if x < 0 or x > 6:
                raise RuntimeError(f"Codeword coordinate out of Z_7: {w}")
        if w in seen:
            raise RuntimeError(f"Duplicate codeword detected: {w}")
        seen.add(w)

    conflicts = 0
    for i in range(n):
        wi = codewords[i]
        for j in range(i + 1, n):
            if is_c7_5_confusable(wi, codewords[j]):
                conflicts += 1
    if conflicts != 0:
        raise RuntimeError(f"Shannon C_7^5 pairwise conflicts detected: {conflicts}")

    clique_counts = Counter()
    for w in codewords:
        c0, c1, c2, c3, c4 = w
        for d0 in (0, 6):
            r0 = (c0 + d0) % 7
            for d1 in (0, 6):
                r1 = (c1 + d1) % 7
                for d2 in (0, 6):
                    r2 = (c2 + d2) % 7
                    for d3 in (0, 6):
                        r3 = (c3 + d3) % 7
                        for d4 in (0, 6):
                            r4 = (c4 + d4) % 7
                            clique_counts[(r0, r1, r2, r3, r4)] += 1
    clique_violations = sum(1 for v in clique_counts.values() if v > 1)
    if clique_violations != 0:
        raise RuntimeError(f"Shannon C_7^5 clique violations detected: {clique_violations}")

    sorted_cw = sorted(list(w) for w in codewords)
    canon_bytes = json.dumps(sorted_cw, separators=(",", ":")).encode("utf-8")
    actual_sha = hashlib.sha256(canon_bytes).hexdigest()
    if expected_sha is not None and actual_sha != expected_sha:
        raise RuntimeError(f"codewords_sha256 mismatch: actual={actual_sha} expected={expected_sha}")

    lee_hist = Counter()
    for i in range(n):
        wi = codewords[i]
        for j in range(i + 1, n):
            wj = codewords[j]
            ld = sum(c7_dist(a, b) for a, b in zip(wi, wj))
            lee_hist[ld] += 1
    lee_items = sorted(lee_hist.items())
    actual_lee_hash = hashlib.sha256(json.dumps(lee_items).encode("utf-8")).hexdigest()[:16]
    if expected_lee_hash is not None and actual_lee_hash != expected_lee_hash:
        raise RuntimeError(f"lee_spectrum_hash mismatch: actual={actual_lee_hash} expected={expected_lee_hash}")

    return {
        "size": n,
        "conflicts": conflicts,
        "clique_violations_out_of_16807": clique_violations,
        "codewords_sha256": actual_sha,
        "lee_spectrum_hash": actual_lee_hash,
        "theta_lb": round(n ** (1.0 / 5.0), 8),
    }


def count_exact_i10_independent(adj_bits: list, n: int) -> int:
    non_adj = [0] * n
    full_mask = (1 << n) - 1
    for i in range(n):
        non_adj[i] = (full_mask ^ adj_bits[i] ^ (1 << i)) & ~((1 << (i + 1)) - 1)

    total = 0

    def rec(cand: int, rem: int) -> None:
        nonlocal total
        if rem == 1:
            total += cand.bit_count()
            return
        if rem == 2:
            m = cand
            while m:
                lsb = m & -m
                v = lsb.bit_length() - 1
                m ^= lsb
                total += (m & non_adj[v]).bit_count()
            return
        if cand.bit_count() < rem:
            return
        m = cand
        while m.bit_count() >= rem:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            nxt = m & non_adj[v]
            if nxt.bit_count() >= rem - 1:
                rec(nxt, rem - 1)

    rec(full_mask, 10)
    return total


def verify_ramsey_masks(adj_masks: list, meta: dict, label: str) -> dict:
    if not isinstance(adj_masks, list) or len(adj_masks) != 40:
        raise RuntimeError(f"Ramsey witness {label} adj_masks length != 40")
    n = 40
    adj_bits = [int(m) for m in adj_masks]
    edge_count = 0
    degs = []
    for i in range(n):
        if adj_bits[i] < 0 or adj_bits[i] >= (1 << n):
            raise RuntimeError(f"Ramsey witness {label} mask out of range at {i}")
        if (adj_bits[i] >> i) & 1:
            raise RuntimeError(f"Ramsey witness {label} self-loop at {i}")
        degs.append(adj_bits[i].bit_count())
        for j in range(i + 1, n):
            e_ij = (adj_bits[i] >> j) & 1
            e_ji = (adj_bits[j] >> i) & 1
            if e_ij != e_ji:
                raise RuntimeError(f"Ramsey witness {label} asymmetric at ({i},{j})")
            if e_ij:
                edge_count += 1

    triangles = 0
    for i in range(n):
        for j in range(i + 1, n):
            if (adj_bits[i] >> j) & 1:
                common = adj_bits[i] & adj_bits[j]
                triangles += (common >> (j + 1)).bit_count()
    if triangles != 0:
        raise RuntimeError(f"Ramsey witness {label} has triangles={triangles}")

    exact_i10 = count_exact_i10_independent(adj_bits, n)
    if meta.get("exact_I10") is not None and int(meta["exact_I10"]) != exact_i10:
        raise RuntimeError(f"Ramsey witness {label} exact_I10 mismatch: actual={exact_i10} reported={meta['exact_I10']}")
    if meta.get("edges") is not None and int(meta["edges"]) != edge_count:
        raise RuntimeError(f"Ramsey witness {label} edges mismatch: actual={edge_count} reported={meta['edges']}")

    actual_sha = hashlib.sha256(json.dumps(adj_bits, separators=(",", ":")).encode("utf-8")).hexdigest()
    if meta.get("adj_sha256") is not None and actual_sha != meta["adj_sha256"]:
        raise RuntimeError(f"Ramsey witness {label} adj_sha256 mismatch: actual={actual_sha} expected={meta['adj_sha256']}")

    return {
        "label": label,
        "n": n,
        "edges": edge_count,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "triangles": triangles,
        "exact_I10": exact_i10,
        "adj_sha256": actual_sha,
    }


def run_negative_self_tests(shannon_cw: list, ramsey_masks: list, ramsey_meta: dict) -> dict:
    results = {}

    bad_cw = [list(w) for w in shannon_cw[:10]]
    w0 = bad_cw[0]
    bad_cw.append([(w0[0] + 1) % 7, w0[1], w0[2], w0[3], w0[4]])
    rejected = False
    try:
        verify_shannon_codewords(bad_cw)
    except RuntimeError:
        rejected = True
    if not rejected:
        raise RuntimeError("Negative self-test 1 (shannon conflict) failed to reject!")
    results["neg_1_shannon_conflict"] = "REJECTED_OK"

    dup_cw = [list(w) for w in shannon_cw[:10]] + [list(shannon_cw[0])]
    rejected = False
    try:
        verify_shannon_codewords(dup_cw)
    except RuntimeError:
        rejected = True
    if not rejected:
        raise RuntimeError("Negative self-test 2 (shannon duplicate) failed to reject!")
    results["neg_2_shannon_duplicate"] = "REJECTED_OK"

    mut_masks = list(ramsey_masks)
    tri_added = False
    for u in range(40):
        nbrs = [v for v in range(40) if (mut_masks[u] >> v) & 1]
        if len(nbrs) >= 2:
            a, b = nbrs[0], nbrs[1]
            mut_masks[a] |= 1 << b
            mut_masks[b] |= 1 << a
            tri_added = True
            break
    if not tri_added:
        raise RuntimeError("Could not construct triangle mutation")
    rejected = False
    try:
        verify_ramsey_masks(mut_masks, {}, "neg_tri")
    except RuntimeError:
        rejected = True
    if not rejected:
        raise RuntimeError("Negative self-test 3 (ramsey triangle) failed to reject!")
    results["neg_3_ramsey_triangle"] = "REJECTED_OK"

    bad_meta = dict(ramsey_meta)
    bad_meta["exact_I10"] = int(ramsey_meta["exact_I10"]) + 999
    rejected = False
    try:
        verify_ramsey_masks(ramsey_masks, bad_meta, "neg_i10")
    except RuntimeError:
        rejected = True
    if not rejected:
        raise RuntimeError("Negative self-test 4 (ramsey bad I_10) failed to reject!")
    results["neg_4_ramsey_falsified_i10"] = "REJECTED_OK"

    return results


def verify_all() -> dict:
    digests = {}
    for p in (COMBINED_JSON, SHANNON_JSON, RAMSEY_JSON, MODAL_WIT_JSON, UNVER_JSON, HATA_JSON, SHANNON_NB, RAMSEY_NB):
        digests[p.name] = verify_sidecar(p)
        check_kural3(p)

    combined = json.loads(COMBINED_JSON.read_text(encoding="utf-8"))
    shannon_doc = json.loads(SHANNON_JSON.read_text(encoding="utf-8"))
    ramsey_doc = json.loads(RAMSEY_JSON.read_text(encoding="utf-8"))
    modal_doc = json.loads(MODAL_WIT_JSON.read_text(encoding="utf-8"))

    s_cw = shannon_doc.get("best_witness_codewords")
    s_ver = shannon_doc.get("best_witness_verification", {})
    shannon_check = verify_shannon_codewords(
        s_cw,
        expected_sha=s_ver.get("codewords_sha256"),
        expected_lee_hash=s_ver.get("lee_spectrum_hash"),
    )

    basins = shannon_doc.get("verified_6_nonisomorphic_basins_summary", [])
    if len(basins) != 6 or len({b["lee_spectrum_hash"] for b in basins}) != 6:
        raise RuntimeError("Expected 6 distinct Lee-spectrum 367 basins in v40 summary")

    s1 = shannon_doc.get("stage1_v40_quotients", {})
    if s1.get("proven_below_368_count") != 6:
        raise RuntimeError(f"Expected 6/6 Shannon quotients closed, got {s1.get('proven_below_368_count')}")
    s2 = shannon_doc.get("stage2_v40_multibasin_recombination_lns", {})
    if s2.get("infeasible_count") != 6:
        raise RuntimeError(f"Expected 6/6 Shannon multi-basin LNS infeasible, got {s2.get('infeasible_count')}")

    r_deg9 = verify_ramsey_masks(
        ramsey_doc["best_deg9_adj_masks"],
        ramsey_doc["best_deg9_verification"],
        "best_deg9",
    )
    r_unr = verify_ramsey_masks(
        ramsey_doc["best_unrestricted_adj_masks"],
        ramsey_doc["best_unrestricted_verification"],
        "best_unrestricted",
    )

    bicay = ramsey_doc.get("stage1_exhaustive_bicayley40_all5_order20", {})
    if bicay.get("order20_groups_exhausted") != 5 or not bicay.get("all_excluded"):
        raise RuntimeError("Expected all 5 order-20 Bi-Cayley40 families exhausted and excluded")
    if bicay.get("total_triangle_free_bicayley40_checked") != 43212596:
        raise RuntimeError(f"Unexpected BiCayley40 count: {bicay.get('total_triangle_free_bicayley40_checked')}")

    cegar2 = ramsey_doc.get("stage2_incremental_cadical_6v7v_hard_cegar", {})
    if cegar2.get("infeasible_certified_count") != 7:
        raise RuntimeError(f"Expected 7/7 Incremental CaDiCaL195 6v/7v Hard-CEGAR closures, got {cegar2.get('infeasible_certified_count')}")

    if modal_doc.get("status") != "OK_MODAL_LIVE" or float(modal_doc.get("net_billed_usd", -1.0)) != 0.0:
        raise RuntimeError("Modal v12 live artifact failed status or 0.00 USD check")

    neg_tests = run_negative_self_tests(
        s_cw,
        ramsey_doc["best_deg9_adj_masks"],
        ramsey_doc["best_deg9_verification"],
    )

    return {
        "status": "PASS",
        "paket": "STRAT-C8EF7EC91E",
        "version": "v40_faruki985310_and_modal_v12",
        "model": "Carbon",
        "seed": combined.get("shannon_c7_5", {}).get("seed", 2026121840),
        "sidecar_sha256": digests,
        "shannon_verified": shannon_check,
        "shannon_stage1_proven_below_368": s1.get("proven_below_368_count"),
        "shannon_stage2_multibasin_infeasible": s2.get("infeasible_count"),
        "ramsey_verified": {
            "best_deg9": r_deg9,
            "best_unrestricted": r_unr,
        },
        "ramsey_bicayley40_groups_exhausted": bicay.get("order20_groups_exhausted"),
        "ramsey_bicayley40_total_graphs": bicay.get("total_triangle_free_bicayley40_checked"),
        "ramsey_inc_cadical_6v7v_closed": cegar2.get("infeasible_certified_count"),
        "modal_v12_run_id": modal_doc.get("modal_run_id"),
        "negative_self_tests": neg_tests,
    }


def main() -> int:
    report = verify_all()
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
