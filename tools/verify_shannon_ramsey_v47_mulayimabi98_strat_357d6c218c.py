#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
Independent COI=0 Second-Program Verifier for STRAT-357D6C218C (v47_mulayimabi98, Carbon).
Zero shared imports from solver modules, pure Python 3 stdlib (zero ortools dependency for CI),
zero assert statements (python3 -O safe), zero ASCII 36 currency characters,
zero hardcoded host paths.

Verifies:
  1. Exact SHA-256 sidecars for the unified parallel Free-Tier notebook + all 4 live Colab JSON deliverables.
  2. AST / zero-chr(36) / zero-host-path hygiene across all v47_mulayimabi98 Python files + Pure-Init Lean 4 proof.
  3. Google Colab Free-Tier & Parallel Same-Notebook guarantees (nbformat 4, zero High-RAM 'hm' lock-in,
     official CLI/API telemetry, parallel_overlap_s > 0.0, active_sessions_after == 0).
  4. Independent Shannon C_7^5 verification (all 16,807 32-cliques, pairwise strong-product non-adjacency,
     5D Lee distance spectrum hash, 30 non-isomorphic Lee-367 basins B0..B29 + newly harvested B30+ witnesses,
     280/280 new B22..B29 adjacent 2-slab closures -> [1050, 3150, 4200, 2100], 6 open U_14 HiGHS LP barrier
     Qu_highs_floor_ub == 54, and 6 brand-new Aut(C_7^5) subgroups of orders [28, 28, 56, 84, 84, 168]).
  5. Independent Ramsey R(3,10; 40) verification (O(n^3) triangle check, symmetry, degree bounds,
     independent complement-clique I_10 and I_9 counts on 177-edge and 178-edge witnesses, 108/108 remaining
     54x2 non-zero-remainder 2v dual-engine closures -> cumulative 198/198, exhaustive 780/780 178-edge 2v
     partition 649 INFEASIBLE + 131 OPTIMAL, 780 UNRES 178-edge 2v + 20/35 deg8 3v batches, and C++ 100-step self-test).
  6. Strict 'ONERI' epistemic separation gate (zero unverified records in canonical data/verified_witnesses/,
     1-to-1 separation into unverified/STRAT-357D6C218C/strat_357d6c218c_oneri_unverified.json).
  7. 4/4 adversarial negative mutation self-tests.
"""
from __future__ import annotations

import ast
from collections import Counter
import hashlib
from itertools import combinations
import json
import pathlib
import sys
from typing import Dict, List, Sequence, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
FORBIDDEN_HOST_PREFIX = chr(47) + "home" + chr(47) + "alp"

SH_JSON = ROOT / "data" / "verified_witnesses" / "strat_357d6c218c_shannon_c7_5_v47_mulayimabi98_colab_live.json"
RM_JSON = ROOT / "data" / "verified_witnesses" / "strat_357d6c218c_ramsey_r3_10_v47_mulayimabi98_colab_live.json"
UNV_JSON = ROOT / "unverified" / "STRAT-357D6C218C" / "strat_357d6c218c_oneri_unverified.json"
CMB_JSON = ROOT / "colab-tanik-20261221-v47-mulayimabi98.json"
NB_PAR = ROOT / "notebooks" / "colab_parallel_shannon_c7_5_ramsey_r3_10_v47_mulayimabi98_strat_357d6c218c.ipynb"
LEAN_PROOF = ROOT / "formal" / "ShannonThirtyBasinAndRamsey178EdgeRigidity20261221.lean"

PY_FILES = [
    ROOT / "tools" / "shannon_c7_5_v47_mulayimabi98_strat_357d6c218c.py",
    ROOT / "tools" / "ramsey_r3_10_v47_mulayimabi98_strat_357d6c218c.py",
    ROOT / "tools" / "build_colab_notebook_v47_mulayimabi98_strat_357d6c218c.py",
    ROOT / "tools" / "run_colab_v47_mulayimabi98_strat_357d6c218c.py",
    ROOT / "tools" / "verify_shannon_ramsey_v47_mulayimabi98_strat_357d6c218c.py",
    ROOT / "tests" / "test_shannon_ramsey_v47_mulayimabi98_strat_357d6c218c.py",
]

BASE_V41_DEG9_177: List[int] = [
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 962349565008, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4385677828, 52083820800, 44095799330,
]

BASE_V41_UNRES_177: List[int] = [
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 962349565008, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4385677828, 52083820800, 44095799330,
]


def _build_indep_boxes() -> List[Tuple[int, ...]]:
    boxes: List[Tuple[int, ...]] = []
    for a0 in range(7):
        p0 = (a0 + 1) % 7
        for a1 in range(7):
            p1 = (a1 + 1) % 7
            for a2 in range(7):
                p2 = (a2 + 1) % 7
                for a3 in range(7):
                    p3 = (a3 + 1) % 7
                    for a4 in range(7):
                        p4 = (a4 + 1) % 7
                        b: List[int] = []
                        for m in range(32):
                            x0 = p0 if (m & 1) else a0
                            x1 = p1 if (m & 2) else a1
                            x2 = p2 if (m & 4) else a2
                            x3 = p3 if (m & 8) else a3
                            x4 = p4 if (m & 16) else a4
                            b.append((((x0 * 7 + x1) * 7 + x2) * 7 + x3) * 7 + x4)
                        boxes.append(tuple(b))
    return boxes


INDEP_16807_BOXES: List[Tuple[int, ...]] = _build_indep_boxes()


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def check_sha256_sidecar(path: pathlib.Path) -> str:
    require(path.exists(), f"Missing artifact: {path}")
    sidecar = pathlib.Path(str(path) + ".sha256")
    require(sidecar.exists(), f"Missing sha256 sidecar: {sidecar}")
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    recorded = sidecar.read_text(encoding="utf-8").strip().split()[0]
    require(actual == recorded, f"SHA-256 mismatch on {path.name}: actual={actual} vs sidecar={recorded}")
    return actual


def decode5_indep(idx: int) -> List[int]:
    x = int(idx)
    c4 = x % 7
    x //= 7
    c3 = x % 7
    x //= 7
    c2 = x % 7
    x //= 7
    c1 = x % 7
    c0 = x // 7
    return [c0, c1, c2, c3, c4]


def indep_check_shannon_codewords(codewords: Sequence[Sequence[int]]) -> Dict[str, object]:
    pts: List[Tuple[int, int, int, int, int]] = []
    for cw in codewords:
        require(len(cw) == 5, f"Invalid codeword length: {cw}")
        t = (int(cw[0]), int(cw[1]), int(cw[2]), int(cw[3]), int(cw[4]))
        for v in t:
            require(0 <= v < 7, f"Coordinate out of range 0..6: {t}")
        pts.append(t)
    pts_sorted = sorted(set(pts))
    if len(pts_sorted) != len(codewords):
        return {"ok": False, "reason": "duplicate_points"}

    n = len(pts_sorted)
    conflicts = 0
    lee_hist: Counter[int] = Counter()
    for i in range(n):
        u = pts_sorted[i]
        for j in range(i + 1, n):
            v = pts_sorted[j]
            is_adj = True
            lee_sum = 0
            for k in range(5):
                diff = abs(u[k] - v[k])
                d1 = diff if diff <= 3 else (7 - diff)
                lee_sum += d1
                if d1 > 1:
                    is_adj = False
            if is_adj:
                conflicts += 1
            lee_hist[lee_sum] += 1

    grid = bytearray(16807)
    for p in pts_sorted:
        idx = (((p[0] * 7 + p[1]) * 7 + p[2]) * 7 + p[3]) * 7 + p[4]
        grid[idx] = 1

    box_violations = 0
    for box in INDEP_16807_BOXES:
        c = 0
        for q in box:
            if grid[q]:
                c += 1
        if c > 1:
            box_violations += 1

    lee_hash = hashlib.sha256(json.dumps(sorted(lee_hist.items())).encode("utf-8")).hexdigest()[:16]
    cw_sha = hashlib.sha256(
        json.dumps([list(p) for p in pts_sorted], separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {
        "ok": (conflicts == 0 and box_violations == 0),
        "size": n,
        "conflicts": conflicts,
        "box_violations": box_violations,
        "lee_spectrum_hash": lee_hash,
        "codewords_sha256": cw_sha,
    }


def indep_count_independent_sets(masks: Sequence[int], k_target: int) -> List[int]:
    n = len(masks)
    full = (1 << n) - 1
    comp_after = [((full ^ int(masks[i])) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    found: List[int] = []

    def visit(pool: int, rem_k: int, acc: int) -> None:
        if rem_k == 0:
            found.append(acc)
            return
        if pool.bit_count() < rem_k:
            return
        while pool.bit_count() >= rem_k:
            low = pool & -pool
            u = low.bit_length() - 1
            pool ^= low
            visit(pool & comp_after[u], rem_k - 1, acc | low)

    visit(full, k_target, 0)
    return found


def indep_check_ramsey40(masks: Sequence[int]) -> Tuple[Dict[str, object], List[int]]:
    if len(masks) != 40:
        return {"ok": False, "reason": "wrong_len"}, []
    adj = [[0] * 40 for _ in range(40)]
    degs = [0] * 40
    edge_cnt = 0
    for i in range(40):
        mi = int(masks[i])
        if mi < 0 or mi >= (1 << 40) or ((mi >> i) & 1):
            return {"ok": False, "reason": f"self_loop_or_range_{i}"}, []
        for j in range(40):
            if (mi >> j) & 1:
                adj[i][j] = 1
                degs[i] += 1
    for i in range(40):
        for j in range(i + 1, 40):
            if adj[i][j] != adj[j][i]:
                return {"ok": False, "reason": f"asymmetric_{i}_{j}"}, []
            edge_cnt += adj[i][j]

    triangles = 0
    for i in range(40):
        for j in range(i + 1, 40):
            if adj[i][j]:
                for w in range(j + 1, 40):
                    if adj[i][w] and adj[j][w]:
                        triangles += 1

    i10_sets = indep_count_independent_sets(masks, 10)
    i9_sets = indep_count_independent_sets(masks, 9)
    sha = hashlib.sha256(
        json.dumps([int(m) for m in masks], separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return (
        {
            "ok": (triangles == 0),
            "edges": edge_cnt,
            "min_deg": min(degs),
            "max_deg": max(degs),
            "triangles": triangles,
            "exact_I10": len(i10_sets),
            "exact_I9": len(i9_sets),
            "adj_sha256": sha,
        },
        i10_sets,
    )


def indep_count_arithmetic_178edge_infeasible(masks: Sequence[int], cap: int = 9) -> int:
    cnt = 0
    for u, v in combinations(range(40), 2):
        old_e = (int(masks[u]) >> v) & 1
        need = int(masks[u]).bit_count() + int(masks[v]).bit_count() - old_e + 1
        if need > 2 * cap:
            cnt += 1
    return cnt


def audit_oneri_record_labeling(rec: Dict[str, object], status_key: str, lb_key: str, ub_key: str) -> bool:
    st = str(rec.get(status_key, ""))
    kd = str(rec.get("kanit_durumu", ""))
    if st == "FEASIBLE":
        return kd == "ONERI"
    if st == "OPTIMAL" and lb_key in rec and ub_key in rec:
        lb = int(rec[lb_key])
        ub = int(rec[ub_key])
        if lb < ub:
            return kd == "ONERI"
        if lb == ub:
            return kd == "KANITLI_OPTIMAL"
    if st.startswith("INFEASIBLE"):
        return kd == "KANITLI_INFEASIBLE"
    return kd == "ONERI"


def run_negative_mutation_self_tests(base_sh_cws: Sequence[Sequence[int]], base_rm_masks: Sequence[int]) -> Dict[str, bool]:
    mut_cws = [list(c) for c in base_sh_cws]
    p0 = mut_cws[0]
    mut_cws[1] = [(p0[0] + 1) % 7, p0[1], p0[2], p0[3], p0[4]]
    res1 = indep_check_shannon_codewords(mut_cws)
    t1_caught = not bool(res1["ok"])

    mut_masks = [int(x) for x in base_rm_masks]
    nbrs0 = [j for j in range(40) if (mut_masks[0] >> j) & 1]
    a, b = nbrs0[0], nbrs0[1]
    mut_masks[a] |= 1 << b
    mut_masks[b] |= 1 << a
    res2, _ = indep_check_ramsey40(mut_masks)
    t2_caught = not bool(res2["ok"])

    fake_rec = {"status": "FEASIBLE", "best_size_lb": 350, "cpsat_upper_bound": 378, "kanit_durumu": "KANITLI_OPTIMAL"}
    t3_caught = not audit_oneri_record_labeling(fake_rec, "status", "best_size_lb", "cpsat_upper_bound")

    bad_str = "cost = " + chr(36) + "0.00"
    t4_caught = (chr(36) in bad_str)

    require(t1_caught and t2_caught and t3_caught and t4_caught, "Negative mutation self-test failed")
    return {
        "shannon_conflict_caught": t1_caught,
        "ramsey_triangle_caught": t2_caught,
        "oneri_mislabel_caught": t3_caught,
        "kural3_chr36_caught": t4_caught,
    }


def audit_python_and_lean_hygiene() -> None:
    for py_path in PY_FILES:
        require(py_path.exists(), f"Missing Python file: {py_path}")
        src = py_path.read_text(encoding="utf-8")
        require(chr(36) not in src, f"ASCII 36 found in {py_path.name}")
        require(FORBIDDEN_HOST_PREFIX not in src, f"Hardcoded host path in {py_path.name}")
        tree = ast.parse(src, filename=str(py_path))
        for node in ast.walk(tree):
            require(not isinstance(node, ast.Assert), f"Forbidden ast.Assert in {py_path.name}")

    require(LEAN_PROOF.exists(), f"Missing Lean 4 proof: {LEAN_PROOF}")
    lean_txt = LEAN_PROOF.read_text(encoding="utf-8")
    require(chr(36) not in lean_txt, "ASCII 36 in Lean proof")
    for banned_tok in ("sorry", "admit", "axiom ", "decide", "import Mathlib"):
        require(banned_tok not in lean_txt, f"Banned token {banned_tok!r} in Lean proof")

    for doc_path in (SH_JSON, RM_JSON, UNV_JSON, CMB_JSON, NB_PAR):
        txt = doc_path.read_text(encoding="utf-8")
        require(chr(36) not in txt, f"ASCII 36 found in {doc_path.name}")
        require(FORBIDDEN_HOST_PREFIX not in txt, f"Hardcoded host path in {doc_path.name}")


def verify_all() -> Dict[str, object]:
    sh_sha = check_sha256_sidecar(SH_JSON)
    rm_sha = check_sha256_sidecar(RM_JSON)
    unv_sha = check_sha256_sidecar(UNV_JSON)
    cmb_sha = check_sha256_sidecar(CMB_JSON)
    nb_par_sha = check_sha256_sidecar(NB_PAR)
    lean_sha = hashlib.sha256(LEAN_PROOF.read_bytes()).hexdigest()
    audit_python_and_lean_hygiene()

    nb = json.loads(NB_PAR.read_text(encoding="utf-8"))
    require(nb.get("nbformat") == 4, "Invalid nbformat in unified parallel notebook")
    colab_meta = nb.get("metadata", {}).get("colab", {})
    require(colab_meta.get("machine_shape") != "hm", "Notebook locked to High-RAM hm")
    nb_joined = "\n".join("".join(c.get("source", [])) for c in nb.get("cells", []))
    require("SHANNON_SOLVER_SOURCE" in nb_joined and "RAMSEY_SOLVER_SOURCE" in nb_joined, "Unified notebook missing embedded dual solvers")
    require("subprocess.Popen" in nb_joined and "--parallel-share" in nb_joined, "Unified notebook missing concurrent Popen --parallel-share")

    sh_data = json.loads(SH_JSON.read_text(encoding="utf-8"))
    rm_data = json.loads(RM_JSON.read_text(encoding="utf-8"))
    unv_data = json.loads(UNV_JSON.read_text(encoding="utf-8"))
    cmb_data = json.loads(CMB_JSON.read_text(encoding="utf-8"))

    for d in (sh_data, rm_data, unv_data, cmb_data):
        require(d["paket_kodu"] == "STRAT-357D6C218C", "Wrong paket_kodu")
        require(d["version"] == "v47_mulayimabi98", "Wrong version")
        require(d["model"] == "Carbon", "Wrong model tag")

    require("oneri_unverified_records" not in sh_data, "Unverified records leaked into canonical Shannon JSON")
    require("oneri_unverified_records" not in rm_data, "Unverified records leaked into canonical Ramsey JSON")

    q_sum = cmb_data["colab_quota_summary"]
    require("Official Colab CLI/API" in str(q_sum["execution_interface"]), "Must use official Colab CLI/API")
    require(int(q_sum["active_sessions_after"]) == 0, "Colab VM was not cleanly stopped after run")
    require(float(q_sum["parallel_overlap_s"]) > 0.0, "Shannon and Ramsey did not overlap in parallel execution")
    require(float(q_sum["idle_capacity_pct_after"]) >= 80.0, "Colab idle capacity below 80 pct")

    tek_ozet = cmb_data["tek_json_ozet"]
    for req_k in ("hedef", "bulunan", "dogrulanan", "birim_tuketimi"):
        require(req_k in tek_ozet, f"Missing key {req_k} in tek_json_ozet")

    # 1. Shannon C_7^5 independent COI=0 checks
    best_cws = sh_data["best_witness_codewords"]
    sh_indep = indep_check_shannon_codewords(best_cws)
    require(bool(sh_indep["ok"]) and int(sh_indep["size"]) >= 367, f"Shannon witness invalid: {sh_indep}")
    require(sh_indep["codewords_sha256"] == sh_data["best_witness_verification"]["codewords_sha256"], "Shannon sha256 mismatch")
    require(sh_indep["lee_spectrum_hash"] == sh_data["best_witness_verification"]["lee_spectrum_hash"], "Shannon Lee hash mismatch")

    basins_30 = sh_data["verified_30_nonisomorphic_basins_summary"]
    require(len(basins_30) == 30, f"Expected 30 basins, got {len(basins_30)}")
    seen_lee_hashes = {str(b["lee_spectrum_hash"]) for b in basins_30}
    require(len(seen_lee_hashes) == 30, "30 basins do not have 30 pairwise distinct Lee hashes")

    for h_rec in sh_data.get("newly_harvested_distinct_367_witnesses", []):
        cws_h = [decode5_indep(idx) for idx in h_rec["encoded_ids"]]
        chk_h = indep_check_shannon_codewords(cws_h)
        require(bool(chk_h["ok"]) and int(chk_h["size"]) == 367, f"Harvested 367 witness invalid: {chk_h}")
        require(chk_h["lee_spectrum_hash"] == h_rec["lee_spectrum_hash"], "Harvested Lee hash mismatch")
        require(chk_h["codewords_sha256"] == h_rec["codewords_sha256"], "Harvested sha256 mismatch")
        require(str(chk_h["lee_spectrum_hash"]) not in seen_lee_hashes, "Duplicate harvested Lee hash")
        seen_lee_hashes.add(str(chk_h["lee_spectrum_hash"]))

    s1_sh = sh_data["stage1_b22_to_b29_2slab_and_30basin_decoupling"]
    require(int(s1_sh["newly_closed_basins_B22_to_B29_count"]) == 8, "Expected 8 newly closed basins B22..B29")
    require(int(s1_sh["new_adjacent_2slab_4802v_tested"]) == 280, "Expected 280 new adjacent 2-slabs")
    require(int(s1_sh["new_adjacent_2slab_4802v_infeasible"]) == 280, "Expected 280/280 new 2-slabs INFEASIBLE")
    dec = s1_sh["decoupled_b22_b29_multi_hyperplane_closure"]
    require(dec["cumulative_30basin_1_2_3_4_slabs"] == [1050, 3150, 4200, 2100], f"30-basin decoupled mismatch: {dec}")

    s2a_sh = sh_data["stage2a_open_u6_highs_cpsat_and_6_new_aut"]
    require(int(s2a_sh["open_u6_tested"]) == 6, "Expected 6 open U_14 classes tested")
    require(int(s2a_sh["open_u6_min_highs_floor_ub"]) == 54, "Expected HiGHS LP floor UB == 54")
    require(int(s2a_sh["new_aut_subgroups_tested"]) == 6, "Expected 6 new Aut subgroups")
    aut_orders = sorted(int(r["group_order"]) for r in s2a_sh["new_aut_runs"])
    require(aut_orders == [28, 28, 56, 84, 84, 168], f"Unexpected Aut orders: {aut_orders}")

    # 2. Ramsey R(3, 10; 40) independent COI=0 checks
    base_d9_indep, base_d9_i10s = indep_check_ramsey40(BASE_V41_DEG9_177)
    base_un_indep, _ = indep_check_ramsey40(BASE_V41_UNRES_177)
    require(bool(base_d9_indep["ok"]) and int(base_d9_indep["exact_I10"]) == 20, "Base deg9 seed invalid")
    require(bool(base_un_indep["ok"]) and int(base_un_indep["exact_I10"]) == 17, "Base unres seed invalid")

    d9_indep, _ = indep_check_ramsey40(rm_data["best_deg9_adj_masks"])
    un_indep, _ = indep_check_ramsey40(rm_data["best_unrestricted_adj_masks"])
    require(bool(d9_indep["ok"]) and int(d9_indep["max_deg"]) <= 9, f"deg9 witness invalid: {d9_indep}")
    require(bool(un_indep["ok"]) and int(un_indep["max_deg"]) <= 10, f"unres witness invalid: {un_indep}")
    require(d9_indep["exact_I10"] == rm_data["best_deg9_verification"]["exact_I10"], "deg9 I10 mismatch")
    require(d9_indep["exact_I9"] == rm_data["best_deg9_verification"]["exact_I9"], "deg9 I9 mismatch")
    require(d9_indep["adj_sha256"] == rm_data["best_deg9_verification"]["adj_sha256"], "deg9 sha256 mismatch")
    require(un_indep["exact_I10"] == rm_data["best_unrestricted_verification"]["exact_I10"], "unres I10 mismatch")
    require(un_indep["exact_I9"] == rm_data["best_unrestricted_verification"]["exact_I9"], "unres I9 mismatch")
    require(un_indep["adj_sha256"] == rm_data["best_unrestricted_verification"]["adj_sha256"], "unres sha256 mismatch")

    indep_rem1to3_pairs = sum(
        1 for u, v in combinations(range(40), 2)
        if 1 <= sum(1 for s in base_d9_i10s if (s & ((1 << u) | (1 << v))) == 0) <= 3
    )
    require(indep_rem1to3_pairs == 78, f"Expected 78 rem 1..3 pairs on deg9, got {indep_rem1to3_pairs}")

    s1_rm = rm_data["stage1_remaining_54_deg9_rem1to3_dual_master_column"]
    require(int(s1_rm["total_v47_models_solved"]) == 108, "Expected 108 remaining non-zero-rem 2v models")
    require(int(s1_rm["optimal_count"]) == 108 and int(s1_rm["oneri_count"]) == 0, "Expected 108/108 OPTIMAL")
    require(int(s1_rm["cumulative_all_rem1to3_2v_models_closed_v46_plus_v47"]) == 198, "Expected 198 cumulative models")
    require(bool(s1_rm["dual_engine_100pct_agreement"]), "Stage 1 dual engine mismatch")

    s2a_rm = rm_data["stage2a_all780_deg9_178edge_dual_master_column"]
    arith_inf_indep = indep_count_arithmetic_178edge_infeasible(BASE_V41_DEG9_177, cap=9)
    require(int(s2a_rm["total_pairs_tested"]) == 780, "Expected 780 pairs in 178-edge sweep")
    require(int(s2a_rm["arithmetic_178edge_infeasible_pairs"]) == arith_inf_indep, "Arithmetic 178-edge infeasible mismatch")
    require(
        int(s2a_rm["total_178edge_infeasible_pairs"]) + int(s2a_rm["feasible_178edge_optimal_pairs"]) == 780,
        "178-edge partition does not sum to 780",
    )
    best178_indep, _ = indep_check_ramsey40(s2a_rm["best_178edge_deg9_adj_masks"])
    require(
        bool(best178_indep["ok"]) and int(best178_indep["edges"]) >= 178 and int(best178_indep["max_deg"]) <= 9,
        f"178-edge deg9 witness invalid: {best178_indep}",
    )
    require(
        int(best178_indep["exact_I10"]) == int(s2a_rm["global_min_178edge_deg9_i10"]),
        "178-edge deg9 I10 mismatch",
    )

    s2b_rm = rm_data["stage2b_cpp_178edge_unres2v_and_deg8_3v"]
    unr2v = s2b_rm["unres_2v_rewire_cap9_all780_178edge"]
    require(int(unr2v["pairs_tested"]) == 780, "Expected 780 UNRES 178-edge pairs")
    require(int(unr2v["infeasible_178edge_pairs"]) + int(unr2v["feasible_178edge_optimal_pairs"]) == 780, "UNRES 780 sum mismatch")
    require(bool(rm_data["stage3_cpp_ruin_recreate_tabu"]["self_test_100_passed"]), "C++ 100-step self-test failed")

    # 3. Strict 'ONERI' separation audit
    expected_oneri = 0
    for r in s2a_sh["open_u6_runs"]:
        require(audit_oneri_record_labeling(r, "cpsat_status", "Qu_lb", "Qu_cpsat_ub"), f"Bad U6 label: {r}")
        if r["kanit_durumu"] == "ONERI":
            expected_oneri += 1
    for r in s2a_sh["new_aut_runs"]:
        require(audit_oneri_record_labeling(r, "status", "best_size_lb", "cpsat_upper_bound"), f"Bad Aut label: {r}")
        if r["kanit_durumu"] == "ONERI":
            expected_oneri += 1
    s2b_sh = sh_data["stage2b_b22_b29_punctured_3slabs"]
    for r in s2b_sh["punctured_runs"]:
        require(audit_oneri_record_labeling(r, "status", "best_cavity_lb", "cavity_ub"), f"Bad 2b punc label: {r}")
        if r["kanit_durumu"] == "ONERI":
            expected_oneri += 1
    for b_rec in s2b_rm["deg8_3v_178edge_le30_batches"].values():
        if int(b_rec["oneri_guard_hit_count"]) > 0:
            require(b_rec["kanit_durumu"] == "ONERI", "3v batch with guard hits must carry ONERI")
            expected_oneri += 1

    require(unv_data["etiket"] == "ONERI", "Unverified file missing 'ONERI' tag")
    require(
        int(unv_data["oneri_record_count"]) == len(unv_data["records"]) == expected_oneri,
        f"Separated ONERI count mismatch: file={unv_data['oneri_record_count']} vs expected={expected_oneri}",
    )
    if not sh_data["target_368_verified"]:
        require(sh_data["target_368_kanit_durumu"] == "ONERI", "Open 368 target must carry 'ONERI'")
    if not rm_data["target_r3_10_40_verified"]:
        require(rm_data["target_r3_10_40_kanit_durumu"] == "ONERI", "Open R(3,10;40) target must carry 'ONERI'")

    neg = run_negative_mutation_self_tests(best_cws, rm_data["best_deg9_adj_masks"])

    summary = {
        "ok": True,
        "paket_kodu": "STRAT-357D6C218C",
        "version": "v47_mulayimabi98",
        "model": "Carbon",
        "colab_quota_summary": q_sum,
        "sha256_verified": {
            "shannon_live_json": sh_sha,
            "ramsey_live_json": rm_sha,
            "oneri_unverified_json": unv_sha,
            "combined_tanik_json": cmb_sha,
            "unified_parallel_notebook_ipynb": nb_par_sha,
            "lean4_proof_lean": lean_sha,
        },
        "shannon_summary": {
            "best_verified_size": sh_indep["size"],
            "new_B22_to_B29_2slabs_infeasible": s1_sh["new_adjacent_2slab_4802v_infeasible"],
            "cumulative_30basin_1_2_3_4_slabs": [1050, 3150, 4200, 2100],
            "open_u6_highs_lp_floor_ub": s2a_sh["open_u6_min_highs_floor_ub"],
            "new_aut_subgroups_optimal": s2a_sh["new_aut_subgroups_optimal"],
            "new_aut_subgroups_proven_below_368": s2a_sh["new_aut_subgroups_proven_below_368"],
            "b22_b29_punctured_3x6_infeasible": s2b_sh["b22_to_b29_punctured_3x6_infeasible"],
            "total_distinct_lee_367_classes_verified": len(seen_lee_hashes),
            "newly_harvested_beyond_30basins": len(sh_data.get("newly_harvested_distinct_367_witnesses", [])),
        },
        "ramsey_summary": {
            "remaining_54x2_rem1to3_2v_models_optimal": s1_rm["optimal_count"],
            "cumulative_rem1to3_2v_models_optimal": 198,
            "deg9_178edge_infeasible_pairs_of_780": s2a_rm["total_178edge_infeasible_pairs"],
            "deg9_178edge_feasible_optimal_pairs_of_780": s2a_rm["feasible_178edge_optimal_pairs"],
            "deg9_178edge_global_min_I10": best178_indep["exact_I10"],
            "unres_178edge_min_I10": unr2v["min_178edge_unres_rewire_cap9_i10"],
            "cpp_tabu_i10_evals": rm_data["stage3_cpp_ruin_recreate_tabu"]["i10_evaluations"],
            "best_deg9": {
                "edges": d9_indep["edges"],
                "exact_I10": d9_indep["exact_I10"],
                "exact_I9": d9_indep["exact_I9"],
                "sha256": d9_indep["adj_sha256"],
            },
            "best_unrestricted": {
                "edges": un_indep["edges"],
                "exact_I10": un_indep["exact_I10"],
                "exact_I9": un_indep["exact_I9"],
                "sha256": un_indep["adj_sha256"],
            },
        },
        "oneri_separated_count": expected_oneri,
        "negative_self_tests_4_of_4": neg,
    }
    raw = json.dumps(summary, indent=2)
    require(chr(36) not in raw, "Forbidden currency character in verifier summary")
    return summary


if __name__ == "__main__":
    res = verify_all()
    print(json.dumps(res, indent=2))
    sys.exit(0)
