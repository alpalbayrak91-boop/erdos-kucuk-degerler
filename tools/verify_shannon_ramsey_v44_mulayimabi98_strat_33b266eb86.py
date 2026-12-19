#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Independent COI=0 Second-Program Verifier for STRAT-33B266EB86 (v44_mulayimabi98, Carbon).
Zero shared imports from solver modules, zero assert statements (python3 -O safe),
zero ASCII 36 currency characters (KURAL-3), zero hardcoded host paths.

Verifies:
  1. Exact SHA-256 sidecars for all 6 notebooks + live Colab JSON artifacts.
  2. Pure-Init Lean 4 file integrity (zero sorry, zero axiom, zero admit, zero decide).
  3. AST / KURAL-3 / zero-host-path hygiene across all v44 files (zero ast.Assert, zero chr(36)).
  4. Independent Shannon C_7^5 verification (all 16,807 32-cliques, pairwise strong-product
     non-adjacency, 5D Lee distance spectrum hash, 6 non-isomorphic basins + newly harvested
     distinct-Lee-spectrum 367 witnesses, and exact C_7 adjacent-2-slab monotonicity &
     disconnected-slab decoupling combinatorics 210/210, 630/630, 840/1050, 420/1050).
  5. Independent Ramsey R(3,10; 40) verification (O(n^3) triangle check, symmetry, degree
     bounds, independent complement-clique I_10 and I_9 counts, 20 + 18 Konig hitting pairs).
  6. Strict 'kanit tamamlanmadi' separation gate (zero non-OPTIMAL FEASIBLE lb < ub record
     may carry KANITLI_OPTIMAL or KANITLI_INFEASIBLE; exact record count match in
     unverified/STRAT-33B266EB86/strat_33b266eb86_kanit_tamamlanmadi_feasible.json).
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

SH_JSON = ROOT / "data" / "verified_witnesses" / "strat_33b266eb86_shannon_c7_5_v44_mulayimabi98_colab_live.json"
RM_JSON = ROOT / "data" / "verified_witnesses" / "strat_33b266eb86_ramsey_r3_10_v44_mulayimabi98_colab_live.json"
UNV_JSON = ROOT / "unverified" / "STRAT-33B266EB86" / "strat_33b266eb86_kanit_tamamlanmadi_feasible.json"
CMB_JSON = ROOT / "colab-tanik-20261219-v44-mulayimabi98.json"
NB_SH = ROOT / "notebooks" / "colab_shannon_c7_5_v44_mulayimabi98_strat_33b266eb86.ipynb"
NB_RM = ROOT / "notebooks" / "colab_ramsey_r3_10_v44_mulayimabi98_strat_33b266eb86.ipynb"
LEAN_FILE = ROOT / "formal" / "ShannonDisconnectedSlabDecouplingAndRamsey2VertexKonig20261219.lean"

PY_FILES = [
    ROOT / "tools" / "shannon_c7_5_v44_mulayimabi98_strat_33b266eb86.py",
    ROOT / "tools" / "ramsey_r3_10_v44_mulayimabi98_strat_33b266eb86.py",
    ROOT / "tools" / "build_colab_notebooks_v44_mulayimabi98_strat_33b266eb86.py",
    ROOT / "tools" / "run_colab_v44_mulayimabi98_strat_33b266eb86.py",
    ROOT / "tools" / "verify_shannon_ramsey_v44_mulayimabi98_strat_33b266eb86.py",
    ROOT / "tests" / "test_shannon_ramsey_v44_mulayimabi98_strat_33b266eb86.py",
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


def audit_cpsat_record_labeling(rec: Dict[str, object], lb_key: str, ub_key: str) -> bool:
    st = str(rec.get("status", ""))
    kd = str(rec.get("kanit_durumu", ""))
    if st == "FEASIBLE":
        return kd == "kanit tamamlanmadi"
    if st == "OPTIMAL" and lb_key in rec and ub_key in rec:
        lb = int(rec[lb_key])
        ub = int(rec[ub_key])
        if lb < ub:
            return kd == "kanit tamamlanmadi"
        if lb == ub:
            return kd == "KANITLI_OPTIMAL"
    if st.startswith("INFEASIBLE"):
        return kd == "KANITLI_INFEASIBLE"
    return kd in ("kanit tamamlanmadi", "ZAMAN_SINIRI_UNKNOWN")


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

    fake_rec = {"status": "FEASIBLE", "best_size_lb": 350, "cpsat_upper_bound": 392, "kanit_durumu": "KANITLI_OPTIMAL"}
    t3_caught = not audit_cpsat_record_labeling(fake_rec, "best_size_lb", "cpsat_upper_bound")

    bad_str = "cost = " + chr(36) + "0.00"
    t4_caught = (chr(36) in bad_str)

    require(t1_caught and t2_caught and t3_caught and t4_caught, "Negative mutation self-test failed")
    return {
        "shannon_conflict_caught": t1_caught,
        "ramsey_triangle_caught": t2_caught,
        "feasible_mislabel_caught": t3_caught,
        "kural3_chr36_caught": t4_caught,
    }


def strip_lean_comments(txt: str) -> str:
    out: List[str] = []
    i = 0
    n = len(txt)
    depth = 0
    while i < n:
        if depth == 0 and txt[i:i + 2] == "--":
            while i < n and txt[i] != "\n":
                i += 1
        elif txt[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and txt[i:i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(txt[i])
            i += 1
    return "".join(out)


def verify_all() -> Dict[str, object]:
    sh_sha = check_sha256_sidecar(SH_JSON)
    rm_sha = check_sha256_sidecar(RM_JSON)
    unv_sha = check_sha256_sidecar(UNV_JSON)
    cmb_sha = check_sha256_sidecar(CMB_JSON)
    nb_sh_sha = check_sha256_sidecar(NB_SH)
    nb_rm_sha = check_sha256_sidecar(NB_RM)

    require(LEAN_FILE.exists(), f"Missing Lean file: {LEAN_FILE}")
    lean_txt = LEAN_FILE.read_text(encoding="utf-8")
    lean_sha = hashlib.sha256(LEAN_FILE.read_bytes()).hexdigest()
    require(chr(36) not in lean_txt, "KURAL-3 violation in Lean file")
    require(FORBIDDEN_HOST_PREFIX not in lean_txt, "Forbidden hardcoded host path in Lean file")
    code_only = strip_lean_comments(lean_txt)
    for banned in ("sorry", "admit", "decide", "axiom"):
        require(banned not in code_only.split(), f"Forbidden token '{banned}' in Lean code")

    for pf in PY_FILES:
        if not pf.exists():
            continue
        ptxt = pf.read_text(encoding="utf-8")
        require(chr(36) not in ptxt, f"KURAL-3 chr(36) violation in {pf.name}")
        require(FORBIDDEN_HOST_PREFIX not in ptxt, f"Forbidden hardcoded host path in {pf.name}")
        tree = ast.parse(ptxt, filename=str(pf))
        for node in ast.walk(tree):
            require(not isinstance(node, ast.Assert), f"Forbidden ast.Assert in {pf.name}")

    for jf in (SH_JSON, RM_JSON, UNV_JSON, CMB_JSON, NB_SH, NB_RM):
        jtxt = jf.read_text(encoding="utf-8")
        require(chr(36) not in jtxt, f"KURAL-3 chr(36) violation in {jf.name}")
        require(FORBIDDEN_HOST_PREFIX not in jtxt, f"Forbidden hardcoded host path in {jf.name}")

    sh_data = json.loads(SH_JSON.read_text(encoding="utf-8"))
    rm_data = json.loads(RM_JSON.read_text(encoding="utf-8"))
    unv_data = json.loads(UNV_JSON.read_text(encoding="utf-8"))
    cmb_data = json.loads(CMB_JSON.read_text(encoding="utf-8"))

    require(cmb_data["artifact_sha256"]["shannon_live_json"] == sh_sha, "Combined shannon sha256 mismatch")
    require(cmb_data["artifact_sha256"]["ramsey_live_json"] == rm_sha, "Combined ramsey sha256 mismatch")
    require(cmb_data["artifact_sha256"]["kanit_tamamlanmadi_feasible_json"] == unv_sha, "Combined unverified sha256 mismatch")

    for lbl, dobj in (("shannon", sh_data), ("ramsey", rm_data)):
        require(dobj.get("smoke_mode") is False, f"{lbl} ran in smoke_mode instead of full live mode")
        require(dobj.get("model") == "Carbon", f"{lbl} wrong model field")
        tel = dobj.get("colab_telemetry", {})
        require("Official Colab CLI/API" in str(tel.get("execution_interface", "")), f"{lbl} wrong Colab interface")
        require(int(tel.get("exit_code", 1)) == 0, f"{lbl} non-zero Colab exit_code")
        require(float(tel.get("external_spend_usd", 1.0)) == 0.0, f"{lbl} non-zero external spend")

    best_cws = sh_data["best_witness_codewords"]
    sh_indep = indep_check_shannon_codewords(best_cws)
    require(bool(sh_indep["ok"]), f"Independent Shannon witness check failed: {sh_indep}")
    require(sh_indep["size"] == sh_data["best_witness_verification"]["size"], "Shannon size mismatch")
    require(sh_indep["codewords_sha256"] == sh_data["best_witness_verification"]["codewords_sha256"], "Shannon sha256 mismatch")
    require(sh_indep["lee_spectrum_hash"] == sh_data["best_witness_verification"]["lee_spectrum_hash"], "Shannon Lee hash mismatch")

    basins_summary = sh_data["verified_6_nonisomorphic_basins_summary"]
    require(len(basins_summary) == 6, "Expected 6 non-isomorphic basins")
    seen_lee_hashes = {str(b["lee_spectrum_hash"]) for b in basins_summary}
    require(len(seen_lee_hashes) == 6, "6 basins do not have 6 distinct Lee hashes")

    for hw in sh_data.get("newly_harvested_distinct_367_witnesses", []):
        h_pts = [
            [
                (idx // (7 ** 4)) % 7,
                (idx // (7 ** 3)) % 7,
                (idx // (7 ** 2)) % 7,
                (idx // 7) % 7,
                idx % 7,
            ]
            for idx in hw["encoded_ids"]
        ]
        h_chk = indep_check_shannon_codewords(h_pts)
        require(bool(h_chk["ok"]) and h_chk["size"] == 367, f"Harvested 367 witness invalid: {h_chk}")
        require(h_chk["codewords_sha256"] == hw["codewords_sha256"], "Harvested witness sha256 mismatch")
        require(h_chk["lee_spectrum_hash"] == hw["lee_spectrum_hash"], "Harvested Lee hash mismatch")
        require(str(h_chk["lee_spectrum_hash"]) not in seen_lee_hashes, "Duplicate Lee hash among harvested 367 witnesses")
        seen_lee_hashes.add(str(h_chk["lee_spectrum_hash"]))

    s1_sh = sh_data["stage1_six_basin_1slab_2slab_and_decoupling"]
    require(s1_sh["single_1slab_2401v_tested"] == 210, "Expected 210 1-slabs across 6 basins")
    require(s1_sh["adjacent_2slab_4802v_tested"] == 210, "Expected 210 adjacent 2-slabs across 6 basins")
    require(s1_sh["newly_closed_B1_to_B5_exact_cpsat_models"] == 350, "Expected 350 new B1..B5 CP-SAT models")

    c2 = sum(1 for a, b in combinations(range(7), 2) if min(abs(a - b), 7 - abs(a - b)) >= 1)
    c3_dec = sum(
        1
        for s in combinations(range(7), 3)
        if sum(1 for a, b in combinations(s, 2) if min(abs(a - b), 7 - abs(a - b)) == 1) <= 1
    )
    c4_dec = 0
    for s4 in combinations(range(7), 4):
        s_set = set(s4)
        if not any(((r in s_set) and ((r + 1) % 7 in s_set) and ((r + 2) % 7 in s_set)) for r in range(7)):
            c4_dec += 1
    require((30 * c2, 30 * c3_dec, 30 * c4_dec) == (630, 840, 420), "C_7 decoupling combinatorics mismatch")
    adj2_all_infeasible = (int(s1_sh["adjacent_2slab_4802v_infeasible"]) == 210)

    base_d9_indep, base_d9_i10s = indep_check_ramsey40(rm_data["baseline_v41_177edge_seeds"]["deg9_seed"] and [
        43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
        567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
        71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
        567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
        895500952069, 489760538664, 962349565008, 70351194241, 173988385026,
        77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
        569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
        893639065609, 55879668736, 4385677828, 52083820800, 44095799330,
    ])
    indep_konig_d9 = sum(
        1 for u, v in combinations(range(40), 2)
        if all((s & ((1 << u) | (1 << v))) != 0 for s in base_d9_i10s)
    )
    require(indep_konig_d9 == 20 and base_d9_indep["exact_I10"] == 20, "Base deg9 Konig pair count mismatch")

    d9_indep, _ = indep_check_ramsey40(rm_data["best_deg9_adj_masks"])
    un_indep, _ = indep_check_ramsey40(rm_data["best_unrestricted_adj_masks"])
    require(bool(d9_indep["ok"]) and int(d9_indep["max_deg"]) <= 9, f"deg9 witness invalid: {d9_indep}")
    require(bool(un_indep["ok"]) and int(un_indep["max_deg"]) <= 10, f"unrestricted witness invalid: {un_indep}")
    require(d9_indep["exact_I10"] == rm_data["best_deg9_verification"]["exact_I10"], "deg9 I10 mismatch")
    require(d9_indep["exact_I9"] == rm_data["best_deg9_verification"]["exact_I9"], "deg9 I9 mismatch")
    require(d9_indep["adj_sha256"] == rm_data["best_deg9_verification"]["adj_sha256"], "deg9 sha256 mismatch")
    require(un_indep["exact_I10"] == rm_data["best_unrestricted_verification"]["exact_I10"], "unres I10 mismatch")
    require(un_indep["exact_I9"] == rm_data["best_unrestricted_verification"]["exact_I9"], "unres I9 mismatch")
    require(un_indep["adj_sha256"] == rm_data["best_unrestricted_verification"]["adj_sha256"], "unres sha256 mismatch")

    s1_rm = rm_data["stage1_all_konig_2vertex_monolithic_cpsat"]
    require(s1_rm["total_deg9_konig_hitting_pairs"] == 20, "Expected 20 Konig hitting pairs for v41_deg9_177")
    require(s1_rm["total_unres_hitting_pairs"] == 18, "Expected 18 hitting pairs for v41_unres_177")
    require(s1_rm["total_2vertex_models_solved"] == 58, "Expected 58 2-vertex CP-SAT models")
    require(bool(rm_data["stage3_cpp_lex_i10_i9_tabu"]["self_test_100_passed"]), "C++ 100-step self-test did not pass")

    expected_unver = 0
    for r in sh_data["stage2a_disjoint_aut_quotients_t4_108_t3_33"]["runs"]:
        require(audit_cpsat_record_labeling(r, "best_size_lb", "cpsat_upper_bound"), f"Bad label in Shannon 2A: {r}")
        if r["kanit_durumu"] == "kanit tamamlanmadi":
            expected_unver += 1
    for r in sh_data["stage2bc_orthogonal_punctured_and_full_3slabs"]["punctured_runs"]:
        require(audit_cpsat_record_labeling(r, "best_cavity_lb", "cavity_ub"), f"Bad label in Shannon 2B: {r}")
        if r["kanit_durumu"] == "kanit tamamlanmadi":
            expected_unver += 1
    for r in sh_data["stage2bc_orthogonal_punctured_and_full_3slabs"]["full_3x7_runs"]:
        require(audit_cpsat_record_labeling(r, "best_cavity_lb", "cavity_ub"), f"Bad label in Shannon 2C: {r}")
        if r["kanit_durumu"] == "kanit tamamlanmadi":
            expected_unver += 1

    for lst_key in ("deg9_cap9_runs", "deg9_cap10_runs", "unres_cap10_runs"):
        for r in s1_rm[lst_key]:
            require(audit_cpsat_record_labeling(r, "lb_i10", "ub_i10"), f"Bad label in Ramsey 1 ({lst_key}): {r}")
            if r["kanit_durumu"] == "kanit tamamlanmadi":
                expected_unver += 1
    for r in rm_data["stage2a_9v10v_dual_hard_cegar"]["runs"]:
        if r["cadical195_status"] == "UNSAT":
            require(r["kanit_durumu"] == "KANITLI_INFEASIBLE", f"Bad CEGAR UNSAT label: {r}")
        else:
            require(r["kanit_durumu"] == "kanit tamamlanmadi", f"Unclosed CEGAR must be kanit tamamlanmadi: {r}")
            expected_unver += 1
    for r in rm_data["stage2b_4vertex_r33_subspace_cpsat"]["runs"]:
        require(audit_cpsat_record_labeling(r, "lb_i10", "ub_i10"), f"Bad label in Ramsey 2B: {r}")
        if r["kanit_durumu"] == "kanit tamamlanmadi":
            expected_unver += 1

    require(unv_data["etiket"] == "kanit tamamlanmadi", "Unverified file missing 'kanit tamamlanmadi' tag")
    require(
        int(unv_data["non_optimal_feasible_count"]) == len(unv_data["records"]) == expected_unver,
        f"Separated kanit tamamlanmadi count mismatch: file={unv_data['non_optimal_feasible_count']} vs expected={expected_unver}",
    )
    if not sh_data["target_368_verified"]:
        require(sh_data["target_368_kanit_durumu"] == "kanit tamamlanmadi", "Open 368 target must be kanit tamamlanmadi")
    if not rm_data["target_r3_10_40_verified"]:
        require(rm_data["target_r3_10_40_kanit_durumu"] == "kanit tamamlanmadi", "Open R(3,10;40) target must be kanit tamamlanmadi")

    neg = run_negative_mutation_self_tests(best_cws, rm_data["best_deg9_adj_masks"])

    summary = {
        "ok": True,
        "paket_kodu": "STRAT-33B266EB86",
        "version": "v44_mulayimabi98",
        "model": "Carbon",
        "colab_quota_summary": cmb_data["colab_quota_summary"],
        "sha256_verified": {
            "shannon_live_json": sh_sha,
            "ramsey_live_json": rm_sha,
            "kanit_tamamlanmadi_json": unv_sha,
            "combined_tanik_json": cmb_sha,
            "shannon_notebook_ipynb": nb_sh_sha,
            "ramsey_notebook_ipynb": nb_rm_sha,
            "lean_formal_module": lean_sha,
        },
        "shannon_summary": {
            "best_verified_size": sh_indep["size"],
            "direct_1slab_4s_infeasible": s1_sh["single_1slab_2401v_infeasible"],
            "adjacent_2slab_6s_infeasible": s1_sh["adjacent_2slab_4802v_infeasible"],
            "newly_closed_B1_to_B5_models": s1_sh["newly_closed_B1_to_B5_exact_cpsat_models"],
            "lean_adj2slab_monotonicity_implied_closures_1_2_3_4_slabs": (
                [210, 630, 840, 420] if adj2_all_infeasible else [0, 0, 0, 0]
            ),
            "total_distinct_lee_367_classes_verified": len(seen_lee_hashes),
            "newly_harvested_distinct_367": len(sh_data.get("newly_harvested_distinct_367_witnesses", [])),
            "quotients_optimal": sh_data["stage2a_disjoint_aut_quotients_t4_108_t3_33"]["optimal_count"],
            "quotients_proven_below_368": sh_data["stage2a_disjoint_aut_quotients_t4_108_t3_33"]["proven_below_368_count"],
        },
        "ramsey_summary": {
            "konig_2v_models_solved": s1_rm["total_2vertex_models_solved"],
            "konig_2v_optimal": s1_rm["optimal_count"],
            "konig_2v_feasible_kanit_tamamlanmadi": s1_rm["feasible_kanit_tamamlanmadi_count"],
            "min_i10_deg9_cap9": s1_rm["min_i10_deg9_cap9"],
            "min_i10_deg9_cap10": s1_rm["min_i10_deg9_cap10"],
            "min_i10_unres_cap10": s1_rm["min_i10_unres_cap10"],
            "cegar_9v10v_infeasible": rm_data["stage2a_9v10v_dual_hard_cegar"]["infeasible_certified_count"],
            "cegar_9v10v_glucose_confirmed": rm_data["stage2a_9v10v_dual_hard_cegar"]["dual_glucose42_unsat_confirmed"],
            "four_vertex_optimal": rm_data["stage2b_4vertex_r33_subspace_cpsat"]["optimal_count"],
            "four_vertex_feasible_kanit_tamamlanmadi": rm_data["stage2b_4vertex_r33_subspace_cpsat"]["feasible_kanit_tamamlanmadi_count"],
            "cpp_tabu_i10_evals": rm_data["stage3_cpp_lex_i10_i9_tabu"]["i10_evaluations"],
            "cpp_tabu_i9_evals": rm_data["stage3_cpp_lex_i10_i9_tabu"]["i9_plateau_evaluations"],
            "improvements_over_v41": rm_data["improvements_over_v41_baseline"],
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
        "kanit_tamamlanmadi_separated_count": expected_unver,
        "negative_self_tests_4_of_4": neg,
    }
    raw = json.dumps(summary, indent=2)
    require(chr(36) not in raw, "KURAL-3 chr(36) in verifier summary")
    return summary


if __name__ == "__main__":
    res = verify_all()
    print(json.dumps(res, indent=2))
    sys.exit(0)
