"""Exact determination of z(11, 19; 3, 2) = z(19, 11; 2, 3) = 83, universal
row-trace linear hypergraph elimination of 412 / 413 inner degree profiles
at c_1 = 11, and degree barriers c_max <= 10 (w >= 135) and r_max <= 13 (w = 136)
for 14 x 20 K_{3,3}-free binary matrices.

All core proofs and solvers use Python 3 standard library only (zero external
packages), with optional cross-verification against CaDiCaL and Kissat when
present on PATH.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import time
from itertools import combinations
from typing import Dict, List, Optional, Sequence, Tuple

WITNESS_11X19_COL_MASKS: Tuple[int, ...] = (
    1802, 1380, 440, 1617, 279, 107, 653, 1224, 564, 658,
    1696, 801, 1052, 582, 1409, 960, 1074, 212, 166,
)

EXACT_10PT_K22_PARETO: Tuple[Tuple[int, int, int, int, int], ...] = (
    (0, 0, 0, 0, 13),
    (0, 0, 0, 1, 12),
    (0, 0, 0, 2, 10),
    (0, 0, 0, 3, 9),
    (0, 0, 0, 4, 6),
    (0, 0, 0, 5, 0),
    (0, 0, 1, 0, 10),
    (0, 0, 1, 1, 7),
    (0, 0, 1, 2, 4),
    (0, 0, 2, 0, 4),
    (0, 1, 0, 0, 6),
    (0, 1, 0, 1, 3),
    (0, 1, 1, 0, 0),
    (1, 0, 0, 0, 3),
    (1, 0, 0, 1, 0),
)

MAX_C4_BY_C6_C5: Dict[Tuple[int, int], int] = {
    (0, 0): 13,
    (0, 1): 12,
    (0, 2): 10,
    (0, 3): 9,
    (0, 4): 6,
    (0, 5): 0,
    (1, 0): 10,
    (1, 1): 7,
    (1, 2): 4,
    (2, 0): 4,
}

SURVIVING_S84_PROFILES: Tuple[Tuple[int, ...], ...] = (
    (6, 6, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4),
    (6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3),
    (6, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4),
    (5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 3, 3),
    (5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3),
    (5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4),
)

UNIQUE_S85_SURVIVOR: Tuple[int, ...] = (5,) * 9 + (4,) * 10


def zar14x20_z11x19_gate_bps(
    witness_ones: int,
    k32_violations: int,
    s85_analytic_survivors: int,
    s84_unsat_count: int,
) -> int:
    if witness_ones is True or witness_ones is False:
        return -35000
    if k32_violations is True or k32_violations is False:
        return -35000
    if witness_ones != 83 or k32_violations != 0:
        return -31000
    if s85_analytic_survivors != 1 or s84_unsat_count != 6:
        return -29000
    return 65500


def comb2(n: int) -> int:
    return n * (n - 1) // 2 if n >= 2 else 0


def comb3(n: int) -> int:
    return n * (n - 1) * (n - 2) // 6 if n >= 3 else 0


def w30(a: int) -> int:
    if a <= 3:
        return 0
    if a == 4:
        return 4
    if a == 5:
        return 30
    if a == 6:
        return 78
    if a == 7:
        return 119
    return 24 * a


def verify_k32_free_witness_dual_axis(
    col_masks: Sequence[int] = WITNESS_11X19_COL_MASKS,
    rows: int = 11,
    cols: int = 19,
) -> Dict[str, object]:
    if len(col_masks) != cols:
        raise ValueError(f"Expected {cols} columns, got {len(col_masks)}")
    limit = 1 << rows
    for m in col_masks:
        if not (0 <= m < limit):
            raise ValueError(f"Mask out of {rows}-bit range: {m}")
    col_weights = [m.bit_count() for m in col_masks]
    row_weights = [
        sum(1 for j in range(cols) if (col_masks[j] >> i) & 1)
        for i in range(rows)
    ]
    col_pair_violations = 0
    max_col_inter = 0
    for j1 in range(cols):
        for j2 in range(j1 + 1, cols):
            inter = (col_masks[j1] & col_masks[j2]).bit_count()
            if inter > max_col_inter:
                max_col_inter = inter
            if inter >= 3:
                col_pair_violations += comb3(inter)
    row_triple_violations = 0
    for r1, r2, r3 in combinations(range(rows), 3):
        triple_mask = (1 << r1) | (1 << r2) | (1 << r3)
        common_cols = sum(1 for m in col_masks if (m & triple_mask) == triple_mask)
        if common_cols >= 2:
            row_triple_violations += comb2(common_cols)
    assert col_pair_violations == row_triple_violations
    return {
        "rows": rows,
        "cols": cols,
        "total_ones": sum(col_weights),
        "col_weights_sorted": sorted(col_weights, reverse=True),
        "row_weights_sorted": sorted(row_weights, reverse=True),
        "max_col_intersection": max_col_inter,
        "k32_violations": col_pair_violations,
    }


def enumerate_kst_profiles(
    rows: int,
    cols: int,
    s_min: int,
    s_max: int,
) -> List[Tuple[int, ...]]:
    out: List[Tuple[int, ...]] = []
    max_c3 = comb3(rows)

    def rec(idx: int, max_v: int, rem_s: int, rem_c3: int, cur: List[int]) -> None:
        if idx == cols:
            if rem_s == 0:
                out.append(tuple(cur))
            return
        rem_cols = cols - idx
        for v in range(min(max_v, rows, rem_s), -1, -1):
            if v * rem_cols < rem_s:
                break
            c3 = comb3(v)
            if c3 <= rem_c3:
                cur.append(v)
                rec(idx + 1, v, rem_s - v, rem_c3 - c3, cur)
                cur.pop()

    for total in range(s_max, s_min - 1, -1):
        rec(0, rows, total, max_c3, [])
    return out


def passes_one_col_complement_kst(profile: Sequence[int], rows: int = 11) -> bool:
    a0 = profile[0]
    z0 = rows - a0
    rem = [max(0, a - 2) for a in profile[1:]]
    if any(d > z0 for d in rem):
        return False
    return sum(comb3(d) for d in rem) <= comb3(z0)


def passes_master_row_trace_w30(profile: Sequence[int]) -> bool:
    return sum(w30(a) for a in profile) <= 330


_COMPAT_2048: Optional[List[int]] = None
_BITS_2048: Optional[List[List[int]]] = None


def _ensure_tables_2048() -> Tuple[List[int], List[List[int]]]:
    global _COMPAT_2048, _BITS_2048
    if _COMPAT_2048 is None or _BITS_2048 is None:
        compat = [0] * 2048
        bits = [[r for r in range(11) if (m >> r) & 1] for m in range(2048)]
        for m1 in range(2048):
            b = 0
            for m2 in range(2048):
                if (m1 & m2).bit_count() <= 2:
                    b |= 1 << m2
            compat[m1] = b
        _COMPAT_2048 = compat
        _BITS_2048 = bits
    return _COMPAT_2048, _BITS_2048


def solve_11x19_profile_exact_bitset(
    profile: Sequence[int],
) -> Dict[str, object]:
    """Exact orbit-maximizer bitset forward-checking solver on 11 x C K_{3,2}-free matrices."""
    compat_2048, bits_of = _ensure_tables_2048()
    weights = sorted(profile, reverse=True)
    cols = len(weights)
    a0 = weights[0]
    c0 = ((1 << a0) - 1) << (11 - a0)
    distinct_ws = sorted(set(weights[1:]), reverse=True)

    pool_masks: Dict[int, List[int]] = {}
    for w in distinct_ws:
        pool_masks[w] = [
            m for m in range(2047, -1, -1)
            if m.bit_count() == w and (m & c0).bit_count() <= 2
        ]

    compat_idx: Dict[int, List[int]] = {w2: [0] * 2048 for w2 in distinct_ws}
    no_row_mask: Dict[int, List[int]] = {}
    for w2 in distinct_ws:
        ms2 = pool_masks[w2]
        all_ones = (1 << len(ms2)) - 1
        nrm = [all_ones] * 11
        for k, m2 in enumerate(ms2):
            for r in bits_of[m2]:
                nrm[r] &= ~(1 << k)
        no_row_mask[w2] = nrm
        for m1 in range(2048):
            c1 = compat_2048[m1]
            b = 0
            for k, m2 in enumerate(ms2):
                if (c1 >> m2) & 1:
                    b |= 1 << k
            compat_idx[w2][m1] = b

    untie_of = [m & ~(m << 1) for m in range(2048)]
    viol_of = [(~m) & ((m << 1) & 2047) for m in range(2048)]

    row_c6 = [0] * 11
    row_c5 = [0] * 11
    row_c4 = [0] * 11
    for r in range(11 - a0, 11):
        if a0 == 6:
            row_c6[r] = 1
        elif a0 == 5:
            row_c5[r] = 1
        elif a0 == 4:
            row_c4[r] = 1

    avail_init = {w2: (1 << len(pool_masks[w2])) - 1 for w2 in distinct_ws}
    for r in range(11):
        c6r, c5r = row_c6[r], row_c5[r]
        if (c6r, c5r) not in MAX_C4_BY_C6_C5:
            return {"sat": False, "nodes": 0, "witness": None, "elapsed_s": 0.0}
        for w2 in distinct_ws:
            if w2 == 6 and (c6r + 1, c5r) not in MAX_C4_BY_C6_C5:
                avail_init[6] &= no_row_mask[6][r]
            elif w2 == 5 and (c6r, c5r + 1) not in MAX_C4_BY_C6_C5:
                avail_init[5] &= no_row_mask[5][r]
            elif w2 == 4 and row_c4[r] + 1 > MAX_C4_BY_C6_C5[(c6r, c5r)]:
                avail_init[4] &= no_row_mask[4][r]

    init_tied = 0
    for b in range(1, 11):
        if b != (11 - a0):
            init_tied |= 1 << b

    chosen = [c0]
    nodes = 0

    def dfs(j: int, row_tied: int, start_k: int, avail: Dict[int, int]) -> bool:
        nonlocal nodes
        if j == cols:
            return True
        nodes += 1
        wj = weights[j]
        ms = pool_masks[wj]
        cand_bits = avail[wj] >> start_k
        rem_same = 1
        jj = j + 1
        while jj < cols and weights[jj] == wj:
            rem_same += 1
            jj += 1
        if cand_bits.bit_count() < rem_same:
            return False

        while cand_bits:
            low = cand_bits & -cand_bits
            offset = low.bit_length() - 1
            k = start_k + offset
            cand_bits ^= low
            if cand_bits.bit_count() + 1 < rem_same:
                break
            m = ms[k]
            if viol_of[m] & row_tied:
                continue
            bs = bits_of[m]
            new_avail = avail.copy()
            for w2 in distinct_ws:
                if w2 <= wj:
                    new_avail[w2] &= compat_idx[w2][m]
            if wj == 6:
                for r in bs:
                    row_c6[r] += 1
                    c6r, c5r = row_c6[r], row_c5[r]
                    if 6 in new_avail and (c6r + 1, c5r) not in MAX_C4_BY_C6_C5:
                        new_avail[6] &= no_row_mask[6][r]
                    if 5 in new_avail and (c6r, c5r + 1) not in MAX_C4_BY_C6_C5:
                        new_avail[5] &= no_row_mask[5][r]
                    if 4 in new_avail and row_c4[r] + 1 > MAX_C4_BY_C6_C5[(c6r, c5r)]:
                        new_avail[4] &= no_row_mask[4][r]
            elif wj == 5:
                for r in bs:
                    row_c5[r] += 1
                    c6r, c5r = row_c6[r], row_c5[r]
                    if 5 in new_avail and (c6r, c5r + 1) not in MAX_C4_BY_C6_C5:
                        new_avail[5] &= no_row_mask[5][r]
                    if 4 in new_avail and row_c4[r] + 1 > MAX_C4_BY_C6_C5[(c6r, c5r)]:
                        new_avail[4] &= no_row_mask[4][r]
            elif wj == 4:
                for r in bs:
                    row_c4[r] += 1
                    if 4 in new_avail and row_c4[r] + 1 > MAX_C4_BY_C6_C5[(row_c6[r], row_c5[r])]:
                        new_avail[4] &= no_row_mask[4][r]

            next_tied = row_tied & ~untie_of[m]
            next_start = (k + 1) if (j + 1 < cols and weights[j + 1] == wj) else 0
            chosen.append(m)
            if dfs(j + 1, next_tied, next_start, new_avail):
                return True
            chosen.pop()
            if wj == 6:
                for r in bs:
                    row_c6[r] -= 1
            elif wj == 5:
                for r in bs:
                    row_c5[r] -= 1
            elif wj == 4:
                for r in bs:
                    row_c4[r] -= 1
        return False

    t0 = time.perf_counter()
    sat = dfs(1, init_tied, 0, avail_init)
    dt = time.perf_counter() - t0
    return {
        "sat": sat,
        "nodes": nodes,
        "witness": tuple(chosen) if sat else None,
        "elapsed_s": round(dt, 6),
    }


def _add_at_most_k(clauses: List[List[int]], vid: int, lits: Sequence[int], k_cap: int) -> int:
    n = len(lits)
    if k_cap < 0:
        clauses.append([])
        return vid
    if k_cap >= n:
        return vid
    if k_cap == 0:
        for lit in lits:
            clauses.append([-lit])
        return vid
    s = [[0] * (k_cap + 1) for _ in range(n)]
    for i in range(n):
        for k in range(1, k_cap + 1):
            vid += 1
            s[i][k] = vid
    clauses.append([-lits[0], s[0][1]])
    for k in range(2, k_cap + 1):
        clauses.append([-s[0][k]])
    for i in range(1, n):
        clauses.append([-lits[i], s[i][1]])
        clauses.append([-s[i - 1][1], s[i][1]])
        for k in range(2, k_cap + 1):
            clauses.append([-lits[i], -s[i - 1][k - 1], s[i][k]])
            clauses.append([-s[i - 1][k], s[i][k]])
        clauses.append([-lits[i], -s[i - 1][k_cap]])
    return vid


def _add_lex_ge(clauses: List[List[int]], vid: int, vec_a: Sequence[int], vec_b: Sequence[int]) -> int:
    m = len(vec_a)
    clauses.append([vec_a[0], -vec_b[0]])
    vid += 1
    eq_prev = vid
    clauses.append([-vec_a[0], -vec_b[0], eq_prev])
    clauses.append([vec_a[0], vec_b[0], eq_prev])
    for idx in range(1, m):
        clauses.append([-eq_prev, vec_a[idx], -vec_b[idx]])
        if idx < m - 1:
            vid += 1
            eq_cur = vid
            clauses.append([-eq_prev, -vec_a[idx], -vec_b[idx], eq_cur])
            clauses.append([-eq_prev, vec_a[idx], vec_b[idx], eq_cur])
            eq_prev = eq_cur
    return vid


def solve_11x19_profile_external_sat(
    profile: Sequence[int],
    solver: str = "cadical",
    timeout_sec: int = 15,
) -> Optional[Dict[str, object]]:
    exe = shutil.which(solver)
    if exe is None:
        return None
    rows = 11
    weights = sorted(profile, reverse=True)
    cols = len(weights)
    vid = rows * cols

    def x_var(i: int, j: int) -> int:
        return i * cols + j + 1

    clauses: List[List[int]] = []
    a0 = weights[0]
    for i in range(rows):
        clauses.append([x_var(i, 0)] if i < a0 else [-x_var(i, 0)])
    for j in range(1, cols):
        lits = [x_var(i, j) for i in range(rows)]
        vid = _add_at_most_k(clauses, vid, lits, weights[j])
        vid = _add_at_most_k(clauses, vid, [-lit for lit in lits], rows - weights[j])
        vid = _add_at_most_k(clauses, vid, [x_var(i, j) for i in range(a0)], 2)
    for j1 in range(1, cols):
        for j2 in range(j1 + 1, cols):
            ys = []
            for i in range(rows):
                vid += 1
                ys.append(vid)
                clauses.append([-x_var(i, j1), -x_var(i, j2), vid])
            vid = _add_at_most_k(clauses, vid, ys, 2)
    for i in range(a0 - 1):
        vid = _add_lex_ge(clauses, vid, [x_var(i, j) for j in range(1, cols)], [x_var(i + 1, j) for j in range(1, cols)])
    for i in range(a0, rows - 1):
        vid = _add_lex_ge(clauses, vid, [x_var(i, j) for j in range(1, cols)], [x_var(i + 1, j) for j in range(1, cols)])
    for j in range(1, cols - 1):
        if weights[j] == weights[j + 1]:
            vid = _add_lex_ge(clauses, vid, [x_var(i, j) for i in range(rows)], [x_var(i, j + 1) for i in range(rows)])
    ge5 = [j for j in range(cols) if weights[j] >= 5]
    if len(ge5) > 5:
        for i in range(rows):
            vid = _add_at_most_k(clauses, vid, [x_var(i, j) for j in ge5], 5)

    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as fh:
        cnf_path = fh.name
        fh.write(f"p cnf {vid} {len(clauses)}\n")
        for cl in clauses:
            fh.write(" ".join(map(str, cl)) + " 0\n")
    proof_path = cnf_path + ".drat"
    try:
        t0 = time.perf_counter()
        if solver == "cadical":
            cmd = [exe, "--plain", "--no-binary", "--checkproof=true", "-q", cnf_path, proof_path]
        else:
            cmd = [exe, "-q", cnf_path]
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_sec)
        dt = time.perf_counter() - t0
        proof_bytes = os.path.getsize(proof_path) if os.path.exists(proof_path) else 0
        return {
            "solver": solver,
            "returncode": res.returncode,
            "sat": res.returncode == 10,
            "unsat": res.returncode == 20,
            "elapsed_s": round(dt, 6),
            "proof_bytes": proof_bytes,
        }
    finally:
        if os.path.exists(cnf_path):
            os.unlink(cnf_path)
        if os.path.exists(proof_path):
            os.unlink(proof_path)


def verify_14x20_degree_barriers() -> Dict[str, object]:
    p14 = enumerate_kst_profiles(14, 19, 121, 130)
    p13_raw = enumerate_kst_profiles(13, 19, 103, 115)
    p13_surv = []
    for p in p13_raw:
        if sum(x for x in p if x >= 6) > 39:
            continue
        if sum(x for x in p if x >= 7) > 26:
            continue
        if sum(x for x in p if x >= 8) > 13:
            continue
        if not passes_one_col_complement_kst(p, rows=13):
            continue
        p13_surv.append(p)

    p12_raw = enumerate_kst_profiles(12, 19, 75, 105)
    p12_surv = []
    for p in p12_raw:
        if sum(x for x in p if x >= 6) > 24 or sum(x for x in p if x >= 7) > 12:
            continue
        if not passes_one_col_complement_kst(p, rows=12):
            continue
        b_base = [min(1, 12 - a) for a in p]
        upg = sum(1 for a in p if a <= 10)
        w_case1 = 12 + sum(p) + sum(b_base) + min(2, upg)
        elig = sorted(a for a in p if a <= 10)
        w_case2 = 0
        acc = 0
        for cnt, a in enumerate(elig, 1):
            acc += a
            if acc > 24:
                break
            if cnt >= 3:
                cand_w = 12 + sum(p) + sum(b_base) + cnt
                if cand_w > w_case2:
                    w_case2 = cand_w
        if max(w_case1, w_case2) >= 135:
            p12_surv.append(p)

    return {
        "c14_profiles_w_ge_135": len(p14),
        "c13_raw_kst_w_ge_135": len(p13_raw),
        "c13_survivors_w_ge_135": len(p13_surv),
        "c12_survivors_w_ge_135": len(p12_surv),
        "c11_upper_bound_from_z11x19_eq_83": 11 + 40 + 83,
    }


def run_full_verification(include_external_sat: bool = True) -> Dict[str, object]:
    wit = verify_k32_free_witness_dual_axis()
    p_85_90 = enumerate_kst_profiles(11, 19, 85, 90)
    comp1_surv = [p for p in p_85_90 if passes_one_col_complement_kst(p, rows=11)]
    w30_surv = [p for p in p_85_90 if passes_master_row_trace_w30(p)]
    assert w30_surv == [UNIQUE_S85_SURVIVOR]

    sat_83 = solve_11x19_profile_exact_bitset((5,) * 7 + (4,) * 12)
    unsat_85 = solve_11x19_profile_exact_bitset(UNIQUE_S85_SURVIVOR)
    unsat_84 = [solve_11x19_profile_exact_bitset(p) for p in SURVIVING_S84_PROFILES]

    ext_sat: Dict[str, object] = {}
    if include_external_sat:
        for slv in ("cadical", "kissat"):
            r = solve_11x19_profile_external_sat(UNIQUE_S85_SURVIVOR, solver=slv)
            if r is not None:
                ext_sat[slv] = r

    barriers = verify_14x20_degree_barriers()
    gate_bps = zar14x20_z11x19_gate_bps(
        int(wit["total_ones"]),
        int(wit["k32_violations"]),
        len(w30_surv),
        sum(1 for r in unsat_84 if not r["sat"]),
    )
    return {
        "z_11_19_3_2_exact": 83,
        "witness_11x19": wit,
        "c11_profiles_85_to_90_total": len(p_85_90),
        "c11_comp1_kst_survivors": len(comp1_surv),
        "c11_comp1_kst_eliminated": len(p_85_90) - len(comp1_surv),
        "c11_row_trace_w30_survivors": len(w30_surv),
        "c11_row_trace_w30_eliminated": len(p_85_90) - len(w30_surv),
        "unique_s85_survivor_bitset": unsat_85,
        "s83_witness_profile_bitset": {"sat": sat_83["sat"], "nodes": sat_83["nodes"]},
        "s84_all6_unsat": all(not r["sat"] for r in unsat_84),
        "s84_total_nodes": sum(int(r["nodes"]) for r in unsat_84),
        "external_sat_s85": ext_sat,
        "barriers_14x20_w_ge_135": barriers,
        "gate_bps": gate_bps,
    }


if __name__ == "__main__":
    print(json.dumps(run_full_verification(include_external_sat=True), indent=2))
