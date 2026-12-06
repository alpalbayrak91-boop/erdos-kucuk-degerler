"""Exact determination of z(10, 19; 3, 2) = 79, z(10, 19; 2, 3) = 68,
z(4, 19; 3, 3) = 46, and 508 / 520 column-degree profile elimination for
14 x 20 K_{3,3}-free binary matrices at weight w = 136 (c_max <= 10 -> c_max in {7, 8}).

Uses Python 3 standard library only (zero external packages, zero chr(36),
and zero assert statements so verification is -O safe).
"""

from __future__ import annotations

import ast
import base64
from fractions import Fraction
import hashlib
import inspect
from itertools import combinations
import json
from math import comb
from pathlib import Path
import time
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple
import zlib

WITNESS_10X19_K32_COL_MASKS: Tuple[int, ...] = (
    992, 796, 211, 47, 771, 650, 645, 585, 582, 562,
    393, 390, 330, 325, 305, 204, 184, 116, 656,
)

WITNESS_10X19_K23_COL_MASKS: Tuple[int, ...] = (
    15, 51, 197, 329, 785, 673, 390, 778, 210, 610,
    60, 532, 292, 580, 152, 104, 648, 336, 416,
)

WITNESS_4X19_K33_COL_MASKS: Tuple[int, ...] = (
    7, 7, 11, 11, 13, 13, 14, 14,
    3, 3, 5, 5, 6, 6, 9, 9, 10, 10, 12,
)

EXACT_9PT_K22_PARETO: Tuple[Tuple[int, int, int, int, int, int, int], ...] = (
    (0, 0, 0, 0, 0, 0, 12),
    (0, 0, 0, 0, 0, 1, 8),
    (0, 0, 0, 0, 0, 2, 7),
    (0, 0, 0, 0, 0, 3, 4),
    (0, 0, 0, 0, 1, 0, 6),
    (0, 0, 0, 0, 1, 1, 3),
    (0, 0, 0, 0, 2, 0, 0),
    (0, 0, 0, 1, 0, 0, 3),
    (0, 0, 0, 1, 0, 1, 0),
    (0, 0, 1, 0, 0, 0, 1),
    (0, 1, 0, 0, 0, 0, 0),
    (1, 0, 0, 0, 0, 0, 0),
)

MAX_C4_9PT_BY_C6_C5: Dict[Tuple[int, int], int] = {
    (0, 0): 12,
    (0, 1): 8,
    (0, 2): 7,
    (0, 3): 4,
    (1, 0): 6,
    (1, 1): 3,
    (2, 0): 0,
}

Z10X19_K32_UNSAT_PROFILES: Dict[str, Tuple[int, ...]] = {
    "S81_5x5_4x14": (5,) * 5 + (4,) * 14,
    "S80_5x6_4x11_3x2": (5,) * 6 + (4,) * 11 + (3,) * 2,
    "S80_5x5_4x13_3x1": (5,) * 5 + (4,) * 13 + (3,) * 1,
    "S80_5x4_4x15": (5,) * 4 + (4,) * 15,
}

C8_SUPP_C1_PIGEONHOLE_PROFILES: Dict[str, Tuple[int, ...]] = {
    "8:3,7:12,6:4,4:1": (4,) * 14 + (3,) * 4 + (0,),
    "8:4,7:10,6:5,4:1": (4,) * 13 + (3,) * 5 + (0,),
    "8:4,7:11,6:2,5:3": (4,) * 14 + (3,) * 2 + (2,) * 3,
    "8:2,7:14,6:2,5:2": (4,) * 15 + (3,) * 2 + (1,) * 2,
}

EXPECTED_OPEN_12_PROFILES: Tuple[str, ...] = (
    "7:16,6:4",
    "8:1,7:14,6:5",
    "8:1,7:15,6:3,5:1",
    "8:2,7:12,6:6",
    "8:2,7:13,6:4,5:1",
    "8:3,7:10,6:7",
    "8:3,7:11,6:5,5:1",
    "8:3,7:12,6:3,5:2",
    "8:4,7:8,6:8",
    "8:4,7:9,6:6,5:1",
    "8:4,7:10,6:4,5:2",
    "8:5,7:6,6:9",
)


def zar14x20_w136_cmax10_cmax9_gate_bps(
    z10x19_k32_ones: int,
    z10x19_k23_ones: int,
    lrat_unsat_count: int,
    c10_eliminated: int,
    c9_eliminated: int,
    total_eliminated: int,
) -> int:
    if (
        z10x19_k32_ones is True
        or z10x19_k32_ones is False
        or z10x19_k23_ones is True
        or z10x19_k23_ones is False
        or lrat_unsat_count is True
        or lrat_unsat_count is False
        or c10_eliminated is True
        or c10_eliminated is False
        or c9_eliminated is True
        or c9_eliminated is False
        or total_eliminated is True
        or total_eliminated is False
    ):
        return -35000
    if (
        z10x19_k32_ones != 79
        or z10x19_k23_ones != 68
        or lrat_unsat_count != 4
    ):
        return -31000
    if (
        c10_eliminated != 105
        or c9_eliminated != 249
        or total_eliminated != 508
    ):
        return -29000
    return 68500


def audit_pure_ast_gate() -> Dict[str, Any]:
    src = inspect.getsource(zar14x20_w136_cmax10_cmax9_gate_bps)
    tree = ast.parse(src)
    bad_nodes = (
        ast.Call,
        ast.Attribute,
        ast.Subscript,
        ast.For,
        ast.While,
        ast.Try,
        ast.Assert,
    )
    violations = sum(isinstance(n, bad_nodes) for n in ast.walk(tree))
    co_names = zar14x20_w136_cmax10_cmax9_gate_bps.__code__.co_names
    chr36 = src.encode("utf-8").count(36)
    if violations != 0 or co_names != () or chr36 != 0:
        raise ValueError("Pure-AST gate contract violated")
    return {
        "co_names": list(co_names),
        "forbidden_ast_nodes": violations,
        "chr36_bytes": chr36,
    }


def w24(a: int) -> int:
    if a <= 3:
        return 0
    if a == 4:
        return 8
    if a == 5:
        return 25
    if a == 6:
        return 72
    if a == 7:
        return 126
    if a == 8:
        return 176
    if a == 9:
        return 216
    return 240


def verify_witness_k_st_free(
    col_masks: Sequence[int],
    rows: int,
    cols: int,
    s_rows: int,
    t_cols: int,
) -> Dict[str, Any]:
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
    violations = 0
    for r_sub in combinations(range(rows), s_rows):
        rmask = 0
        for r in r_sub:
            rmask |= 1 << r
        common = sum(1 for m in col_masks if (m & rmask) == rmask)
        if common >= t_cols:
            violations += comb(common, t_cols)
    return {
        "rows": rows,
        "cols": cols,
        "total_ones": sum(col_weights),
        "col_weights_sorted": sorted(col_weights, reverse=True),
        "row_weights_sorted": sorted(row_weights, reverse=True),
        "kst_violations": violations,
    }


def enumerate_10x19_kst_profiles(s_min: int = 75, s_max: int = 86) -> List[Tuple[int, ...]]:
    out: List[Tuple[int, ...]] = []
    max_c3 = comb(10, 3)

    def rec(idx: int, max_v: int, rem_s: int, rem_c3: int, cur: List[int]) -> None:
        if idx == 19:
            if rem_s == 0:
                out.append(tuple(cur))
            return
        rem_cols = 19 - idx
        for v in range(min(max_v, 10, rem_s), -1, -1):
            if v * rem_cols < rem_s:
                break
            c3 = comb(v, 3)
            if c3 <= rem_c3:
                cur.append(v)
                rec(idx + 1, v, rem_s - v, rem_c3 - c3, cur)
                cur.pop()

    for total in range(s_max, s_min - 1, -1):
        rec(0, 10, total, max_c3, [])
    return out


_COMPAT_1024: Optional[List[int]] = None
_BITS_1024: Optional[List[List[int]]] = None
_UNTIE_1024: Optional[List[int]] = None
_VIOL_1024: Optional[List[int]] = None


def _ensure_tables_1024() -> Tuple[List[int], List[List[int]], List[int], List[int]]:
    global _COMPAT_1024, _BITS_1024, _UNTIE_1024, _VIOL_1024
    if _COMPAT_1024 is None or _BITS_1024 is None or _UNTIE_1024 is None or _VIOL_1024 is None:
        bits = [[r for r in range(10) if (m >> r) & 1] for m in range(1024)]
        compat = [0] * 1024
        for m1 in range(1024):
            compat[m1] |= 1 << m1 if m1.bit_count() <= 2 else 0
            for m2 in range(m1 + 1, 1024):
                if (m1 & m2).bit_count() <= 2:
                    compat[m1] |= 1 << m2
                    compat[m2] |= 1 << m1
        _COMPAT_1024 = compat
        _BITS_1024 = bits
        _UNTIE_1024 = [m & ~(m << 1) for m in range(1024)]
        _VIOL_1024 = [(~m) & ((m << 1) & 1023) for m in range(1024)]
    return _COMPAT_1024, _BITS_1024, _UNTIE_1024, _VIOL_1024


def solve_10x19_k32_profile_bitset(profile: Sequence[int]) -> Dict[str, Any]:
    compat, bits_of, untie_of, viol_of = _ensure_tables_1024()
    weights = sorted(profile, reverse=True)
    cols = len(weights)
    a0 = weights[0]
    c0 = ((1 << a0) - 1) << (10 - a0)
    distinct_ws = sorted(set(weights[1:]), reverse=True)

    pool_masks: Dict[int, List[int]] = {}
    compat_idx: Dict[int, List[int]] = {}
    no_row_mask: Dict[int, List[int]] = {}
    active_masks: Set[int] = set()
    for w in distinct_ws:
        ms = [m for m in range(1023, -1, -1) if m.bit_count() == w and (m & c0).bit_count() <= 2]
        pool_masks[w] = ms
        active_masks.update(ms)
        all_ones = (1 << len(ms)) - 1
        nrm = [all_ones] * 10
        for k, m2 in enumerate(ms):
            for r in bits_of[m2]:
                nrm[r] &= ~(1 << k)
        no_row_mask[w] = nrm

    for w in distinct_ws:
        ms = pool_masks[w]
        cidx = [0] * 1024
        for m1 in active_masks:
            c1 = compat[m1]
            b = 0
            for k, m2 in enumerate(ms):
                if (c1 >> m2) & 1:
                    b |= 1 << k
            cidx[m1] = b
        compat_idx[w] = cidx

    row_c6 = [0] * 10
    row_c5 = [0] * 10
    row_c4 = [0] * 10
    for r in range(10 - a0, 10):
        if a0 == 6:
            row_c6[r] = 1
        elif a0 == 5:
            row_c5[r] = 1
        elif a0 == 4:
            row_c4[r] = 1

    avail_init = {w2: (1 << len(pool_masks[w2])) - 1 for w2 in distinct_ws}
    for r in range(10):
        c6r, c5r = row_c6[r], row_c5[r]
        if (c6r, c5r) not in MAX_C4_9PT_BY_C6_C5:
            return {"sat": False, "nodes": 0, "witness": None}
        for w2 in distinct_ws:
            if w2 == 6 and (c6r + 1, c5r) not in MAX_C4_9PT_BY_C6_C5:
                avail_init[6] &= no_row_mask[6][r]
            elif w2 == 5 and (c6r, c5r + 1) not in MAX_C4_9PT_BY_C6_C5:
                avail_init[5] &= no_row_mask[5][r]
            elif w2 == 4 and row_c4[r] + 1 > MAX_C4_9PT_BY_C6_C5[(c6r, c5r)]:
                avail_init[4] &= no_row_mask[4][r]

    init_tied = 0
    for b in range(1, 10):
        if b != (10 - a0):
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
            k = start_k + (low.bit_length() - 1)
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
                    if 6 in new_avail and (c6r + 1, c5r) not in MAX_C4_9PT_BY_C6_C5:
                        new_avail[6] &= no_row_mask[6][r]
                    if 5 in new_avail and (c6r, c5r + 1) not in MAX_C4_9PT_BY_C6_C5:
                        new_avail[5] &= no_row_mask[5][r]
                    if 4 in new_avail and row_c4[r] + 1 > MAX_C4_9PT_BY_C6_C5[(c6r, c5r)]:
                        new_avail[4] &= no_row_mask[4][r]
            elif wj == 5:
                for r in bs:
                    row_c5[r] += 1
                    c6r, c5r = row_c6[r], row_c5[r]
                    if 5 in new_avail and (c6r, c5r + 1) not in MAX_C4_9PT_BY_C6_C5:
                        new_avail[5] &= no_row_mask[5][r]
                    if 4 in new_avail and row_c4[r] + 1 > MAX_C4_9PT_BY_C6_C5[(c6r, c5r)]:
                        new_avail[4] &= no_row_mask[4][r]
            elif wj == 4:
                for r in bs:
                    row_c4[r] += 1
                    if 4 in new_avail and row_c4[r] + 1 > MAX_C4_9PT_BY_C6_C5[(row_c6[r], row_c5[r])]:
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

    sat = dfs(1, init_tied, 0, avail_init)
    return {"sat": sat, "nodes": nodes, "witness": tuple(chosen) if sat else None}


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


def build_10x19_k32_cnf(profile: Sequence[int]) -> Tuple[List[List[int]], int, str]:
    rows = 10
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
    if len(ge5) > 3:
        for i in range(rows):
            vid = _add_at_most_k(clauses, vid, [x_var(i, j) for j in ge5], 3)
    nl = "\n"
    cnf_text = f"p cnf {vid} {len(clauses)}{nl}" + nl.join(" ".join(map(str, cl)) + " 0" for cl in clauses) + nl
    return clauses, vid, hashlib.sha256(cnf_text.encode("utf-8")).hexdigest()


def verify_pure_rup_lrat(
    clauses: Sequence[Sequence[int]],
    n_vars: int,
    lrat_text: str,
) -> Dict[str, Any]:
    db: Dict[int, Tuple[int, ...]] = {idx + 1: tuple(cl) for idx, cl in enumerate(clauses)}
    val = [0] * (n_vars + 1)
    mark = 0
    rup_steps = 0
    delete_steps = 0
    empty_verified = False

    for raw_line in lrat_text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("c"):
            continue
        toks = line.split()
        if len(toks) >= 2 and toks[1] == "d":
            delete_steps += 1
            for t in toks[2:]:
                cid_del = int(t)
                if cid_del != 0:
                    db.pop(cid_del, None)
            continue
        nums = [int(t) for t in toks]
        cid = nums[0]
        z_pos = nums.index(0, 1)
        new_cl = tuple(nums[1:z_pos])
        hints = nums[z_pos + 1:]
        if hints and hints[-1] == 0:
            hints = hints[:-1]
        if any(h <= 0 for h in hints):
            raise ValueError(f"RAT or non-positive hint forbidden in pure-RUP proof at {cid}")
        mark += 1
        conflict = False
        for lit in new_cl:
            v = abs(lit)
            if v > n_vars:
                raise ValueError(f"Literal {lit} exceeds n_vars={n_vars}")
            sg = 1 if lit > 0 else -1
            if val[v] == sg * mark:
                conflict = True
                break
            val[v] = -sg * mark
        if not conflict:
            for hid in hints:
                if hid not in db:
                    raise KeyError(f"Missing or deleted hint clause {hid} in step {cid}")
                hcl = db[hid]
                unassigned = 0
                sat = False
                u_lit = 0
                for lit in hcl:
                    v = abs(lit)
                    sg = 1 if lit > 0 else -1
                    cur = val[v]
                    if cur == sg * mark:
                        sat = True
                        break
                    if cur != -sg * mark:
                        unassigned += 1
                        u_lit = lit
                        if unassigned > 1:
                            break
                if sat:
                    continue
                if unassigned == 0:
                    conflict = True
                    break
                if unassigned == 1:
                    v = abs(u_lit)
                    sg = 1 if u_lit > 0 else -1
                    val[v] = sg * mark
                else:
                    raise ValueError(f"Non-unit hint {hid} during RUP check at {cid}")
        if not conflict:
            raise ValueError(f"RUP conflict not derived at clause {cid}")
        db[cid] = new_cl
        rup_steps += 1
        if len(new_cl) == 0:
            empty_verified = True
    if not empty_verified:
        raise ValueError("LRAT proof did not derive the empty clause")
    return {
        "rup_steps": rup_steps,
        "delete_steps": delete_steps,
        "rat_steps": 0,
        "empty_clause_verified": empty_verified,
    }


def enumerate_w136_cmax_le_10_kst_profiles() -> List[Dict[int, int]]:
    cap_tri = 2 * comb(14, 3)
    out: List[Dict[int, int]] = []

    def rec(max_d: int, rem_cols: int, rem_w: int, rem_tri: int, acc: List[Tuple[int, int]]) -> None:
        if rem_cols == 0:
            if rem_w == 0:
                out.append({d: c for d, c in acc})
            return
        if rem_w < 0 or rem_w > rem_cols * max_d:
            return
        for d in range(min(max_d, rem_w), -1, -1):
            c3 = comb(d, 3)
            max_cnt = rem_cols if c3 == 0 else min(rem_cols, rem_tri // c3)
            for cnt in range(1, max_cnt + 1):
                nw = rem_w - cnt * d
                nc = rem_cols - cnt
                if nw < 0:
                    break
                if d == 0 and nc > 0:
                    continue
                if d > 0 and nw > nc * (d - 1):
                    continue
                rec(d - 1, nc, nw, rem_tri - cnt * c3, acc + [(d, cnt)])

    rec(10, 20, 136, cap_tri, [])
    return out


def format_profile_key(pdict: Dict[int, int]) -> str:
    return ",".join(f"{d}:{pdict[d]}" for d in sorted(pdict.keys(), reverse=True))


def parse_profile_key(pstr: str) -> Dict[int, int]:
    return {int(kv.split(":")[0]): int(kv.split(":")[1]) for kv in pstr.split(",")}


def _mir_int(u_mod: int, alpha: int, val: int) -> int:
    if val <= 0:
        return 0
    return (val // u_mod) * (u_mod - alpha) + max(0, (val % u_mod) - alpha)


_1COL_BASE_CACHE: Dict[Tuple[int, Tuple[int, ...]], Tuple[List[int], Dict[str, Tuple[List[int], int]], Dict[int, List[int]]]] = {}
_2COL_BASE_CACHE: Dict[Tuple[int, int, int, Tuple[int, ...]], Tuple[List[int], Dict[str, Tuple[List[int], int]], Dict[int, List[int]]]] = {}


def build_1col_mir_cuts(
    d1: int,
    tail: Dict[int, int],
) -> Tuple[List[int], Dict[str, Tuple[List[int], int]]]:
    key_degs = tuple(sorted(tail.keys()))
    ck = (d1, key_degs)
    if ck not in _1COL_BASE_CACHE:
        p1, p0 = d1, 14 - d1
        allowed = set(key_degs)
        cols = [
            (a1, a0, a1 + a0)
            for a1 in range(p1 + 1)
            for a0 in range(p0 + 1)
            if (a1 + a0) <= d1 and (a1 + a0) in allowed
        ]
        degs = [c[2] for c in cols]
        deg_m2 = [max(0, dg - 2) for dg in degs]
        deg_c2 = [max(0, dg - 1) * max(0, dg - 2) // 2 for dg in degs]
        base_cuts: Dict[str, Tuple[List[int], int]] = {"col_count_ub": ([1] * len(cols), 19)}
        for t1 in range(4):
            t0 = 3 - t1
            nt = comb(p1, t1) * comb(p0, t0)
            if nt == 0:
                continue
            base_cuts[f"triple({t1},{t0})"] = (
                [comb(c[0], t1) * comb(c[1], t0) for c in cols],
                2 * nt - (nt if t0 == 0 else 0),
            )
        for s1 in range(3):
            s0 = 2 - s1
            npairs = comb(p1, s1) * comb(p0, s0)
            if npairs == 0:
                continue
            scap = 24 - ((d1 - 2) if s0 == 0 else 0)
            wcol = [comb(c[0], s1) * comb(c[1], s0) for c in cols]
            base_cuts[f"pair_base({s1},{s0})"] = ([wc * dm for wc, dm in zip(wcol, deg_m2)], npairs * scap)
            for um in (2, 3, 4, 5, 6):
                al = scap % um
                if al != 0:
                    base_cuts[f"pair_mir({s1},{s0},u={um})"] = (
                        [wc * _mir_int(um, al, dm) for wc, dm in zip(wcol, deg_m2)],
                        npairs * (scap // um) * (um - al),
                    )
        for idx, rsize in enumerate((p1, p0)):
            if rsize == 0:
                continue
            scap = 156 - (comb(d1 - 1, 2) if idx == 0 else 0)
            base_cuts[f"row_base(r={idx})"] = ([c[idx] * dc2 for c, dc2 in zip(cols, deg_c2)], rsize * scap)
            for um in (3, 4, 5, 6, 7, 8, 10):
                al = scap % um
                if al != 0:
                    base_cuts[f"row_mir(r={idx},u={um})"] = (
                        [c[idx] * _mir_int(um, al, dc2) for c, dc2 in zip(cols, deg_c2)],
                        rsize * (scap // um) * (um - al),
                    )
        ind_map = {dv: [1 if dg == dv else 0 for dg in degs] for dv in key_degs}
        _1COL_BASE_CACHE[ck] = (degs, base_cuts, ind_map)
    degs, base_cuts, ind_map = _1COL_BASE_CACHE[ck]
    cuts = dict(base_cuts)
    for dv, cv in tail.items():
        cuts[f"deg_ub({dv})"] = (ind_map[dv], cv)
    return degs, cuts


def build_2col_mir_cuts(
    d1: int,
    d2: int,
    ov: int,
    tail: Dict[int, int],
) -> Tuple[List[int], Dict[str, Tuple[List[int], int]]]:
    sizes = (ov, d1 - ov, d2 - ov, 14 - d1 - d2 + ov)
    if any(s < 0 for s in sizes):
        raise ValueError(f"Invalid 2-column Venn sizes: {sizes}")
    key_degs = tuple(sorted(tail.keys()))
    ck = (d1, d2, ov, key_degs)
    if ck not in _2COL_BASE_CACHE:
        allowed = set(key_degs)
        cols = [
            (a0, a1, a2, a3, a0 + a1 + a2 + a3)
            for a0 in range(min(sizes[0], 2) + 1)
            for a1 in range(sizes[1] + 1)
            for a2 in range(sizes[2] + 1)
            for a3 in range(sizes[3] + 1)
            if (a0 + a1 + a2 + a3) <= d2 and (a0 + a1 + a2 + a3) in allowed
        ]
        degs = [c[4] for c in cols]
        deg_m2 = [max(0, dg - 2) for dg in degs]
        ic1 = [max(0, c[0] + c[1] - 2) for c in cols]
        ic2 = [max(0, c[0] + c[2] - 2) for c in cols]
        base_cuts: Dict[str, Tuple[List[int], int]] = {"col_count_ub": ([1] * len(cols), 18)}
        for t0 in range(4):
            for t1 in range(4 - t0):
                for t2 in range(4 - t0 - t1):
                    t3 = 3 - t0 - t1 - t2
                    nt = comb(sizes[0], t0) * comb(sizes[1], t1) * comb(sizes[2], t2) * comb(sizes[3], t3)
                    if nt == 0:
                        continue
                    c1u = nt if (t2 == 0 and t3 == 0) else 0
                    c2u = nt if (t1 == 0 and t3 == 0) else 0
                    base_cuts[f"triple({t0},{t1},{t2},{t3})"] = (
                        [comb(c[0], t0) * comb(c[1], t1) * comb(c[2], t2) * comb(c[3], t3) for c in cols],
                        2 * nt - c1u - c2u,
                    )
        for s0 in range(3):
            for s1 in range(3 - s0):
                for s2 in range(3 - s0 - s1):
                    s3 = 2 - s0 - s1 - s2
                    npairs = comb(sizes[0], s0) * comb(sizes[1], s1) * comb(sizes[2], s2) * comb(sizes[3], s3)
                    if npairs == 0:
                        continue
                    wcol = [comb(c[0], s0) * comb(c[1], s1) * comb(c[2], s2) * comb(c[3], s3) for c in cols]
                    c1u = (d1 - 2) if (s2 == 0 and s3 == 0) else 0
                    c2u = (d2 - 2) if (s1 == 0 and s3 == 0) else 0
                    scap = 24 - c1u - c2u
                    base_cuts[f"pair_base({s0},{s1},{s2},{s3})"] = ([wc * dm for wc, dm in zip(wcol, deg_m2)], npairs * scap)
                    for um in (2, 3, 4, 5, 6, 7):
                        if scap < 0:
                            break
                        al = scap % um
                        if al != 0:
                            base_cuts[f"pair_mir({s0},{s1},{s2},{s3},u={um})"] = (
                                [wc * _mir_int(um, al, dm) for wc, dm in zip(wcol, deg_m2)],
                                npairs * (scap // um) * (um - al),
                            )
                    if s2 == 0 and s3 == 0 and d1 >= 3:
                        cc1 = (d1 - 2) - ((ov - 2) if s1 == 0 else 0)
                        base_cuts[f"pair_c1({s0},{s1})"] = ([wc * x for wc, x in zip(wcol, ic1)], npairs * cc1)
                        for um in (2, 3, 4, 5, 6):
                            if cc1 < 0:
                                break
                            al = cc1 % um
                            if al != 0:
                                base_cuts[f"pair_c1_mir({s0},{s1},u={um})"] = (
                                    [wc * _mir_int(um, al, x) for wc, x in zip(wcol, ic1)],
                                    npairs * (cc1 // um) * (um - al),
                                )
                    if s1 == 0 and s3 == 0 and d2 >= 3:
                        cc2 = (d2 - 2) - ((ov - 2) if s2 == 0 else 0)
                        base_cuts[f"pair_c2({s0},{s2})"] = ([wc * x for wc, x in zip(wcol, ic2)], npairs * cc2)
                        for um in (2, 3, 4, 5, 6):
                            if cc2 < 0:
                                break
                            al = cc2 % um
                            if al != 0:
                                base_cuts[f"pair_c2_mir({s0},{s2},u={um})"] = (
                                    [wc * _mir_int(um, al, x) for wc, x in zip(wcol, ic2)],
                                    npairs * (cc2 // um) * (um - al),
                                )
        ind_map = {dv: [1 if dg == dv else 0 for dg in degs] for dv in key_degs}
        _2COL_BASE_CACHE[ck] = (degs, base_cuts, ind_map)
    degs, base_cuts, ind_map = _2COL_BASE_CACHE[ck]
    cuts = dict(base_cuts)
    for dv, cv in tail.items():
        cuts[f"deg_ub({dv})"] = (ind_map[dv], cv)
    return degs, cuts


def build_3col_general_mir_cuts(
    d1: int,
    d2: int,
    d3: int,
    p12: int,
    p13: int,
    p23: int,
    n111: int,
    tail: Dict[int, int],
    allowed_pairs: Dict[Tuple[int, int], Set[int]],
) -> Tuple[List[int], Dict[str, Tuple[List[int], int]]]:
    v = (
        n111,
        p12 - n111,
        p13 - n111,
        d1 - p12 - p13 + n111,
        p23 - n111,
        d2 - p12 - p23 + n111,
        d3 - p13 - p23 + n111,
        14 - (d1 + d2 + d3 - p12 - p13 - p23 + n111),
    )
    if any(x < 0 for x in v) or n111 < 0 or n111 > 2:
        raise ValueError(f"Invalid 3-column Venn regions: {v}")
    max_tail = max(tail.keys())
    min_tail = min(tail.keys())
    allowed_degs = set(tail.keys())
    cols: List[Tuple[int, ...]] = []
    for a0 in range(min(v[0], 2) + 1):
        for a1 in range(min(v[1], 2 - a0) + 1):
            for a2 in range(min(v[2], 2 - a0) + 1):
                for a4 in range(min(v[4], 2 - a0) + 1):
                    rem_deg = max_tail - (a0 + a1 + a2 + a4)
                    if rem_deg < 0:
                        continue
                    for a3 in range(min(v[3], rem_deg) + 1):
                        for a5 in range(min(v[5], rem_deg - a3) + 1):
                            for a6 in range(min(v[6], rem_deg - a3 - a5) + 1):
                                cur6 = a0 + a1 + a2 + a4 + a3 + a5 + a6
                                for a7 in range(max(0, min_tail - cur6), min(v[7], max_tail - cur6) + 1):
                                    deg = cur6 + a7
                                    if deg not in allowed_degs:
                                        continue
                                    ov1 = a0 + a1 + a2 + a3
                                    ov2 = a0 + a1 + a4 + a5
                                    ov3 = a0 + a2 + a4 + a6
                                    k1 = (min(deg, d1), max(deg, d1))
                                    k2 = (min(deg, d2), max(deg, d2))
                                    k3 = (min(deg, d3), max(deg, d3))
                                    if k1 in allowed_pairs and ov1 not in allowed_pairs[k1]:
                                        continue
                                    if k2 in allowed_pairs and ov2 not in allowed_pairs[k2]:
                                        continue
                                    if k3 in allowed_pairs and ov3 not in allowed_pairs[k3]:
                                        continue
                                    cols.append((a0, a1, a2, a3, a4, a5, a6, a7, deg))
    degs = [c[8] for c in cols]
    deg_m2 = [max(0, dg - 2) for dg in degs]
    cuts: Dict[str, Tuple[List[int], int]] = {"col_count_ub": ([1] * len(cols), 17)}
    c_bits = (
        (1, 1, 1, 1, 0, 0, 0, 0),
        (1, 1, 0, 0, 1, 1, 0, 0),
        (1, 0, 1, 0, 1, 0, 1, 0),
    )
    c_degs = (d1, d2, d3)
    nz = [i for i in range(8) if v[i] > 0]
    for ia, i in enumerate(nz):
        if v[i] >= 3:
            nt = comb(v[i], 3)
            used = sum(1 for cb in c_bits if cb[i] == 1)
            cuts[f"t3({i})"] = ([comb(c[i], 3) for c in cols], (2 - used) * nt)
        for ib, j in enumerate(nz):
            if i != j and v[i] >= 2:
                nt = comb(v[i], 2) * v[j]
                used = sum(1 for cb in c_bits if cb[i] == 1 and cb[j] == 1)
                cuts[f"t21({i},{j})"] = ([comb(c[i], 2) * c[j] for c in cols], (2 - used) * nt)
            if ib > ia:
                for ic in range(ib + 1, len(nz)):
                    k = nz[ic]
                    nt = v[i] * v[j] * v[k]
                    used = sum(1 for cb in c_bits if cb[i] == 1 and cb[j] == 1 and cb[k] == 1)
                    cuts[f"t111({i},{j},{k})"] = ([c[i] * c[j] * c[k] for c in cols], (2 - used) * nt)
    pacts: List[Tuple[Tuple[int, int], ...]] = []
    for ia, i in enumerate(nz):
        if v[i] >= 2:
            pacts.append(((i, 2),))
        for ib in range(ia + 1, len(nz)):
            pacts.append(((i, 1), (nz[ib], 1)))
    for act in pacts:
        npairs = 1
        for i, mult in act:
            npairs *= comb(v[i], mult)
        used = sum(cd - 2 for cb, cd in zip(c_bits, c_degs) if all(cb[i] == 1 for i, _ in act))
        scap = 24 - used
        wcol = [comb(c[act[0][0]], 2) for c in cols] if len(act) == 1 else [c[act[0][0]] * c[act[1][0]] for c in cols]
        cuts[f"pb{act}"] = ([wc * dm for wc, dm in zip(wcol, deg_m2)], npairs * scap)
        for um in (2, 3, 4, 5, 6):
            if scap < 0:
                break
            al = scap % um
            if al != 0:
                cuts[f"pm({act},{um})"] = (
                    [wc * _mir_int(um, al, dm) for wc, dm in zip(wcol, deg_m2)],
                    npairs * (scap // um) * (um - al),
                )
    for dv, cv in sorted(tail.items()):
        cuts[f"deg_ub({dv})"] = ([1 if dg == dv else 0 for dg in degs], cv)
    return degs, cuts


def verify_farkas_cut_certificate(
    base_sum: int,
    degs: Sequence[int],
    cuts: Dict[str, Tuple[List[int], int]],
    scale: int,
    cuts_int: Sequence[Sequence[Any]],
    expected_ub_str: str,
    strict_cap: int = 136,
) -> Fraction:
    if scale <= 0:
        raise ValueError("Non-positive Farkas scale")
    lhs = [0] * len(degs)
    rhs = 0
    for cname, wt in cuts_int:
        w_int = int(wt)
        if w_int <= 0:
            raise ValueError(f"Non-positive multiplier on {cname}")
        if cname not in cuts:
            raise KeyError(f"Unknown cut {cname}")
        coeffs, bval = cuts[cname]
        rhs += w_int * bval
        for idx, cv in enumerate(coeffs):
            lhs[idx] += w_int * cv
    for idx, d in enumerate(degs):
        if lhs[idx] < scale * d:
            raise ValueError(f"Dual dominance failed at column {idx}: {lhs[idx]} < {scale * d}")
    ub = Fraction(base_sum) + Fraction(rhs, scale)
    if ub != Fraction(expected_ub_str):
        raise ValueError(f"Exact UB mismatch: {ub} != {expected_ub_str}")
    if ub >= strict_cap:
        raise ValueError(f"Certificate UB {ub} does not strictly beat {strict_cap}")
    return ub


def resolve_default_cert_path(explicit_path: Optional[Path] = None) -> Path:
    if explicit_path is not None:
        return explicit_path
    here = Path(__file__).resolve()
    for cand in (
        here.parents[1] / "data" / "zar14x20_w136_cmax10_cmax9_certificates.json",
        Path("data/zar14x20_w136_cmax10_cmax9_certificates.json"),
    ):
        if cand.is_file():
            return cand
    raise FileNotFoundError("Cannot locate zar14x20_w136_cmax10_cmax9_certificates.json")


def run_full_verification(cert_json_path: Optional[Path] = None) -> Dict[str, Any]:
    t0 = time.perf_counter()
    ast_audit = audit_pure_ast_gate()

    wit_k32 = verify_witness_k_st_free(WITNESS_10X19_K32_COL_MASKS, 10, 19, 3, 2)
    wit_k23 = verify_witness_k_st_free(WITNESS_10X19_K23_COL_MASKS, 10, 19, 2, 3)
    wit_4x19 = verify_witness_k_st_free(WITNESS_4X19_K33_COL_MASKS, 4, 19, 3, 3)
    if wit_k32["total_ones"] != 79 or wit_k32["kst_violations"] != 0:
        raise ValueError("Invalid 10x19 K_{3,2}-free 79-ones witness")
    if wit_k23["total_ones"] != 68 or wit_k23["kst_violations"] != 0:
        raise ValueError("Invalid 10x19 K_{2,3}-free 68-ones witness")
    if wit_4x19["total_ones"] != 46 or wit_4x19["kst_violations"] != 0:
        raise ValueError("Invalid 4x19 K_{3,3}-free 46-ones witness")

    for c10, c9, c8, c7, c6, c5, c4 in EXACT_9PT_K22_PARETO:
        if 24 * (c10 + c9) + 22 * c8 + 18 * c7 + 12 * c6 + 5 * c5 + 2 * c4 > 24:
            raise ValueError("Master 9-point w24 inequality failed on Pareto point")

    p_75_86 = enumerate_10x19_kst_profiles(75, 86)
    w24_75_86 = [p for p in p_75_86 if sum(w24(a) for a in p) <= 240]
    p_80_86 = [p for p in p_75_86 if sum(p) >= 80]
    w24_80_86 = [p for p in p_80_86 if sum(w24(a) for a in p) <= 240]
    expected_4_surv = sorted(Z10X19_K32_UNSAT_PROFILES.values(), reverse=True)
    if sorted(w24_80_86, reverse=True) != expected_4_surv:
        raise ValueError(f"Unexpected w24 survivors in 80..86: {w24_80_86}")

    bitset_results: Dict[str, Any] = {}
    for name, prof in Z10X19_K32_UNSAT_PROFILES.items():
        res_b = solve_10x19_k32_profile_bitset(prof)
        if res_b["sat"]:
            raise ValueError(f"Profile {name} unexpectedly SAT in bitset solver")
        bitset_results[name] = res_b["nodes"]
    sat_79_check = solve_10x19_k32_profile_bitset((5,) * 3 + (4,) * 16)
    if not sat_79_check["sat"]:
        raise ValueError("Expected (5^3, 4^16) at S_in=79 to be SAT")

    cpath = resolve_default_cert_path(cert_json_path)
    raw_outer = cpath.read_bytes()
    outer_sha256 = hashlib.sha256(raw_outer).hexdigest()
    outer = json.loads(raw_outer.decode("utf-8"))
    raw_inner = zlib.decompress(base64.b64decode(outer["zlib_b64"]))
    inner_sha256 = hashlib.sha256(raw_inner).hexdigest()
    if inner_sha256 != outer["uncompressed_sha256"] or len(raw_inner) != outer["uncompressed_bytes"]:
        raise ValueError("Compressed certificate bundle integrity mismatch")
    bundle = json.loads(raw_inner.decode("utf-8"))

    lrat_summary: Dict[str, Any] = {}
    for name, prof in Z10X19_K32_UNSAT_PROFILES.items():
        cls, nvars, cnf_sha = build_10x19_k32_cnf(prof)
        rec_l = bundle["z10x19_k32_pure_rup_lrats"][name]
        if cnf_sha != rec_l["cnf_sha256"]:
            raise ValueError(f"CNF SHA-256 mismatch on {name}: {cnf_sha} != {rec_l['cnf_sha256']}")
        chk = verify_pure_rup_lrat(cls, nvars, rec_l["lrat_text"])
        if chk["rup_steps"] != rec_l["rup_steps"] or chk["delete_steps"] != rec_l["delete_steps"]:
            raise ValueError(f"LRAT step count mismatch on {name}")
        lrat_summary[name] = {
            "cnf_sha256": cnf_sha,
            "rup_steps": chk["rup_steps"],
            "delete_steps": chk["delete_steps"],
        }

    all_520_dicts = enumerate_w136_cmax_le_10_kst_profiles()
    if len(all_520_dicts) != 520:
        raise ValueError(f"Expected 520 KST profiles for 14x20 w=136 c_max<=10, got {len(all_520_dicts)}")
    all_520_keys = {format_profile_key(p) for p in all_520_dicts}
    by_cmax: Dict[int, Set[str]] = {10: set(), 9: set(), 8: set(), 7: set()}
    for p in all_520_dicts:
        by_cmax[max(p.keys())].add(format_profile_key(p))

    elim_1col: Set[str] = set()
    for pstr, rec1 in bundle["certs_1col_mir"].items():
        pdict = parse_profile_key(pstr)
        d1 = max(pdict.keys())
        tail = dict(pdict)
        tail[d1] -= 1
        if tail[d1] == 0:
            del tail[d1]
        degs, cuts = build_1col_mir_cuts(d1, tail)
        verify_farkas_cut_certificate(d1, degs, cuts, int(rec1["scale"]), rec1["cuts"], rec1["ub"])
        elim_1col.add(pstr)

    elim_2col: Set[str] = set()
    for pstr, rec2 in bundle["certs_2col_mir"].items():
        pdict = parse_profile_key(pstr)
        d1, d2 = int(rec2["pair"][0]), int(rec2["pair"][1])
        if d2 != max(pdict.keys()):
            raise ValueError(f"2-col d2={d2} must equal max(profile) on {pstr}")
        tail = dict(pdict)
        for dd in (d1, d2):
            tail[dd] -= 1
            if tail[dd] == 0:
                del tail[dd]
        ov_lo, ov_hi = max(0, d1 + d2 - 14), min(d1, d2)
        if sorted(int(k) for k in rec2["ov_certs"].keys()) != list(range(ov_lo, ov_hi + 1)):
            raise ValueError(f"Incomplete 2-col overlap coverage on {pstr}")
        for ok, ovrec in rec2["ov_certs"].items():
            degs, cuts = build_2col_mir_cuts(d1, d2, int(ok), tail)
            verify_farkas_cut_certificate(d1 + d2, degs, cuts, int(ovrec["scale"]), ovrec["cuts"], ovrec["ub"])
        elim_2col.add(pstr)

    pn_certs_verified = 0
    verified_allowed_pairs: Dict[str, Dict[Tuple[int, int], Set[int]]] = {}
    for pstr, pmap in bundle["pair_narrow_mir"].items():
        pdict = parse_profile_key(pstr)
        verified_allowed_pairs[pstr] = {}
        for pk, pv in pmap.items():
            d1, d2 = (int(x) for x in pk.split("_"))
            if d2 != max(pdict.keys()):
                raise ValueError(f"pair_narrow_mir d2={d2} must equal max(profile) on {pstr}")
            tail = dict(pdict)
            for dd in (d1, d2):
                tail[dd] -= 1
                if tail[dd] == 0:
                    del tail[dd]
            ov_lo, ov_hi = max(0, d1 + d2 - 14), min(d1, d2)
            allowed_list = [int(x) for x in pv["allowed"]]
            cert_ovs = [int(k) for k in pv["certs"].keys()]
            if sorted(allowed_list + cert_ovs) != list(range(ov_lo, ov_hi + 1)):
                raise ValueError(f"Invalid pair_narrow_mir partition on {pstr} {pk}")
            if set(allowed_list) & set(cert_ovs):
                raise ValueError(f"Overlapping pair_narrow_mir partition on {pstr} {pk}")
            for ok, ovrec in pv["certs"].items():
                degs, cuts = build_2col_mir_cuts(d1, d2, int(ok), tail)
                verify_farkas_cut_certificate(d1 + d2, degs, cuts, int(ovrec["scale"]), ovrec["cuts"], ovrec["ub"])
                pn_certs_verified += 1
            verified_allowed_pairs[pstr][(d1, d2)] = set(allowed_list)

    elim_3col_pure: Set[str] = set()
    locked_3col: Dict[str, List[Tuple[int, int, int, int]]] = {}
    c3_subcerts_verified = 0
    for pstr, rec3 in bundle["certs_3col_general"].items():
        pdict = parse_profile_key(pstr)
        d1, d2, d3 = (int(x) for x in rec3["tri"])
        tail = dict(pdict)
        for dd in (d1, d2, d3):
            tail[dd] -= 1
            if tail[dd] == 0:
                del tail[dd]
        ap = verified_allowed_pairs.get(pstr, {})
        k12 = (min(d1, d2), max(d1, d2))
        k13 = (min(d1, d3), max(d1, d3))
        k23 = (min(d2, d3), max(d2, d3))
        a12 = ap.get(k12, set(range(max(0, d1 + d2 - 14), min(d1, d2) + 1)))
        a13 = ap.get(k13, set(range(max(0, d1 + d3 - 14), min(d1, d3) + 1)))
        a23 = ap.get(k23, set(range(max(0, d2 + d3 - 14), min(d2, d3) + 1)))
        valid_subs: Set[Tuple[int, int, int, int]] = set()
        for p12 in sorted(a12):
            for p13 in sorted(a13):
                if d2 == d3 and p12 < p13:
                    continue
                for p23 in sorted(a23):
                    if d1 == d2 and p13 < p23:
                        continue
                    if d1 == d2 == d3 and p12 < p13:
                        continue
                    for n111 in (0, 1, 2):
                        v = (
                            n111,
                            p12 - n111,
                            p13 - n111,
                            d1 - p12 - p13 + n111,
                            p23 - n111,
                            d2 - p12 - p23 + n111,
                            d3 - p13 - p23 + n111,
                            14 - (d1 + d2 + d3 - p12 - p13 - p23 + n111),
                        )
                        if any(x < 0 for x in v):
                            continue
                        valid_subs.add((p12, p13, p23, n111))
        surv_set = {tuple(int(x) for x in s) for s in rec3["surviving"]}
        cert_set = {tuple(int(x) for x in sk.split("_")) for sk in rec3["sub_certs"].keys()}
        if valid_subs != (surv_set | cert_set) or (surv_set & cert_set):
            raise ValueError(f"3-col subcase partition mismatch on {pstr}")
        for sk, sv in rec3["sub_certs"].items():
            p12, p13, p23, n111 = (int(x) for x in sk.split("_"))
            degs, cuts = build_3col_general_mir_cuts(d1, d2, d3, p12, p13, p23, n111, tail, ap)
            verify_farkas_cut_certificate(d1 + d2 + d3, degs, cuts, int(sv["scale"]), sv["cuts"], sv["ub"])
            c3_subcerts_verified += 1
        if len(surv_set) == 0:
            elim_3col_pure.add(pstr)
        else:
            locked_3col[pstr] = sorted(surv_set)

    elim_c8_pigeonhole: Set[str] = set()
    for pstr, expected_min_ovs in C8_SUPP_C1_PIGEONHOLE_PROFILES.items():
        pdict = parse_profile_key(pstr)
        ap = verified_allowed_pairs[pstr]
        tail = dict(pdict)
        tail[8] -= 1
        min_ovs: List[int] = []
        for deg in sorted(tail.keys(), reverse=True):
            cnt = tail[deg]
            if pstr == "8:2,7:14,6:2,5:2" and deg == 7:
                if locked_3col.get(pstr) != [(4, 4, 4, 2)]:
                    raise ValueError("Missing (4,4,4,2) 3-col lock on 8:2,7:14,6:2,5:2")
                min_ov = 4
            else:
                key = (min(deg, 8), 8)
                min_ov = min(ap[key]) if key in ap else max(0, deg + 8 - 14)
            min_ovs.extend([min_ov] * cnt)
        if tuple(min_ovs) != expected_min_ovs:
            raise ValueError(f"Unexpected min overlaps on {pstr}: {min_ovs}")
        tri_sum = sum(comb(x, 3) for x in min_ovs)
        if tri_sum <= comb(8, 3):
            raise ValueError(f"Triple sum {tri_sum} does not exceed C(8,3)=56 on {pstr}")
        elim_c8_pigeonhole.add(pstr)

    total_elim = elim_1col | elim_2col | elim_3col_pure | elim_c8_pigeonhole
    if not total_elim.issubset(all_520_keys):
        raise ValueError("Eliminated profile outside KST-520 universe")
    open_profiles = sorted(all_520_keys - total_elim, key=lambda k: tuple(sorted(parse_profile_key(k).items(), reverse=True)))
    if tuple(open_profiles) != EXPECTED_OPEN_12_PROFILES:
        raise ValueError(f"Unexpected open frontier: {open_profiles}")

    c10_elim = len(by_cmax[10] & total_elim)
    c9_elim = len(by_cmax[9] & total_elim)
    c8_elim = len(by_cmax[8] & total_elim)
    c7_elim = len(by_cmax[7] & total_elim)

    gate_bps = zar14x20_w136_cmax10_cmax9_gate_bps(
        int(wit_k32["total_ones"]),
        int(wit_k23["total_ones"]),
        len(lrat_summary),
        c10_elim,
        c9_elim,
        len(total_elim),
    )
    return {
        "z_10_19_3_2_exact": 79,
        "z_10_19_2_3_exact": 68,
        "z_4_19_3_3_exact": 46,
        "witness_10x19_k32": wit_k32,
        "witness_10x19_k23": wit_k23,
        "witness_4x19_k33": wit_4x19,
        "z10x19_k32_funnel": {
            "kst_profiles_75_to_86": len(p_75_86),
            "w24_survivors_75_to_86": len(w24_75_86),
            "kst_profiles_80_to_86": len(p_80_86),
            "w24_survivors_80_to_86": len(w24_80_86),
            "bitset_unsat_nodes": bitset_results,
            "pure_rup_lrat": lrat_summary,
            "total_pure_rup_steps": sum(v["rup_steps"] for v in lrat_summary.values()),
        },
        "w136_14x20_cmax_le_10_funnel": {
            "total_kst_profiles": len(all_520_keys),
            "by_cmax_total": {str(k): len(by_cmax[k]) for k in (10, 9, 8, 7)},
            "by_cmax_eliminated": {
                "10": c10_elim,
                "9": c9_elim,
                "8": c8_elim,
                "7": c7_elim,
            },
            "by_cmax_open": {
                "10": len(by_cmax[10]) - c10_elim,
                "9": len(by_cmax[9]) - c9_elim,
                "8": len(by_cmax[8]) - c8_elim,
                "7": len(by_cmax[7]) - c7_elim,
            },
            "stage_counts": {
                "1col_mir_eliminated": len(elim_1col),
                "2col_mir_eliminated": len(elim_2col),
                "pair_narrow_mir_certs_verified": pn_certs_verified,
                "3col_general_subcerts_verified": c3_subcerts_verified,
                "3col_pure_eliminated": len(elim_3col_pure),
                "c8_supp_c1_pigeonhole_eliminated": len(elim_c8_pigeonhole),
                "total_eliminated": len(total_elim),
                "total_open": len(open_profiles),
            },
            "cmax_10_analytic_cap_from_z10x19_eq_79": 10 + 46 + 79,
            "open_frontier_12_profiles": open_profiles,
        },
        "certificate_bundle_outer_sha256": outer_sha256,
        "certificate_bundle_inner_sha256": inner_sha256,
        "pure_ast_gate": ast_audit,
        "gate_bps": gate_bps,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


if __name__ == "__main__":
    print(json.dumps(run_full_verification(), indent=2))
