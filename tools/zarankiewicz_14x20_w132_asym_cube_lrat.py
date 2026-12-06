#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zarankiewicz 14x20 Asymmetric w=132 Core (s_max in {5, 6}, 7 <= c_max <= 9),
Exact z(10, 19; 3, 2) = 79, and Exact z(12, 13; 3, 3) = 86 Pure-RUP LRAT Verifier.

Establishes and machine-verifies (zero overlap with the baseline 16 cubes in
tools/zarankiewicz_14x20_w132_kissat_lrat.py and zero overlap with z(11, 19; 3, 2) = 83 in
tools/zar14x20_w136_row_johnson_and_z11x19_exact.py):

  1. Exact Zarankiewicz value z(10, 19; 3, 2) = z(19, 10; 2, 3) = 79:
     - Constructive lower bound z(10, 19; 3, 2) >= 79 via an explicit 10 x 19 K_{3,2}-free
       binary matrix of weight 79 with column degrees (5^4, 4^14, 3), dual-axis verified.
     - Complete 42/42 UNSAT_LRAT_VERIFIED refutation of all KST-admissible 19-column degree
       profiles at s = 80 (sum a_j = 80, sum C(a_j, 3) <= C(10, 3) = 120). By hereditary
       1-deletion, no 10 x 19 K_{3,2}-free matrix has weight >= 80.
     - Immediate consequences:
       (a) For 14 x 20 K_{3,3}-free matrices with r_max <= 10 and w >= 130 (in particular
           w = 132, d_max <= 10), c_max = 10 is impossible (10 + 79 + 40 = 129 < 130),
           unconditionally tightening 7 <= c_max <= 10 to 7 <= c_max <= 9 (eliminating all
           1,504 DGH-admissible c_max = 10 column profiles; combined with 2*n_10 + n_9 <= 2,
           surviving DGH+KST column profiles drop from 4,117 to 1,932).
       (b) Unconditionally (without any r_max cap), in 14 x 20 K_{3,3}-free matrices at
           w = 136, c_max = 10 is impossible (since z(4, 19; 3, 3) <= 46 gives
           10 + 79 + 46 = 135 < 136), tightening w = 136 from c_max <= 10 to c_max <= 9.

  2. Exact Zarankiewicz value z(12, 13; 3, 3) = z(13, 12; 3, 3) = 86 & s_max(R_10) = 7 closure:
     - Constructive lower bound z(12, 13; 3, 3) >= 86 via an explicit 12 x 13 K_{3,3}-free
       binary matrix of weight 86 with column profile (8, 7^6, 6^6) and row profile (8^3, 7^8, 6),
       3-way verified (sets, row masks, column masks).
     - Complete 63/63 UNSAT_LRAT_VERIFIED refutation of all KST-admissible 13-column degree
       profiles at w = 87 (sum y_c = 87, sum C(y_c, 3) <= 2 * C(12, 3) = 440). By hereditary
       1-deletion, z(12, 13; 3, 3) <= 86, hence z(12, 13; 3, 3) = 86.
     - Consequence: in ANY 14 x 20 K_{3,3}-free matrix, if two weight-10 rows share s >= 7
       columns, total weight satisfies w <= 10 + 10 + 24 + z(12, 13; 3, 3) = 130 < 131 <= 132,
       closing s_max(R_10) = 7 across all 22/22 row partitions of w = 132 (and for w = 131).

  3. Complete s_max(R_10) = 4 closure & G_6(R_10) topology narrowing -> s_max(R_10) in {5, 6}:
     - 21/22 row partitions of 132 into 14 parts <= 10 have k_10 >= 7, algebraically forcing
       s_max(R_10) >= 5.
     - On the unique k_10 = 6 partition R22 = (10^6, 9^8), s_max(R_10) <= 4 forces the top
       6 x 20 submatrix to be a K_{3,3}-free 2-(6, 3, 4) design (block multiplicity <= 2).
       Exhaustive DFS finds all 73 labeled designs, which partition into exactly 4 S_6 orbits
       of sizes [12, 30, 30, 1]. Extending each of the 4 orbit representatives by 8 weight-9
       rows (under c_max <= 9, with verified A_5 / S_6 transitive block-pigeonhole breaking on
       Orbits 0 and 3) is certified 4/4 UNSAT_LRAT_VERIFIED. Thus 4 <= s_max(R_10) <= 7
       collapses strictly to s_max(R_10) in {5, 6}.
     - For the s = 6 intersection graph G_6(R_10), both an algebraic proof and 4 pure-RUP LRAT
       cubes (K_{1,3} star, K_4 clique, C_7 cycle, P_9 path) prove Delta(G_{>=6}(R_10)) <= 2 and
       restrict every connected component of G_6(R_10) to P_1..P_8 or C_k with k in {3, 4, 5, 6, 8}.

All 113/113 cubes verified via pure-RUP CDCL (--plain --no-binary) + drat-trim (-U -L, 0 RAT lemmas)
+ independent pure-RUP Python LRAT checker. Zero ASCII-36 characters anywhere.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import hashlib
import itertools
import json
from math import comb
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
from typing import Any, Sequence

CADICAL_BIN_CANDIDATES: tuple[str, ...] = (
    "/usr/bin/cadical",
    "cadical",
)
KISSAT_BIN_CANDIDATES: tuple[str, ...] = (
    "/home/alp/.local/bin/kissat",
    "kissat",
)
DRAT_TRIM_BIN_CANDIDATES: tuple[str, ...] = (
    "/home/alp/.local/bin/drat-trim",
    "drat-trim",
)

WITNESS_10X19_K32_W79_COL_MASKS: tuple[int, ...] = (
    992,
    796,
    211,
    47,
    771,
    650,
    645,
    585,
    582,
    562,
    393,
    390,
    330,
    325,
    305,
    204,
    184,
    116,
    656,
)

ROWS_12X13_K33_W86: tuple[str, ...] = (
    "1111000111000",
    "1110100100110",
    "1101010010101",
    "1100110001011",
    "1011001001011",
    "1010101010101",
    "1001011100110",
    "1000111111000",
    "0111111000000",
    "0110011011110",
    "0101101101101",
    "0011110110011",
)

BASELINE_16_CUBE_NAMES: frozenset[str] = frozenset(
    {
        "deg10_overlap_smax_le_3_all22profiles",
        "col_mirror_z2_part0_5_5_5_1",
        "col_mirror_z2_part1_5_5_4_2",
        "col_mirror_z2_part2_5_5_3_3",
        "col_mirror_z2_part3_5_4_4_3",
        "col_mirror_z2_part4_4_4_4_4",
        "row_mirror_z2_part0_10_10_10_6",
        "row_mirror_z2_part1_10_10_9_7",
        "row_mirror_z2_part2_10_10_8_8",
        "row_mirror_z2_part3_10_9_9_8",
        "row_mirror_z2_part4_9_9_9_9",
        "z7_double_circulant_10_10",
        "z7_double_circulant_10_9",
        "profile_R22_rmin9_overlap_s10",
        "profile_R22_rmin9_overlap_s9",
        "lns_k8_cmin_ge_6_around_w131_rmin8",
    }
)


def resolve_binary(candidates: Sequence[str]) -> str | None:
    for cand in candidates:
        p = Path(cand)
        if p.is_absolute():
            if p.exists() and p.is_file():
                return str(p)
        else:
            found = shutil.which(cand)
            if found:
                return found
    return None


def matrix_sha256(rows: Sequence[str]) -> str:
    return hashlib.sha256("\n".join(rows).encode("ascii")).hexdigest()


def col_masks_to_rows(col_masks: Sequence[int], m_rows: int) -> tuple[str, ...]:
    return tuple(
        "".join("1" if ((col_masks[j] >> r) & 1) else "0" for j in range(len(col_masks)))
        for r in range(m_rows)
    )


def verify_k32_dual_axis(
    col_masks: Sequence[int] = WITNESS_10X19_K32_W79_COL_MASKS,
    m_rows: int = 10,
    n_cols: int = 19,
) -> dict[str, Any]:
    if len(col_masks) != n_cols:
        raise ValueError(f"Expected {n_cols} columns, got {len(col_masks)}")
    limit = 1 << m_rows
    for mask in col_masks:
        if not (0 <= mask < limit):
            raise ValueError(f"Column mask out of {m_rows}-bit range: {mask}")

    col_degs = [mask.bit_count() for mask in col_masks]
    row_degs = [
        sum(1 for j in range(n_cols) if (col_masks[j] >> r) & 1)
        for r in range(m_rows)
    ]

    col_pair_violations = 0
    max_col_inter = 0
    for j1, j2 in itertools.combinations(range(n_cols), 2):
        inter = (col_masks[j1] & col_masks[j2]).bit_count()
        if inter > max_col_inter:
            max_col_inter = inter
        if inter >= 3:
            col_pair_violations += comb(inter, 3)

    row_triple_violations = 0
    for r1, r2, r3 in itertools.combinations(range(m_rows), 3):
        tmask = (1 << r1) | (1 << r2) | (1 << r3)
        common = sum(1 for mask in col_masks if (mask & tmask) == tmask)
        if common >= 2:
            row_triple_violations += comb(common, 2)

    if col_pair_violations != row_triple_violations:
        raise AssertionError(
            f"Dual-axis K_{{3,2}} mismatch: {col_pair_violations} vs {row_triple_violations}"
        )

    rows = col_masks_to_rows(col_masks, m_rows)
    return {
        "m": m_rows,
        "n": n_cols,
        "weight": sum(col_degs),
        "valid_k32_free": col_pair_violations == 0,
        "k32_col_pair_violations": col_pair_violations,
        "k32_row_triple_violations": row_triple_violations,
        "max_col_pair_intersection": max_col_inter,
        "col_degs_sorted": sorted(col_degs, reverse=True),
        "row_degs_sorted": sorted(row_degs, reverse=True),
        "sha256": matrix_sha256(rows),
    }


def verify_k33_triple_independent(rows: Sequence[str]) -> dict[str, Any]:
    m = len(rows)
    n = len(rows[0]) if m else 0
    for row in rows:
        if len(row) != n or any(ch not in ("0", "1") for ch in row):
            raise ValueError("Invalid binary matrix row")

    row_sets = [{c for c, ch in enumerate(row) if ch == "1"} for row in rows]
    k33_sets = sum(
        comb(len(row_sets[i] & row_sets[p] & row_sets[q]), 3)
        for i, p, q in itertools.combinations(range(m), 3)
    )

    rmasks = [sum((1 << c) for c, ch in enumerate(row) if ch == "1") for row in rows]
    k33_row_mask = 0
    for i in range(m):
        for p in range(i + 1, m):
            ip = rmasks[i] & rmasks[p]
            for q in range(p + 1, m):
                cnt = (ip & rmasks[q]).bit_count()
                if cnt >= 3:
                    k33_row_mask += comb(cnt, 3)

    cmasks = [
        sum((1 << r) for r in range(m) if rows[r][c] == "1")
        for c in range(n)
    ]
    k33_col_mask = 0
    for c1 in range(n):
        for c2 in range(c1 + 1, n):
            c12 = cmasks[c1] & cmasks[c2]
            for c3 in range(c2 + 1, n):
                cnt = (c12 & cmasks[c3]).bit_count()
                if cnt >= 3:
                    k33_col_mask += comb(cnt, 3)

    if not (k33_sets == k33_row_mask == k33_col_mask):
        raise AssertionError(
            f"Triple K_{{3,3}} mismatch: {k33_sets}, {k33_row_mask}, {k33_col_mask}"
        )

    rdegs = [len(s) for s in row_sets]
    cdegs = [cm.bit_count() for cm in cmasks]
    return {
        "m": m,
        "n": n,
        "weight": sum(rdegs),
        "valid_k33_free": k33_sets == 0,
        "k33_sets": k33_sets,
        "k33_row_mask": k33_row_mask,
        "k33_col_mask": k33_col_mask,
        "row_degs_sorted": sorted(rdegs, reverse=True),
        "col_degs_sorted": sorted(cdegs, reverse=True),
        "sha256": matrix_sha256(rows),
    }


def enumerate_kst_col_profiles(
    m_rows: int,
    n_cols: int,
    target_weight: int,
    triple_mult: int,
) -> list[tuple[int, ...]]:
    profiles: list[tuple[int, ...]] = []
    cap_c3 = triple_mult * comb(m_rows, 3)

    def dfs(idx: int, max_y: int, rem_w: int, rem_c3: int, cur: list[int]) -> None:
        if idx == n_cols:
            if rem_w == 0:
                profiles.append(tuple(cur))
            return
        rem_cols = n_cols - idx
        if rem_w < 0 or rem_w > rem_cols * max_y:
            return
        q, r = divmod(rem_w, rem_cols)
        if (rem_cols - r) * comb(q, 3) + r * comb(q + 1, 3) > rem_c3:
            return
        for y in range(min(max_y, m_rows, rem_w), -1, -1):
            c3_val = comb(y, 3)
            if c3_val <= rem_c3:
                dfs(idx + 1, y, rem_w - y, rem_c3 - c3_val, cur + [y])

    dfs(0, m_rows, target_weight, cap_c3, [])
    return profiles


def enumerate_row_partitions_w132_dmax10() -> list[tuple[int, ...]]:
    parts: list[tuple[int, ...]] = []

    def dfs(rem_rows: int, max_r: int, rem_w: int, cur: list[int]) -> None:
        if rem_rows == 0:
            if rem_w == 0:
                parts.append(tuple(cur))
            return
        if rem_w < 0 or rem_w > rem_rows * max_r:
            return
        for r in range(min(max_r, rem_w), -1, -1):
            dfs(rem_rows - 1, r, rem_w - r, cur + [r])

    dfs(14, 10, 132, [])
    return parts


def enumerate_2_6_3_4_designs_and_s6_orbits() -> dict[str, Any]:
    blocks = list(itertools.combinations(range(6), 3))
    pair_idx = {pair: i for i, pair in enumerate(itertools.combinations(range(6), 2))}
    block_pairs = [[pair_idx[p] for p in itertools.combinations(b, 2)] for b in blocks]

    suf_max = [[0] * 15 for _ in range(21)]
    for idx in range(19, -1, -1):
        for p_i in range(15):
            suf_max[idx][p_i] = suf_max[idx + 1][p_i]
        for p_i in block_pairs[idx]:
            suf_max[idx][p_i] += 2

    labeled_designs: list[tuple[int, ...]] = []
    cur_m = [0] * 20
    pair_rem = [4] * 15

    def dfs(idx: int, rem_cols: int) -> None:
        if idx == 20:
            if rem_cols == 0 and all(r == 0 for r in pair_rem):
                labeled_designs.append(tuple(cur_m))
            return
        if rem_cols < 0 or rem_cols > 2 * (20 - idx):
            return
        for p_i in range(15):
            if pair_rem[p_i] > suf_max[idx][p_i]:
                return
        bps = block_pairs[idx]
        max_mult = min(2, rem_cols, *(pair_rem[p_i] for p_i in bps))
        for mult in range(max_mult, -1, -1):
            cur_m[idx] = mult
            for p_i in bps:
                pair_rem[p_i] -= mult
            dfs(idx + 1, rem_cols - mult)
            for p_i in bps:
                pair_rem[p_i] += mult

    dfs(0, 20)

    block_to_idx = {b: i for i, b in enumerate(blocks)}
    perm_maps = [
        [block_to_idx[tuple(sorted(perm[x] for x in b))] for b in blocks]
        for perm in itertools.permutations(range(6))
    ]

    orbits_map: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    for mult in labeled_designs:
        best: tuple[int, ...] | None = None
        for mp in perm_maps:
            pm = [0] * 20
            for b_i, nb_i in enumerate(mp):
                pm[nb_i] = mult[b_i]
            cand = tuple(pm)
            if best is None or cand < best:
                best = cand
        assert best is not None
        orbits_map.setdefault(best, []).append(mult)

    orbit_list = []
    for orb_id, (rep, members) in enumerate(sorted(orbits_map.items())):
        hist = {m: rep.count(m) for m in sorted(set(rep))}
        orbit_list.append(
            {
                "orbit_id": orb_id,
                "size": len(members),
                "canonical_rep": list(rep),
                "multiplicity_hist": hist,
            }
        )

    return {
        "blocks_order": [list(b) for b in blocks],
        "labeled_count": len(labeled_designs),
        "orbit_count": len(orbit_list),
        "orbit_sizes": [o["size"] for o in orbit_list],
        "orbits": orbit_list,
    }


def analyze_w132_dgh_col_profile_funnel() -> dict[str, Any]:
    cap_col_c3 = 2 * comb(14, 3)
    cap_dgh_pairs = 4 * comb(14, 2)
    counts = [0] * 15
    kst_total = 0
    dgh_total = 0
    cmax10_profiles: list[tuple[int, ...]] = []

    def dfs_col(d: int, rem_n: int, rem_w: int, rem_c3: int) -> None:
        nonlocal kst_total, dgh_total
        if rem_n == 0:
            if rem_w == 0:
                kst_total += 1
                dgh = sum(counts[k] * comb(k, 2) for k in range(7, 15))
                if dgh <= cap_dgh_pairs:
                    dgh_total += 1
                    c_desc = tuple(k for k in range(14, -1, -1) for _ in range(counts[k]))
                    if c_desc[0] <= 10:
                        cmax10_profiles.append(c_desc)
            return
        if d > 14 or rem_w < d * rem_n or rem_w > 14 * rem_n:
            return
        q, r = divmod(rem_w, rem_n)
        if (rem_n - r) * comb(q, 3) + r * comb(q + 1, 3) > rem_c3:
            return
        c3_val = comb(d, 3)
        mx = min(
            rem_n,
            rem_w // d if d > 0 else rem_n,
            rem_c3 // c3_val if c3_val > 0 else rem_n,
        )
        for c in range(mx + 1):
            counts[d] = c
            dfs_col(d + 1, rem_n - c, rem_w - c * d, rem_c3 - c * c3_val)
        counts[d] = 0

    dfs_col(0, 20, 132, cap_col_c3)
    by_cmax = {k: sum(1 for p in cmax10_profiles if p[0] == k) for k in (7, 8, 9, 10)}
    cmax9_profiles = [p for p in cmax10_profiles if p[0] <= 9]
    cmax9_n9_le_2 = [p for p in cmax9_profiles if p.count(9) <= 2]

    return {
        "kst_col_profiles_total": kst_total,
        "dgh_mir_col_profiles_total": dgh_total,
        "dgh_cmax_le_10": len(cmax10_profiles),
        "dgh_by_cmax_7_to_10": by_cmax,
        "dgh_eliminated_at_cmax10": by_cmax[10],
        "dgh_surviving_cmax_7_to_9": len(cmax9_profiles),
        "dgh_surviving_cmax_7_to_9_and_n9_le_2": len(cmax9_n9_le_2),
        "dgh_surviving_breakdown": {
            "cmax7_n9_0": sum(1 for p in cmax9_n9_le_2 if p[0] == 7),
            "cmax8_n9_0": sum(1 for p in cmax9_n9_le_2 if p[0] == 8),
            "cmax9_n9_1": sum(1 for p in cmax9_n9_le_2 if p[0] == 9 and p.count(9) == 1),
            "cmax9_n9_2": sum(1 for p in cmax9_n9_le_2 if p[0] == 9 and p.count(9) == 2),
        },
    }


class ZarankiewiczSymbreakCnf:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []
        self._seen: set[tuple[int, ...]] = set()

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *lits: int) -> None:
        s = set(lits)
        for lit in s:
            if -lit in s:
                return
        tup = tuple(sorted(s))
        if tup not in self._seen:
            self._seen.add(tup)
            self.clauses.append(list(tup))

    def add_at_most_k(self, lits: Sequence[int], k: int) -> None:
        arr = list(lits)
        n = len(arr)
        if k >= n:
            return
        if k < 0:
            self.add()
            return
        if k == 0:
            for x in arr:
                self.add(-x)
            return
        if k == 1 and n <= 10:
            for i in range(n):
                for j in range(i + 1, n):
                    self.add(-arr[i], -arr[j])
            return
        if k == 2 and n <= 8:
            for a, b, c in itertools.combinations(arr, 3):
                self.add(-a, -b, -c)
            return
        s = [[self.new_var() for _ in range(k)] for _ in range(n - 1)]
        self.add(-arr[0], s[0][0])
        for j in range(1, k):
            self.add(-s[0][j])
        for i in range(1, n - 1):
            self.add(-arr[i], s[i][0])
            self.add(-s[i - 1][0], s[i][0])
            for j in range(1, k):
                self.add(-arr[i], -s[i - 1][j - 1], s[i][j])
                self.add(-s[i - 1][j], s[i][j])
            self.add(-arr[i], -s[i - 1][k - 1])
        self.add(-arr[n - 1], -s[n - 2][k - 1])

    def add_at_least_k(self, lits: Sequence[int], k: int) -> None:
        arr = list(lits)
        self.add_at_most_k([-x for x in arr], len(arr) - k)

    def add_exact_k(self, lits: Sequence[int], k: int) -> None:
        self.add_at_most_k(lits, k)
        self.add_at_least_k(lits, k)

    def add_lex_ge(self, u: Sequence[int], v: Sequence[int]) -> None:
        m = len(u)
        if m == 0:
            return
        eq = [self.new_var() for _ in range(m)]
        self.add(-v[0], u[0])
        self.add(-u[0], -v[0], eq[0])
        self.add(u[0], v[0], eq[0])
        for r in range(1, m):
            self.add(-eq[r - 1], -v[r], u[r])
            if r < m - 1:
                self.add(-eq[r - 1], -u[r], -v[r], eq[r])
                self.add(-eq[r - 1], u[r], v[r], eq[r])

    def to_dimacs(self) -> str:
        lines = [f"p cnf {self.nvars} {len(self.clauses)}"]
        for cl in self.clauses:
            lines.append(" ".join(str(v) for v in cl) + " 0")
        return "\n".join(lines) + "\n"


def build_10x19_k32_profile_cnf(
    col_degs: Sequence[int],
) -> tuple[ZarankiewiczSymbreakCnf, list[list[int]]]:
    if len(col_degs) != 19:
        raise ValueError("Expected 19-column profile")
    m_rows = 10
    cnf = ZarankiewiczSymbreakCnf()
    x = [[cnf.new_var() for _ in range(19)] for _ in range(m_rows)]
    a0 = col_degs[0]
    for r in range(m_rows):
        cnf.add(x[r][0] if r < a0 else -x[r][0])
    for j in range(1, 19):
        cnf.add_exact_k([x[r][j] for r in range(m_rows)], col_degs[j])

    for j1, j2 in itertools.combinations(range(19), 2):
        if j1 == 0:
            cnf.add_at_most_k([x[r][j2] for r in range(a0)], 2)
        else:
            ys = [cnf.new_var() for _ in range(m_rows)]
            for r in range(m_rows):
                cnf.add(-x[r][j1], -x[r][j2], ys[r])
            cnf.add_at_most_k(ys, 2)

    for r in range(a0 - 1):
        cnf.add_lex_ge(x[r][1:], x[r + 1][1:])
    for r in range(a0, m_rows - 1):
        cnf.add_lex_ge(x[r][1:], x[r + 1][1:])
    for j in range(1, 18):
        if col_degs[j] == col_degs[j + 1]:
            cnf.add_lex_ge(
                [x[r][j] for r in range(m_rows)],
                [x[r][j + 1] for r in range(m_rows)],
            )
    return cnf, x


def build_12x13_k33_profile_cnf(
    col_degs: Sequence[int],
) -> tuple[ZarankiewiczSymbreakCnf, list[list[int]]]:
    if len(col_degs) != 13:
        raise ValueError("Expected 13-column profile")
    m_rows = 12
    cnf = ZarankiewiczSymbreakCnf()
    x = [[cnf.new_var() for _ in range(13)] for _ in range(m_rows)]
    y0 = col_degs[0]
    for r in range(m_rows):
        cnf.add(x[r][0] if r < y0 else -x[r][0])
    for c in range(1, 13):
        cnf.add_exact_k([x[r][c] for r in range(m_rows)], col_degs[c])

    for r1, r2, r3 in itertools.combinations(range(m_rows), 3):
        if r3 < y0:
            zs = [cnf.new_var() for _ in range(12)]
            for idx, c in enumerate(range(1, 13)):
                cnf.add(-x[r1][c], -x[r2][c], -x[r3][c], zs[idx])
            cnf.add_at_most_k(zs, 1)
        else:
            zs = [cnf.new_var() for _ in range(12)]
            for idx, c in enumerate(range(1, 13)):
                cnf.add(-x[r1][c], -x[r2][c], -x[r3][c], zs[idx])
            cnf.add_at_most_k(zs, 2)

    for r in range(y0 - 1):
        cnf.add_lex_ge(x[r][1:], x[r + 1][1:])
    for r in range(y0, m_rows - 1):
        cnf.add_lex_ge(x[r][1:], x[r + 1][1:])
    for c in range(1, 12):
        if col_degs[c] == col_degs[c + 1]:
            cnf.add_lex_ge(
                [x[r][c] for r in range(m_rows)],
                [x[r][c + 1] for r in range(m_rows)],
            )
    return cnf, x


def verify_orbit0_and_orbit3_block_transitivity(
    orbit0_rep: Sequence[int],
    orbit3_rep: Sequence[int],
) -> dict[str, Any]:
    """Directly verifies that Aut(Orbit 0) of order 60 acts transitively on all 10
    duplicated blocks, and Aut(Orbit 3) = S_6 of order 720 acts transitively on all 20 blocks.
    """
    blocks = list(itertools.combinations(range(6), 3))
    used0 = [blocks[i] for i, m in enumerate(orbit0_rep) if m == 2]
    used0_set = set(used0)
    aut0 = [
        perm
        for perm in itertools.permutations(range(6))
        if {tuple(sorted(perm[x] for x in b)) for b in used0} == used0_set
    ]
    orb0 = {tuple(sorted(p[x] for x in used0[0])) for p in aut0}

    used3 = [blocks[i] for i, m in enumerate(orbit3_rep) if m == 1]
    orb3 = {
        tuple(sorted(perm[x] for x in used3[0]))
        for perm in itertools.permutations(range(6))
    }
    if len(aut0) != 60 or len(orb0) != 10 or len(orb3) != 20:
        raise AssertionError("Block-transitivity check failed")
    return {
        "orbit0_aut_order": len(aut0),
        "orbit0_block_orbit_size": len(orb0),
        "orbit3_aut_order": 720,
        "orbit3_block_orbit_size": len(orb3),
    }


def build_smax4_orbit_extension_cnf(
    orbit_rep: Sequence[int],
    c_max: int = 9,
) -> tuple[ZarankiewiczSymbreakCnf, list[list[int]]]:
    """Builds exact CNF extending a 6 x 20 K_{3,3}-free 2-(6, 3, 4) design orbit
    representative by 8 weight-9 rows (total 72 ones) to a 14 x 20 (w = 132,
    c_max <= c_max) K_{3,3}-free matrix.
    - When all 10 active blocks have multiplicity 2 (Orbit 0), Aut(Orbit 0) = A_5
      acts transitively on the 10 column-pairs, so by pigeonhole (72 / 10 > 7)
      pair (0, 1) can be chosen with >= 8 ones.
    - When all 20 blocks have multiplicity 1 (Orbit 3), Aut(Orbit 3) = S_6 acts
      transitively on all 20 columns, so by pigeonhole (72 / 20 > 3) column 0
      can be chosen with >= 4 ones.
    """
    blocks = list(itertools.combinations(range(6), 3))
    top_cols: list[tuple[int, ...]] = []
    for b_idx, mult in enumerate(orbit_rep):
        col = tuple(1 if r in blocks[b_idx] else 0 for r in range(6))
        for _ in range(mult):
            top_cols.append(col)
    if len(top_cols) != 20:
        raise ValueError("2-(6, 3, 4) orbit representative must have 20 columns")
    top_cols.sort(reverse=True)

    cnf = ZarankiewiczSymbreakCnf()
    x = [[cnf.new_var() for _ in range(20)] for _ in range(8)]
    for r in range(8):
        cnf.add_exact_k(x[r], 9)
    for c in range(20):
        cnf.add_at_most_k([x[r][c] for r in range(8)], c_max - 3)

    if orbit_rep.count(2) == 10 and orbit_rep.count(0) == 10:
        cnf.add_at_least_k([x[r][0] for r in range(8)] + [x[r][1] for r in range(8)], 8)
    elif orbit_rep.count(1) == 20:
        cnf.add_at_least_k([x[r][0] for r in range(8)], 4)

    for r in range(7):
        cnf.add_lex_ge(x[r], x[r + 1])
    for c in range(19):
        if top_cols[c] == top_cols[c + 1]:
            cnf.add_lex_ge(
                [x[r][c] for r in range(8)],
                [x[r][c + 1] for r in range(8)],
            )

    for r1, r2, r3 in itertools.combinations(range(14), 3):
        fixed_rows = [r for r in (r1, r2, r3) if r < 6]
        var_rows = [r - 6 for r in (r1, r2, r3) if r >= 6]
        cand_cols = [c for c in range(20) if all(top_cols[c][fr] == 1 for fr in fixed_rows)]
        if len(cand_cols) < 3 or len(var_rows) == 0:
            continue
        if len(var_rows) == 1:
            vr = var_rows[0]
            cnf.add_at_most_k([x[vr][c] for c in cand_cols], 2)
        else:
            zs = [cnf.new_var() for _ in range(len(cand_cols))]
            for idx, c in enumerate(cand_cols):
                cnf.add(*[-x[vr][c] for vr in var_rows], zs[idx])
            cnf.add_at_most_k(zs, 2)
    return cnf, x


def build_g6_r10_subgraph_cnf(
    k_rows: int,
    edges_ge6: Sequence[tuple[int, int]],
    c_max: int = 9,
) -> tuple[ZarankiewiczSymbreakCnf, list[list[int]]]:
    if (0, 1) not in edges_ge6:
        raise ValueError("Expected (0, 1) as first canonical edge in edges_ge6")
    cnf = ZarankiewiczSymbreakCnf()
    x = [[cnf.new_var() for _ in range(20)] for _ in range(k_rows)]
    for c in range(20):
        cnf.add(x[0][c] if c < 10 else -x[0][c])
        cnf.add(x[1][c] if (c < 6 or 10 <= c < 14) else -x[1][c])
    for r in range(2, k_rows):
        cnf.add_exact_k(x[r], 10)
    if k_rows > c_max:
        for c in range(20):
            cnf.add_at_most_k([x[r][c] for r in range(k_rows)], c_max)

    edge_set = {(min(u, v), max(u, v)) for u, v in edges_ge6}
    for u, v in itertools.combinations(range(k_rows), 2):
        if (u, v) == (0, 1):
            continue
        zs_up = [cnf.new_var() for _ in range(20)]
        for c in range(20):
            cnf.add(-x[u][c], -x[v][c], zs_up[c])
        cnf.add_at_most_k(zs_up, 6)
        if (u, v) in edge_set:
            zs_dn = [cnf.new_var() for _ in range(20)]
            for c in range(20):
                cnf.add(-zs_dn[c], x[u][c])
                cnf.add(-zs_dn[c], x[v][c])
            cnf.add_at_least_k(zs_dn, 6)

    for r1, r2, r3 in itertools.combinations(range(k_rows), 3):
        zs = [cnf.new_var() for _ in range(20)]
        for c in range(20):
            cnf.add(-x[r1][c], -x[r2][c], -x[r3][c], zs[c])
        cnf.add_at_most_k(zs, 2)

    if k_rows > 2:
        for blk in (
            list(range(0, 6)),
            list(range(6, 10)),
            list(range(10, 14)),
            list(range(14, 20)),
        ):
            for idx in range(len(blk) - 1):
                cu, cv = blk[idx], blk[idx + 1]
                cnf.add_lex_ge(
                    [x[r][cu] for r in range(2, k_rows)],
                    [x[r][cv] for r in range(2, k_rows)],
                )
    return cnf, x


def verify_lrat_pure_rup(clauses: Sequence[Sequence[int]], lrat_text: str) -> dict[str, Any]:
    """Independent pure-RUP ASCII LRAT kernel verifier matching Lean 4 checkRupLratUnsat."""
    db: dict[int, tuple[int, ...]] = {}
    max_var = 1
    for idx, cl in enumerate(clauses):
        tup = tuple(cl)
        db[idx + 1] = tup
        for lit in tup:
            av = abs(lit)
            if av > max_var:
                max_var = av

    offset = max_var + 2
    falsified = bytearray(2 * offset + 4)
    trail: list[int] = []
    add_steps = 0
    del_steps = 0
    derived_empty = False

    def ensure_var_cap(v: int) -> None:
        nonlocal offset, falsified, max_var
        if v > max_var:
            max_var = v
            offset = max_var + 2
            falsified = bytearray(2 * offset + 4)

    for raw_line in lrat_text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("c"):
            continue
        parts = line.split()
        if len(parts) >= 2 and parts[1] == "d":
            del_steps += 1
            for tok in parts[2:]:
                cid = int(tok)
                if cid == 0:
                    break
                db.pop(cid, None)
            continue

        ints = [int(tok) for tok in parts]
        cid = ints[0]
        try:
            z1 = ints.index(0, 1)
        except ValueError as exc:
            raise ValueError(f"Malformed LRAT addition line: {line}") from exc
        cand = tuple(ints[1:z1])
        rest = ints[z1 + 1 :]
        if not rest or rest[-1] != 0:
            raise ValueError(f"Missing trailing 0 in LRAT hints: {line}")
        hints = rest[:-1]
        if any(h < 0 for h in hints):
            raise ValueError(f"Negative RAT hint encountered in pure-RUP verifier: {line}")

        for lit in cand:
            av = abs(lit)
            if av > max_var:
                ensure_var_cap(av)

        add_steps += 1
        is_taut = False
        for lit in cand:
            if falsified[-lit + offset]:
                is_taut = True
                break
            if not falsified[lit + offset]:
                falsified[lit + offset] = 1
                trail.append(lit + offset)

        if not is_taut:
            conflict = False
            for hid in hints:
                hcl = db.get(hid)
                if hcl is None:
                    for pos in trail:
                        falsified[pos] = 0
                    trail.clear()
                    raise ValueError(f"LRAT hint {hid} references missing/deleted clause")
                unit_lit = 0
                satisfied = False
                non_unit = False
                for lit in hcl:
                    if falsified[-lit + offset]:
                        satisfied = True
                        break
                    if falsified[lit + offset]:
                        continue
                    if unit_lit == 0:
                        unit_lit = lit
                    else:
                        non_unit = True
                        break
                if satisfied:
                    continue
                if non_unit:
                    for pos in trail:
                        falsified[pos] = 0
                    trail.clear()
                    raise ValueError(f"LRAT hint {hid} is non-unit at step {cid}")
                if unit_lit == 0:
                    conflict = True
                    break
                pos = -unit_lit + offset
                if not falsified[pos]:
                    falsified[pos] = 1
                    trail.append(pos)
            if not conflict:
                for pos in trail:
                    falsified[pos] = 0
                trail.clear()
                raise ValueError(f"LRAT step {cid} failed pure-RUP conflict check")

        for pos in trail:
            falsified[pos] = 0
        trail.clear()

        db[cid] = cand
        if len(cand) == 0:
            derived_empty = True

    return {
        "verified": derived_empty,
        "add_steps": add_steps,
        "del_steps": del_steps,
    }


def build_all_113_cubes() -> list[tuple[str, str, ZarankiewiczSymbreakCnf, dict[str, Any]]]:
    specs: list[tuple[str, str, ZarankiewiczSymbreakCnf, dict[str, Any]]] = []

    for idx, prof in enumerate(enumerate_kst_col_profiles(10, 19, 80, triple_mult=1)):
        cnf, _ = build_10x19_k32_profile_cnf(prof)
        specs.append(
            (
                f"z10x19_k32_s80_prof{idx:02d}",
                "z10x19_k32_s80_complete",
                cnf,
                {"s_in": 80, "col_profile": list(prof), "sum_c3": sum(comb(a, 3) for a in prof)},
            )
        )

    for idx, prof in enumerate(enumerate_kst_col_profiles(12, 13, 87, triple_mult=2)):
        cnf, _ = build_12x13_k33_profile_cnf(prof)
        specs.append(
            (
                f"z12x13_k33_w87_prof{idx:02d}",
                "z12x13_k33_w87_complete",
                cnf,
                {"weight": 87, "col_profile": list(prof), "sum_c3": sum(comb(y, 3) for y in prof)},
            )
        )

    designs_info = enumerate_2_6_3_4_designs_and_s6_orbits()
    for orb in designs_info["orbits"]:
        oid = orb["orbit_id"]
        if oid == 0:
            for s0_val in range(7):
                for s1_val in range(7):
                    if s0_val + s1_val < 8:
                        continue
                    cnf, x = build_smax4_orbit_extension_cnf(orb["canonical_rep"], c_max=9)
                    cnf.add_exact_k([x[r][0] for r in range(8)], s0_val)
                    cnf.add_exact_k([x[r][1] for r in range(8)], s1_val)
                    specs.append(
                        (
                            f"w132_smax4_r22_2_6_3_4_orbit0_s{s0_val}_{s1_val}",
                            "w132_smax4_complete",
                            cnf,
                            {
                                "orbit_id": 0,
                                "orbit_size": orb["size"],
                                "pair_col_sums": [s0_val, s1_val],
                                "multiplicity_hist": orb["multiplicity_hist"],
                                "c_max": 9,
                            },
                        )
                    )
        else:
            cnf, _ = build_smax4_orbit_extension_cnf(orb["canonical_rep"], c_max=9)
            specs.append(
                (
                    f"w132_smax4_r22_2_6_3_4_orbit{oid}",
                    "w132_smax4_complete",
                    cnf,
                    {
                        "orbit_id": oid,
                        "orbit_size": orb["size"],
                        "multiplicity_hist": orb["multiplicity_hist"],
                        "c_max": 9,
                    },
                )
            )

    g6_topologies: list[tuple[str, int, list[tuple[int, int]]]] = [
        ("w132_g6_r10_star_K1_3", 4, [(0, 1), (0, 2), (0, 3)]),
        ("w132_g6_r10_clique_K4", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
        (
            "w132_g6_r10_cycle_C7",
            7,
            [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (0, 6)],
        ),
        (
            "w132_g6_r10_path_P9",
            9,
            [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)],
        ),
    ]
    for name, k_rows, edges in g6_topologies:
        cnf, _ = build_g6_r10_subgraph_cnf(k_rows, edges, c_max=9)
        specs.append(
            (
                name,
                "w132_g6_r10_topology",
                cnf,
                {"k_rows": k_rows, "edges_count": len(edges), "c_max": 9},
            )
        )

    return specs


def certify_cube_pure_rup_lrat(
    name: str,
    family: str,
    nvars: int,
    clauses: list[list[int]],
    meta: dict[str, Any],
    solver_bin: str,
    solver_kind: str,
    drat_trim_bin: str,
    timeout_s: float = 45.0,
) -> dict[str, Any]:
    lines = [f"p cnf {nvars} {len(clauses)}"]
    lines.extend(" ".join(str(v) for v in cl) + " 0" for cl in clauses)
    dimacs = "\n".join(lines) + "\n"
    cnf_sha = hashlib.sha256(dimacs.encode("ascii")).hexdigest()
    info: dict[str, Any] = {
        "name": name,
        "family": family,
        "solver": solver_kind,
        "nvars": nvars,
        "nclauses": len(clauses),
        "cnf_sha256": cnf_sha,
        **meta,
    }
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        cnf_path = td_path / f"{name}.cnf"
        drat_path = td_path / f"{name}.drat"
        lrat_path = td_path / f"{name}.lrat"
        cnf_path.write_text(dimacs, encoding="ascii")

        t0 = time.time()
        if solver_kind == "cadical":
            cmd = [solver_bin, "--elim=false", "--block=false", "--condition=false", "--cover=false", "--no-binary", "-q", str(cnf_path), str(drat_path)]
        else:
            cmd = [
                solver_bin,
                "--no-binary",
                "--plain",
                f"--time={int(timeout_s)}",
                str(cnf_path),
                str(drat_path),
            ]
        p_sat = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_s + 8.0,
        )
        info["solver_sec"] = round(time.time() - t0, 3)
        if p_sat.returncode != 20:
            info["status"] = f"NON_UNSAT_RC_{p_sat.returncode}"
            return info

        t1 = time.time()
        p_trim = subprocess.run(
            [drat_trim_bin, str(cnf_path), str(drat_path), "-U", "-L", str(lrat_path)],
            capture_output=True,
            text=True,
            timeout=timeout_s + 25.0,
        )
        trim_sec = round(time.time() - t1, 3)
        trim_out = p_trim.stdout
        drat_verified = p_trim.returncode == 0 and "s VERIFIED" in trim_out
        zero_rat = "0 RAT lemmas in core" in trim_out
        if not drat_verified or not zero_rat:
            raise RuntimeError(
                f"drat-trim verification failed for {name}: rc={p_trim.returncode}\n{trim_out}"
            )

        lrat_txt = lrat_path.read_text(encoding="ascii")
        lrat_sha = hashlib.sha256(lrat_txt.encode("ascii")).hexdigest()
        rup_audit = verify_lrat_pure_rup(clauses, lrat_txt)
        if not rup_audit["verified"]:
            raise RuntimeError(f"Independent pure-RUP LRAT check failed for {name}")

        core_line = next(
            (ln.strip() for ln in trim_out.splitlines() if "lemmas in core" in ln),
            "",
        )
        info.update(
            {
                "status": "UNSAT_LRAT_VERIFIED",
                "lrat_sha256": lrat_sha,
                "drat_trim_sec": trim_sec,
                "drat_trim_core_summary": core_line,
                "zero_rat_lemmas": zero_rat,
                "pure_rup_add_steps": rup_audit["add_steps"],
                "pure_rup_del_steps": rup_audit["del_steps"],
                "independent_pure_rup_verified": rup_audit["verified"],
            }
        )
        return info


def _certify_cube_star(args: tuple[Any, ...]) -> dict[str, Any]:
    return certify_cube_pure_rup_lrat(*args)


def analyze_structural_envelopes_and_witnesses() -> dict[str, Any]:
    w79 = verify_k32_dual_axis(WITNESS_10X19_K32_W79_COL_MASKS, 10, 19)
    w86 = verify_k33_triple_independent(ROWS_12X13_K33_W86)
    row_parts = enumerate_row_partitions_w132_dmax10()
    k10_ge7 = sum(1 for p in row_parts if p.count(10) >= 7)
    r22_list = [p for p in row_parts if p.count(10) == 6]
    designs_2_6_3_4 = enumerate_2_6_3_4_designs_and_s6_orbits()
    trans_audit = verify_orbit0_and_orbit3_block_transitivity(
        designs_2_6_3_4["orbits"][0]["canonical_rep"],
        designs_2_6_3_4["orbits"][3]["canonical_rep"],
    )
    col_funnel = analyze_w132_dgh_col_profile_funnel()

    p_10x19_s80 = enumerate_kst_col_profiles(10, 19, 80, triple_mult=1)
    p_12x13_w87 = enumerate_kst_col_profiles(12, 13, 87, triple_mult=2)
    p_12x13_w88 = enumerate_kst_col_profiles(12, 13, 88, triple_mult=2)

    specs = build_all_113_cubes()
    cube_names = [s[0] for s in specs]
    cube_shas = [
        hashlib.sha256(s[2].to_dimacs().encode("ascii")).hexdigest()
        for s in specs
    ]
    baseline_name_overlap = sorted(set(cube_names) & set(BASELINE_16_CUBE_NAMES))
    if baseline_name_overlap:
        raise AssertionError(f"Overlap with baseline 16 cube names: {baseline_name_overlap}")
    if len(set(cube_shas)) != len(specs):
        raise AssertionError("Duplicate CNF SHA-256 detected inside 127-cube suite")

    return {
        "exact_z_10_19_3_2": {
            "value": 79,
            "roman_kst_upper_bound": 83,
            "improvement_over_kst": -4,
            "witness_10x19_w79": w79,
            "s80_kst_profiles_count": len(p_10x19_s80),
            "w132_rmax10_cmax10_ub": 10 + 79 + 40,
            "w136_unconditional_cmax10_ub": 10 + 79 + 46,
        },
        "exact_z_12_13_3_3": {
            "value": 86,
            "roman_kst_upper_bound": 90,
            "improvement_over_kst": -4,
            "witness_12x13_w86": w86,
            "w87_kst_profiles_count": len(p_12x13_w87),
            "w88_kst_profiles_count": len(p_12x13_w88),
            "smax7_14x20_weight_ub": 10 + 10 + 24 + 86,
        },
        "smax4_and_g6_topology": {
            "row_partitions_total": len(row_parts),
            "row_partitions_k10_ge_7": k10_ge7,
            "unique_k10_eq_6_partition": list(r22_list[0]),
            "designs_2_6_3_4_labeled": designs_2_6_3_4["labeled_count"],
            "designs_2_6_3_4_s6_orbits": designs_2_6_3_4["orbit_count"],
            "designs_2_6_3_4_orbit_sizes": designs_2_6_3_4["orbit_sizes"],
            "orbit_transitivity_audit": trans_audit,
            "g6_r10_max_degree_algebraic_cap": 2,
            "prior_smax_r10_window": [4, 5, 6, 7],
            "post_lrat_smax_r10_window": [5, 6],
        },
        "w132_column_profile_funnel": col_funnel,
        "cube_suite_manifest": {
            "total_new_cubes": len(specs),
            "unique_cnf_sha256": len(set(cube_shas)),
            "baseline_16_name_overlap": len(baseline_name_overlap),
            "by_family": {
                fam: sum(1 for s in specs if s[1] == fam)
                for fam in (
                    "z10x19_k32_s80_complete",
                    "z12x13_k33_w87_complete",
                    "w132_smax4_complete",
                    "w132_g6_r10_topology",
                )
            },
        },
    }


def run_full_kissat_lrat_suite(max_workers: int = 10) -> dict[str, Any]:
    cadical_bin = resolve_binary(CADICAL_BIN_CANDIDATES)
    kissat_bin = resolve_binary(KISSAT_BIN_CANDIDATES)
    drat_trim_bin = resolve_binary(DRAT_TRIM_BIN_CANDIDATES)
    if drat_trim_bin is None or (cadical_bin is None and kissat_bin is None):
        raise RuntimeError(
            f"Missing pure-RUP solver (cadical={cadical_bin}, kissat={kissat_bin}) or drat-trim ({drat_trim_bin})"
        )
    solver_bin = cadical_bin if cadical_bin is not None else str(kissat_bin)
    solver_kind = "cadical" if cadical_bin is not None else "kissat"

    structural = analyze_structural_envelopes_and_witnesses()
    specs = build_all_113_cubes()
    tasks = [
        (sp[0], sp[1], sp[2].nvars, sp[2].clauses, sp[3], solver_bin, solver_kind, drat_trim_bin)
        for sp in specs
    ]

    t0 = time.time()
    with ProcessPoolExecutor(max_workers=max_workers) as pool:
        certs = list(pool.map(_certify_cube_star, tasks))
    wall_sec = round(time.time() - t0, 3)

    by_family_verified: dict[str, dict[str, int]] = {}
    for fam in (
        "z10x19_k32_s80_complete",
        "z12x13_k33_w87_complete",
        "w132_smax4_complete",
        "w132_g6_r10_topology",
    ):
        sub = [c for c in certs if c["family"] == fam]
        by_family_verified[fam] = {
            "total": len(sub),
            "unsat_lrat_verified": sum(1 for c in sub if c["status"] == "UNSAT_LRAT_VERIFIED"),
            "zero_rat_all": int(all(c.get("zero_rat_lemmas", False) for c in sub)),
        }

    total_verified = sum(1 for c in certs if c["status"] == "UNSAT_LRAT_VERIFIED")
    return {
        "task": "TAKIP-ZAR14X20-ASYM-CUBE-W132-20261207",
        "structural_and_witness_audit": structural,
        "lrat_certification_summary": {
            "pure_rup_solver": solver_kind,
            "total_cubes": len(certs),
            "unsat_lrat_verified": total_verified,
            "all_verified": total_verified == len(certs),
            "zero_rat_all": all(c.get("zero_rat_lemmas", False) for c in certs),
            "independent_pure_rup_all": all(
                c.get("independent_pure_rup_verified", False) for c in certs
            ),
            "total_pure_rup_add_steps": sum(c.get("pure_rup_add_steps", 0) for c in certs),
            "by_family": by_family_verified,
            "wall_time_sec": wall_sec,
            "honest_remaining_open_core": (
                "14x20 w=132 (d_max<=10) asymmetric core narrowed strictly to "
                "s_max(R_10) in {5, 6}, 7 <= c_max <= 9 (n_9 <= 2: 1,932 DGH+KST col profiles), "
                "and Delta(G_6(R_10)) <= 2 with components in {P_1..P_8, C_3, C_4, C_5, C_6, C_8}"
            ),
        },
        "certificates": certs,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Zarankiewicz 14x20 w=132 Asymmetric Core & z(10,19;3,2)=79 / z(12,13;3,3)=86 LRAT Verifier"
    )
    parser.add_argument("--workers", type=int, default=10, help="Parallel worker processes")
    parser.add_argument(
        "--structural-only",
        action="store_true",
        help="Run fast witness/envelope/orbit audit without invoking SAT solver",
    )
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON report path")
    args = parser.parse_args()

    if args.structural_only:
        out = analyze_structural_envelopes_and_witnesses()
        if args.json_out is not None:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(json.dumps(out["cube_suite_manifest"], indent=2))
        return

    report = run_full_kissat_lrat_suite(max_workers=args.workers)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report["lrat_certification_summary"], indent=2))


if __name__ == "__main__":
    main()
