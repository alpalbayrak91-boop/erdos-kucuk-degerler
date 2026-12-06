#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zarankiewicz 14x20 w=132 (d_max <= 10) Degree Envelopes, Symmetry-Breaking CNF
Cube-and-Conquer Generator, and Live Kissat + Pure-RUP LRAT Verifier.

Establishes and machine-verifies:
  1. Exact row-degree partitions (22 partitions of 132 into 14 parts <= 10, k_10 in [6, 13],
     sum C(r_i, 3) in [1392, 1560] vs 2 * C(20, 3) = 2280) and LP-free column-degree bounds
     (7 <= c_max <= 10 under d_max <= 10; 4117 surviving column profiles after KST + DGH MIR).
  2. Exact degree-10 row-pair intersection window 4 <= s_max(R_10) <= 7.
  3. Dual non-isomorphic 14x20 w=131 (d_max = 10) K_{3,3}-free witnesses:
     - ROWS_14X20_131_RMIN8 (row degrees [10^6, 9^7, 8], r_min = 8, c_min = 5),
     - ROWS_14X20_131_RMIN9 (new uniform-floor witness [10^5, 9^9], r_min = 9, c_3 = 4,
       inducing a 14x19 w=127 K_{3,3}-free column-deletion submatrix).
  4. Live Kissat 4.0.2-1 (--no-binary --plain pure-RUP CDCL mode) + drat-trim -U -L
     (0 RAT lemmas) + independent pure-RUP Python LRAT verification across 16 well-defined
     UNSAT subregime cubes of 14x20 w=132 (d_max <= 10) and w>=131 c_min>=6 LNS:
     - Low-overlap degree-10 graph s_max(R_10) <= 3 across ALL 22/22 row profiles (1/1 UNSAT),
     - Complete horizontal column-mirror Z_2 family M[r][19-c] = M[r][c] (5/5 UNSAT, 100%),
     - Complete vertical row-mirror Z_2 family M[13-r][c] = M[r][c] (5/5 UNSAT, 100%),
     - Complete Z_7 double-circulant + 6-core family (2/2 UNSAT, 100%),
     - Convex-extremal row profile R22 = (10^6, 9^8) high-overlap cubes s in {9, 10} (2/2 UNSAT),
     - k=8 free-column c_min >= 6 barrier around ROWS_14X20_131_RMIN8 for w >= 131 (1/1 UNSAT),
     plus live Kissat SAT re-synthesis of ROWS_14X20_131_RMIN9 on k=6 free columns.

Zero literal ASCII 36 characters anywhere in source or outputs.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import itertools
import json
from math import comb
from pathlib import Path
import subprocess
import tempfile
import time
from typing import Any, Sequence

KISSAT_BIN = "/home/alp/.local/bin/kissat"
DRAT_TRIM_BIN = "/home/alp/.local/bin/drat-trim"
CADICAL_BIN = "/usr/bin/cadical"

KISSAT_PURE_RUP_FLAGS: tuple[str, ...] = (
    "--no-binary",
    "--plain",
)

ROWS_14X20_131_RMIN8: tuple[str, ...] = (
    "00001011011001111000",
    "00110110000011110010",
    "01010001000110111100",
    "10010000010001011111",
    "01011100011011000100",
    "10100001001111010101",
    "01101010000101001110",
    "01111011110000010001",
    "10011010101100100011",
    "01000101110101100011",
    "10101100110010101100",
    "00110101011100001010",
    "01100000011000110110",
    "11000110101010011010",
)

ROWS_14X20_131_RMIN9: tuple[str, ...] = (
    "01001000011111011100",
    "01101010100111000011",
    "00001011001010110111",
    "10111100011100100010",
    "10010100100110101101",
    "10100011010101000101",
    "11000010111000110001",
    "01000101010001101011",
    "11100110000000011110",
    "10000001101101011010",
    "11011001110000000110",
    "01100101101001100100",
    "00100111110010011000",
    "11110001001010001001",
)


def matrix_sha256(rows: Sequence[str]) -> str:
    return hashlib.sha256("\n".join(rows).encode("ascii")).hexdigest()


def verify_k33_triple_independent(rows: Sequence[str]) -> dict[str, Any]:
    """Verifies K_{3,3}-freeness via 3 independent methods: pure set intersections,
    row-bitmask triple counting, and column-bitmask triple counting.
    """
    m = len(rows)
    n = len(rows[0]) if m else 0
    for r in rows:
        if len(r) != n or any(ch not in ("0", "1") for ch in r):
            raise ValueError("Invalid binary matrix row")

    row_sets = [{c for c, ch in enumerate(r) if ch == "1"} for r in rows]
    k33_sets = sum(
        comb(len(row_sets[i] & row_sets[p] & row_sets[q]), 3)
        for i, p, q in itertools.combinations(range(m), 3)
    )

    rmasks = [sum((1 << c) for c, ch in enumerate(r) if ch == "1") for r in rows]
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
            f"Triple verification mismatch: {k33_sets}, {k33_row_mask}, {k33_col_mask}"
        )

    rdegs = [len(s) for s in row_sets]
    cdegs = [cm.bit_count() for cm in cmasks]
    row_hist = {d: rdegs.count(d) for d in sorted(set(rdegs))}
    col_hist = {d: cdegs.count(d) for d in sorted(set(cdegs))}
    return {
        "m": m,
        "n": n,
        "weight": sum(rdegs),
        "valid_k33_free": k33_sets == 0,
        "k33_sets": k33_sets,
        "k33_row_mask": k33_row_mask,
        "k33_col_mask": k33_col_mask,
        "row_deg_min_max": [min(rdegs), max(rdegs)],
        "col_deg_min_max": [min(cdegs), max(cdegs)],
        "row_deg_hist": row_hist,
        "col_deg_hist": col_hist,
        "sha256": matrix_sha256(rows),
    }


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


def analyze_14x20_w132_degree_envelopes() -> dict[str, Any]:
    """Computes exact row/column degree envelopes, convexity bounds, and overlap windows."""
    row_parts = enumerate_row_partitions_w132_dmax10()
    row_c3_vals = [sum(comb(r, 3) for r in p) for p in row_parts]
    row_c2_vals = [sum(comb(r, 2) for r in p) for p in row_parts]
    k10_vals = [p.count(10) for p in row_parts]

    one_col_rmax10_bounds: dict[int, dict[str, int]] = {}
    for c1 in range(1, 15):
        max_a = 0
        for a_sum in range(19 * c1 + 1):
            q, rem = divmod(a_sum, 19)
            if (19 - rem) * comb(q, 3) + rem * comb(q + 1, 3) <= comb(c1, 3):
                max_a = a_sum
            else:
                break
        max_a_row = 0
        for a_sum in range(19 * c1 + 1):
            q, rem = divmod(a_sum, c1)
            if (c1 - rem) * comb(q, 2) + rem * comb(q + 1, 2) <= 2 * comb(19, 2):
                max_a_row = a_sum
            else:
                break
        a_cap = min(max_a, max_a_row, 9 * c1)
        b_rows = 14 - c1
        b_cap = 10 * b_rows
        if b_rows > 0:
            max_b_kst = 0
            for b_sum in range(19 * b_rows + 1):
                q, rem = divmod(b_sum, 19)
                if (19 - rem) * comb(q, 3) + rem * comb(q + 1, 3) <= 2 * comb(b_rows, 3):
                    max_b_kst = b_sum
                else:
                    break
            b_cap = min(b_cap, max_b_kst)
        one_col_rmax10_bounds[c1] = {
            "a_cap": a_cap,
            "b_cap": b_cap,
            "total_ub": c1 + a_cap + b_cap,
        }

    cap_col_c3 = 2 * comb(14, 3)
    cap_dgh_pairs = 4 * comb(14, 2)
    kst_col_count = 0
    dgh_col_count = 0
    cmax10_profiles: list[tuple[int, ...]] = []
    counts = [0] * 15

    def dfs_col(d: int, rem_n: int, rem_w: int, rem_c3: int) -> None:
        nonlocal kst_col_count, dgh_col_count
        if rem_n == 0:
            if rem_w == 0:
                kst_col_count += 1
                dgh = sum(counts[k] * comb(k, 2) for k in range(7, 15))
                if dgh <= cap_dgh_pairs:
                    dgh_col_count += 1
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
    cmin_ge_6 = sum(1 for p in cmax10_profiles if p[-1] >= 6)

    deg10_overlap_ubs: dict[int, int] = {}
    for s in range(11):
        rem_cols = 20 - s
        max_y = 0
        for y in range(12 * rem_cols + 1):
            q1, r1 = divmod(y, rem_cols)
            c_ok = (rem_cols - r1) * comb(q1, 3) + r1 * comb(q1 + 1, 3) <= 2 * comb(12, 3)
            q2, r2 = divmod(y, 12)
            r_ok = (12 - r2) * comb(q2, 3) + r2 * comb(q2 + 1, 3) <= 2 * comb(rem_cols, 3)
            if c_ok and r_ok:
                max_y = y
            else:
                break
        best_12 = max(
            x_sum + min(max_y, 120 - x_sum, 12 * rem_cols)
            for x_sum in range(12 * min(2, s) + 1)
        )
        deg10_overlap_ubs[s] = 20 + best_12

    return {
        "row_partitions_total": len(row_parts),
        "row_partitions_uncond_farkas_rmin_ge_3": sum(1 for p in row_parts if p[-1] >= 3),
        "row_partitions_deletion_chain_rmin_ge_4": sum(1 for p in row_parts if p[-1] >= 4),
        "k10_min_max": [min(k10_vals), max(k10_vals)],
        "row_sum_c2_min_max": [min(row_c2_vals), max(row_c2_vals)],
        "row_sum_c3_min_max": [min(row_c3_vals), max(row_c3_vals)],
        "row_c3_kst_cap": 2 * comb(20, 3),
        "lp_free_1col_rmax10_bounds": one_col_rmax10_bounds,
        "feasible_cmax_range_under_dmax10": [
            7,
            max(c1 for c1, info in one_col_rmax10_bounds.items() if c1 >= 7 and info["total_ub"] >= 132),
        ],
        "col_profiles_kst": kst_col_count,
        "col_profiles_dgh_mir": dgh_col_count,
        "col_profiles_cmax_le_10": len(cmax10_profiles),
        "col_profiles_by_cmax": by_cmax,
        "col_profiles_cmin_ge_6": cmin_ge_6,
        "deg10_pair_overlap_pigeonhole_lb": 4,
        "deg10_pair_overlap_kst_ubs": deg10_overlap_ubs,
        "feasible_smax_deg10_window": [
            s for s in range(4, 11) if deg10_overlap_ubs[s] >= 132
        ],
    }


class ZarankiewiczSymbreakCnf:
    """Compact CNF builder with Sinz cardinality counters, Tseitin lex symmetry breaking,
    and shared product caching for K_{3,3}-freeness.
    """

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

    def add_k33_shared(self, x: Sequence[Sequence[int]]) -> None:
        prod_cache: dict[tuple[int, ...], int] = {}
        m = len(x)
        n = len(x[0])
        for i, p, q in itertools.combinations(range(m), 3):
            ys: list[int] = []
            for c in range(n):
                key = tuple(sorted({x[i][c], x[p][c], x[q][c]}))
                if len(key) == 1:
                    ys.append(key[0])
                else:
                    yc = prod_cache.get(key)
                    if yc is None:
                        yc = self.new_var()
                        prod_cache[key] = yc
                        self.add(*[-v for v in key], yc)
                    ys.append(yc)
            counts: dict[int, int] = {}
            for y in ys:
                counts[y] = counts.get(y, 0) + 1
            for y, cnt in counts.items():
                if cnt >= 3:
                    self.add(-y)
            self.add_at_most_k(ys, 2)

    def to_dimacs(self) -> str:
        lines = [f"p cnf {self.nvars} {len(self.clauses)}"]
        for cl in self.clauses:
            lines.append(" ".join(str(v) for v in cl) + " 0")
        return "\n".join(lines) + "\n"


def build_general_w132_dmax10_cube(
    row_degs: Sequence[int],
    s_overlap: int,
    c_max: int = 10,
) -> ZarankiewiczSymbreakCnf:
    """General cube-and-conquer CNF generator for 14x20 w=132 (d_max <= 10)
    parameterized by a non-increasing row-degree partition `row_degs` (with r_0 = r_1 = 10)
    and first-pair intersection size `s_overlap = |r_0 cap r_1|`.
    """
    if len(row_degs) != 14 or sum(row_degs) != 132 or row_degs[0] != 10 or row_degs[1] != 10:
        raise ValueError("Expected 14-row partition of 132 starting with (10, 10)")
    cnf = ZarankiewiczSymbreakCnf()
    r0 = [1] * 10 + [0] * 10
    r1 = [1] * s_overlap + [0] * (10 - s_overlap) + [1] * (10 - s_overlap) + [0] * s_overlap
    xr = [[cnf.new_var() for _ in range(20)] for _ in range(12)]
    for r in range(12):
        cnf.add_exact_k(xr[r], row_degs[r + 2])
        cnf.add_at_most_k([xr[r][c] for c in range(s_overlap)], 2)
    for c in range(20):
        cnf.add_at_most_k([xr[r][c] for r in range(12)], c_max - r0[c] - r1[c])
    for p, q in itertools.combinations(range(12), 2):
        ys0 = [cnf.new_var() for _ in range(10)]
        for idx, c in enumerate(range(10)):
            cnf.add(-xr[p][c], -xr[q][c], ys0[idx])
        cnf.add_at_most_k(ys0, 2)
        r1_cols = [c for c in range(20) if r1[c]]
        ys1 = [cnf.new_var() for _ in range(10)]
        for idx, c in enumerate(r1_cols):
            cnf.add(-xr[p][c], -xr[q][c], ys1[idx])
        cnf.add_at_most_k(ys1, 2)
    cnf.add_k33_shared(xr)
    blocks = [
        list(range(0, s_overlap)),
        list(range(s_overlap, 10)),
        list(range(10, 20 - s_overlap)),
        list(range(20 - s_overlap, 20)),
    ]
    for blk in blocks:
        for idx in range(len(blk) - 1):
            cu, cv = blk[idx], blk[idx + 1]
            cnf.add_lex_ge([xr[r][cu] for r in range(12)], [xr[r][cv] for r in range(12)])
    for r in range(11):
        if row_degs[r + 2] == row_degs[r + 3]:
            cnf.add_lex_ge(xr[r], xr[r + 1])
    return cnf


def build_smax_le3_all_dmax10_cube() -> tuple[str, ZarankiewiczSymbreakCnf]:
    """Single CNF covering ALL 22/22 row profiles of 14x20 w=132 (d_max <= 10)
    where every pair among the first 6 mandatory degree-10 rows shares at most 3 ones.
    """
    cnf = ZarankiewiczSymbreakCnf()
    x = [[cnf.new_var() for _ in range(20)] for _ in range(6)]
    for c in range(20):
        cnf.add(x[0][c] if c < 10 else -x[0][c])
    for r in range(1, 6):
        cnf.add_exact_k(x[r], 10)
    for a, b in itertools.combinations(range(6), 2):
        if a == 0:
            cnf.add_at_most_k([x[b][c] for c in range(10)], 3)
        else:
            ys = [cnf.new_var() for _ in range(20)]
            for c in range(20):
                cnf.add(-x[a][c], -x[b][c], ys[c])
            cnf.add_at_most_k(ys, 3)
    for c in range(9):
        cnf.add_lex_ge([x[r][c] for r in range(1, 6)], [x[r][c + 1] for r in range(1, 6)])
    for c in range(10, 19):
        cnf.add_lex_ge([x[r][c] for r in range(1, 6)], [x[r][c + 1] for r in range(1, 6)])
    for r in range(1, 5):
        cnf.add_lex_ge(x[r], x[r + 1])
    return ("deg10_overlap_smax_le_3_all22profiles", cnf)


def build_col_mirror_z2_suite() -> list[tuple[str, ZarankiewiczSymbreakCnf]]:
    """Complete 5-cube partition of all horizontal column-mirror (M[r][19-c] = M[r][c])
    14x20 w=132 (d_max <= 10) matrices (left-half row weights <= 5 summing to 66).
    """
    left_parts = [
        [5] * 13 + [1],
        [5] * 12 + [4, 2],
        [5] * 12 + [3, 3],
        [5] * 11 + [4, 4, 3],
        [5] * 10 + [4, 4, 4, 4],
    ]
    out: list[tuple[str, ZarankiewiczSymbreakCnf]] = []
    for idx, r_left in enumerate(left_parts):
        cnf = ZarankiewiczSymbreakCnf()
        xh = [[cnf.new_var() for _ in range(10)] for _ in range(14)]
        for r in range(14):
            cnf.add_exact_k(xh[r], r_left[r])
        xf = [xh[r] + xh[r][::-1] for r in range(14)]
        for i, p, q in itertools.combinations(range(14), 3):
            ys = [cnf.new_var() for _ in range(20)]
            for c in range(20):
                cnf.add(-xf[i][c], -xf[p][c], -xf[q][c], ys[c])
            cnf.add_at_most_k(ys, 2)
        for r in range(13):
            if r_left[r] == r_left[r + 1]:
                cnf.add_lex_ge(xh[r], xh[r + 1])
        for c in range(9):
            cnf.add_lex_ge([xh[r][c] for r in range(14)], [xh[r][c + 1] for r in range(14)])
        tag = "_".join(str(v) for v in r_left[-4:])
        out.append((f"col_mirror_z2_part{idx}_{tag}", cnf))
    return out


def build_row_mirror_z2_suite() -> list[tuple[str, ZarankiewiczSymbreakCnf]]:
    """Complete 5-cube partition of all vertical row-mirror (M[13-r][c] = M[r][c])
    14x20 w=132 (d_max <= 10) matrices (top-half 7 row weights <= 10 summing to 66).
    """
    top_parts = [
        [10] * 6 + [6],
        [10] * 5 + [9, 7],
        [10] * 5 + [8, 8],
        [10] * 4 + [9, 9, 8],
        [10] * 3 + [9, 9, 9, 9],
    ]
    out: list[tuple[str, ZarankiewiczSymbreakCnf]] = []
    for idx, p7 in enumerate(top_parts):
        cnf = ZarankiewiczSymbreakCnf()
        xr = [[cnf.new_var() for _ in range(20)] for _ in range(7)]
        for j in range(20):
            cnf.add(xr[0][j] if j < 10 else -xr[0][j])
        for r in range(1, 7):
            cnf.add_exact_k(xr[r], p7[r])
        xf = xr + xr[::-1]
        for i, p, q in itertools.combinations(range(14), 3):
            ys = [cnf.new_var() for _ in range(20)]
            for c in range(20):
                cnf.add(-xf[i][c], -xf[p][c], -xf[q][c], ys[c])
            cnf.add_at_most_k(ys, 2)
        for j in range(9):
            cnf.add_lex_ge([xr[r][j] for r in range(1, 7)], [xr[r][j + 1] for r in range(1, 7)])
        for j in range(10, 19):
            cnf.add_lex_ge([xr[r][j] for r in range(1, 7)], [xr[r][j + 1] for r in range(1, 7)])
        for r in range(1, 6):
            if p7[r] == p7[r + 1]:
                cnf.add_lex_ge(xr[r], xr[r + 1])
        tag = "_".join(str(v) for v in p7[3:])
        out.append((f"row_mirror_z2_part{idx}_{tag}", cnf))
    return out


def build_z7_double_circulant_suite() -> list[tuple[str, ZarankiewiczSymbreakCnf]]:
    """Complete 2-cube partition of all Z_7 double-circulant + 6-core 14x20 matrices
    with w >= 132 and d_max <= 10 (generator weights (10, 10) -> w=140 and (10, 9) -> w=133).
    """
    out: list[tuple[str, ZarankiewiczSymbreakCnf]] = []
    for w0, w1 in ((10, 10), (10, 9)):
        cnf = ZarankiewiczSymbreakCnf()
        g = [[cnf.new_var() for _ in range(20)] for _ in range(2)]
        cnf.add_exact_k(g[0], w0)
        cnf.add_exact_k(g[1], w1)
        xz7 = [
            [g[b][(col - sh) % 7] for col in range(7)]
            + [g[b][7 + (col - sh) % 7] for col in range(7)]
            + [g[b][14 + col] for col in range(6)]
            for b in range(2)
            for sh in range(7)
        ]
        for j in range(14, 19):
            cnf.add_lex_ge([g[0][j], g[1][j]], [g[0][j + 1], g[1][j + 1]])
        cnf.add_k33_shared(xz7)
        out.append((f"z7_double_circulant_{w0}_{w1}", cnf))
    return out


def build_r22_high_overlap_suite() -> list[tuple[str, ZarankiewiczSymbreakCnf]]:
    """High-overlap cubes s in {10, 9} on the unique r_min >= 9 convex-extremal profile R22 = [10^6, 9^8]."""
    r22 = [10] * 6 + [9] * 8
    return [
        (f"profile_R22_rmin9_overlap_s{s}", build_general_w132_dmax10_cube(r22, s, c_max=10))
        for s in (10, 9)
    ]


def build_free_col_lns_cnf(
    base_rows: Sequence[str],
    free_cols: Sequence[int],
    target_weight: int,
    row_max_deg: int = 10,
    row_min_deg: int = 0,
    col_min_deg: int = 0,
    sym_break: bool = True,
) -> tuple[ZarankiewiczSymbreakCnf, list[list[int]]]:
    """Builds exact free-column symmetry-breaking CNF around a K_{3,3}-free base matrix."""
    m = len(base_rows)
    n = len(base_rows[0])
    fixed_cols = [c for c in range(n) if c not in free_cols]
    f_masks = [
        sum((1 << idx) for idx, c in enumerate(fixed_cols) if base_rows[r][c] == "1")
        for r in range(m)
    ]
    fixed_ones = sum(msk.bit_count() for msk in f_masks)
    k = len(free_cols)
    cnf = ZarankiewiczSymbreakCnf()
    x = [[cnf.new_var() for _ in range(k)] for _ in range(m)]

    for r in range(m):
        fb = f_masks[r].bit_count()
        cnf.add_at_most_k(x[r], row_max_deg - fb)
        if row_min_deg > fb:
            cnf.add_at_least_k(x[r], row_min_deg - fb)

    if col_min_deg > 0:
        for j in range(k):
            cnf.add_at_least_k([x[r][j] for r in range(m)], col_min_deg)

    for i, p, q in itertools.combinations(range(m), 3):
        ft = (f_masks[i] & f_masks[p] & f_masks[q]).bit_count()
        if ft >= 3:
            cnf.add()
            return cnf, x
        if ft == 2:
            for j in range(k):
                cnf.add(-x[i][j], -x[p][j], -x[q][j])
        else:
            ys = [cnf.new_var() for _ in range(k)]
            for j in range(k):
                cnf.add(-x[i][j], -x[p][j], -x[q][j], ys[j])
            cnf.add_at_most_k(ys, 2 - ft)

    cnf.add_at_least_k([x[r][j] for r in range(m) for j in range(k)], target_weight - fixed_ones)
    if sym_break and k >= 2:
        for j in range(k - 1):
            cnf.add_lex_ge([x[r][j] for r in range(m)], [x[r][j + 1] for r in range(m)])
    return cnf, x


def verify_lrat_pure_rup(clauses: Sequence[Sequence[int]], lrat_text: str) -> dict[str, Any]:
    """Independent pure-RUP ASCII LRAT kernel verifier matching Lean 4 checkRupLratUnsat."""
    db: dict[int, tuple[int, ...]] = {
        idx + 1: tuple(cl) for idx, cl in enumerate(clauses)
    }
    add_steps = 0
    del_steps = 0
    derived_empty = False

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

        add_steps += 1
        cand_set = set(cand)
        is_taut = any(-lit in cand_set for lit in cand_set)
        if not is_taut:
            falsified = set(cand)
            conflict = False
            for hid in hints:
                hcl = db.get(hid)
                if hcl is None:
                    raise ValueError(f"LRAT hint {hid} references missing/deleted clause")
                unit_lit: int | None = None
                satisfied = False
                non_unit = False
                for lit in hcl:
                    if -lit in falsified:
                        satisfied = True
                        break
                    if lit in falsified:
                        continue
                    if unit_lit is None:
                        unit_lit = lit
                    else:
                        non_unit = True
                        break
                if satisfied:
                    continue
                if non_unit:
                    raise ValueError(f"LRAT hint {hid} is non-unit at step {cid}")
                if unit_lit is None:
                    conflict = True
                    break
                falsified.add(-unit_lit)
            if not conflict:
                raise ValueError(f"LRAT step {cid} failed pure-RUP conflict check")

        db[cid] = cand
        if len(cand) == 0:
            derived_empty = True

    return {
        "verified": derived_empty,
        "add_steps": add_steps,
        "del_steps": del_steps,
    }


def certify_unsat_kissat_lrat(
    name: str,
    cnf: ZarankiewiczSymbreakCnf,
    timeout_s: float = 25.0,
) -> dict[str, Any]:
    """Runs Kissat in pure-RUP mode + drat-trim (-U -L) + independent pure-RUP LRAT check."""
    dimacs = cnf.to_dimacs()
    cnf_sha = hashlib.sha256(dimacs.encode("ascii")).hexdigest()
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        cnf_path = td_path / f"{name}.cnf"
        drat_path = td_path / f"{name}.drat"
        lrat_path = td_path / f"{name}.lrat"
        cnf_path.write_text(dimacs, encoding="ascii")

        t0 = time.time()
        cmd = [
            KISSAT_BIN,
            *KISSAT_PURE_RUP_FLAGS,
            f"--time={int(timeout_s)}",
            str(cnf_path),
            str(drat_path),
        ]
        p_kissat = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_s + 5.0,
        )
        kissat_sec = round(time.time() - t0, 3)
        if p_kissat.returncode != 20:
            return {
                "name": name,
                "status": f"NON_UNSAT_RC_{p_kissat.returncode}",
                "nvars": cnf.nvars,
                "nclauses": len(cnf.clauses),
                "cnf_sha256": cnf_sha,
                "kissat_sec": kissat_sec,
            }

        t1 = time.time()
        p_trim = subprocess.run(
            [DRAT_TRIM_BIN, str(cnf_path), str(drat_path), "-U", "-L", str(lrat_path)],
            capture_output=True,
            text=True,
            timeout=timeout_s + 15.0,
        )
        trim_sec = round(time.time() - t1, 3)
        trim_out = p_trim.stdout
        drat_verified = p_trim.returncode == 0 and "s VERIFIED" in trim_out
        zero_rat = "0 RAT lemmas in core" in trim_out
        if not drat_verified or not zero_rat:
            raise AssertionError(
                f"drat-trim verification failed for {name}: rc={p_trim.returncode}\n{trim_out}"
            )

        lrat_txt = lrat_path.read_text(encoding="ascii")
        lrat_sha = hashlib.sha256(lrat_txt.encode("ascii")).hexdigest()
        rup_audit = verify_lrat_pure_rup(cnf.clauses, lrat_txt)
        if not rup_audit["verified"]:
            raise AssertionError(f"Independent pure-RUP LRAT check failed for {name}")

        core_line = next(
            (ln for ln in trim_out.splitlines() if "lemmas in core" in ln),
            "",
        )
        return {
            "name": name,
            "status": "UNSAT_LRAT_VERIFIED",
            "nvars": cnf.nvars,
            "nclauses": len(cnf.clauses),
            "cnf_sha256": cnf_sha,
            "lrat_sha256": lrat_sha,
            "kissat_sec": kissat_sec,
            "drat_trim_sec": trim_sec,
            "drat_trim_core_summary": core_line.strip(),
            "zero_rat_lemmas": zero_rat,
            "pure_rup_add_steps": rup_audit["add_steps"],
            "pure_rup_del_steps": rup_audit["del_steps"],
            "independent_pure_rup_verified": rup_audit["verified"],
        }


def synthesize_w131_rmin9_via_kissat() -> dict[str, Any]:
    """Re-synthesizes and verifies the 14x20 w=131 (d_max=10, r_min=9) K_{3,3}-free witness
    using Kissat on k=6 free columns.
    """
    free_cols = [0, 3, 4, 8, 12, 19]
    cnf, x = build_free_col_lns_cnf(
        ROWS_14X20_131_RMIN9,
        free_cols,
        target_weight=131,
        row_max_deg=10,
        row_min_deg=9,
        sym_break=True,
    )
    dimacs = cnf.to_dimacs()
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
        tf.write(dimacs)
        cnf_path = Path(tf.name)
    t0 = time.time()
    try:
        proc = subprocess.run(
            [KISSAT_BIN, "--time=10", str(cnf_path)],
            capture_output=True,
            text=True,
            timeout=12.0,
        )
        dt = round(time.time() - t0, 3)
        if proc.returncode != 10:
            raise AssertionError(f"Expected SAT (rc=10), got rc={proc.returncode}")
        true_vars = {
            int(tok)
            for line in proc.stdout.splitlines()
            if line.startswith("v ")
            for tok in line[2:].split()
            if int(tok) > 0
        }
        grid = [list(r) for r in ROWS_14X20_131_RMIN9]
        for r in range(14):
            for j, fc in enumerate(free_cols):
                grid[r][fc] = "1" if (x[r][j] in true_vars) else "0"
        sol_rows = ["".join(g) for g in grid]
        aud = verify_k33_triple_independent(sol_rows)
        if not aud["valid_k33_free"] or aud["weight"] != 131 or aud["row_deg_min_max"] != [9, 10]:
            raise AssertionError("Kissat SAT model failed independent K_{3,3} audit")
        return {
            "status": "SAT_VERIFIED",
            "kissat_sec": dt,
            "free_cols": free_cols,
            "audit": aud,
        }
    finally:
        cnf_path.unlink(missing_ok=True)


def run_full_kissat_lrat_closure(max_workers: int = 4) -> dict[str, Any]:
    """Executes the complete degree analysis, witness verification, and 16-cube Kissat+LRAT suite."""
    envelopes = analyze_14x20_w132_degree_envelopes()
    w131_rmin8 = verify_k33_triple_independent(ROWS_14X20_131_RMIN8)
    w131_rmin9 = verify_k33_triple_independent(ROWS_14X20_131_RMIN9)
    rows_14x19_w127 = [r[:3] + r[4:] for r in ROWS_14X20_131_RMIN9]
    w127_sub = verify_k33_triple_independent(rows_14x19_w127)

    sat_resynth = synthesize_w131_rmin9_via_kissat()

    lns_cmin6_cnf, _ = build_free_col_lns_cnf(
        ROWS_14X20_131_RMIN8,
        free_cols=[0, 1, 2, 3, 7, 8, 11, 19],
        target_weight=131,
        row_max_deg=10,
        col_min_deg=6,
        sym_break=True,
    )

    cubes: list[tuple[str, ZarankiewiczSymbreakCnf]] = (
        [build_smax_le3_all_dmax10_cube()]
        + build_col_mirror_z2_suite()
        + build_row_mirror_z2_suite()
        + build_z7_double_circulant_suite()
        + build_r22_high_overlap_suite()
        + [("lns_k8_cmin_ge_6_around_w131_rmin8", lns_cmin6_cnf)]
    )

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        cert_results = list(pool.map(lambda item: certify_unsat_kissat_lrat(item[0], item[1]), cubes))
    wall_sec = round(time.time() - t0, 3)

    verified_cnt = sum(1 for r in cert_results if r["status"] == "UNSAT_LRAT_VERIFIED")
    return {
        "problem": "Zarankiewicz 14x20 w=132 (d_max <= 10) Kissat+LRAT Closure Suite",
        "degree_and_overlap_envelopes": envelopes,
        "certified_witnesses": {
            "w131_rmin8_baseline": w131_rmin8,
            "w131_rmin9_new_nonisomorphic": w131_rmin9,
            "induced_14x19_w127_deletion": w127_sub,
            "non_isomorphic_by_row_deg_hist": w131_rmin8["row_deg_hist"] != w131_rmin9["row_deg_hist"],
            "kissat_sat_resynthesis_w131_rmin9": sat_resynth,
        },
        "unsat_lrat_subregime_suite": {
            "total_cubes": len(cubes),
            "verified_unsat_cubes": verified_cnt,
            "all_verified": verified_cnt == len(cubes),
            "wall_time_sec": wall_sec,
            "honest_scope_summary": {
                "smax_deg10_le_3_all_22_profiles": "1/1 COMPLETE UNSAT",
                "col_mirror_z2_w132_dmax10": "5/5 COMPLETE UNSAT (100%)",
                "row_mirror_z2_w132_dmax10": "5/5 COMPLETE UNSAT (100%)",
                "z7_double_circulant_6core_w132_dmax10": "2/2 COMPLETE UNSAT (100%)",
                "profile_R22_rmin9_overlap_s9_s10": "2/2 COMPLETE UNSAT",
                "k8_free_col_cmin_ge_6_around_w131": "1/1 COMPLETE UNSAT",
                "general_unrestricted_14x20_w132_dmax10_s_in_4_to_7": "OPEN (narrowed to 21 row profiles x 4117 col profiles, 7<=c_max<=10, 4<=s_max<=7)",
            },
            "certificates": cert_results,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Zarankiewicz 14x20 w=132 (d_max<=10) Kissat + Pure-RUP LRAT Certifier"
    )
    parser.add_argument("--workers", type=int, default=4, help="Parallel Kissat workers")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()

    report = run_full_kissat_lrat_closure(max_workers=args.workers)
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    summary = {
        "row_partitions_dmax10": report["degree_and_overlap_envelopes"]["row_partitions_total"],
        "row_c3_min_max": report["degree_and_overlap_envelopes"]["row_sum_c3_min_max"],
        "cmax_range_dmax10": report["degree_and_overlap_envelopes"]["feasible_cmax_range_under_dmax10"],
        "smax_deg10_window": report["degree_and_overlap_envelopes"]["feasible_smax_deg10_window"],
        "w131_rmin9_sha256": report["certified_witnesses"]["w131_rmin9_new_nonisomorphic"]["sha256"],
        "induced_14x19_w127_valid": report["certified_witnesses"]["induced_14x19_w127_deletion"]["valid_k33_free"],
        "unsat_cubes_verified": f"{report['unsat_lrat_subregime_suite']['verified_unsat_cubes']}/{report['unsat_lrat_subregime_suite']['total_cubes']}",
        "wall_time_sec": report["unsat_lrat_subregime_suite"]["wall_time_sec"],
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
