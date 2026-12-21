#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate exact pure-integer Farkas (4-col/5-col descending-subgroup orbit-peeling MBF,
elementary Pair-Degree-24 Venn-MIR) and Pure-RUP LRAT (RAT = 0, derived_empty = True)
closure certificates for Zarankiewicz z(14, 20; 3, 3) at w = 134 on c_max = 7:

  1. Primary Closure (n_7 = 18, 3 profiles: 7:18,6:1,2:1, 7:18,5:1,3:1, 7:18,4:2):
     - Reproduces exact-integer 2-col MBF Farkas narrowing (7,7) in {2,3,4} (15 Farkas certs)
       and FLEX-202612120344-AAB9A6 3-col MBF baseline (20/60 killed, 40/60 remaining:
       10 + 15 + 15).
     - Certifies ALL 20/20 valid (7,7,7) 3-col orbits (hence all 40/40 remaining
       (profile, ORB3) pairs) infeasible at need_c7 = 15 on the pure weight-7 submatrix
       via 3-col MBF (5/20), 4-col iterated equivariant MBF (11/20), and sequential
       4-col/5-col orbit-peeling MBF + Pure-RUP LRAT (4/20: idx in {5, 7, 16, 18}),
       establishing the universal 14x18 (7,7) in {2,3,4} weight-7 impossibility theorem
       and c_max = 7 => n_7 <= 17 in Chain B (1,821 -> 1,824 / 1,857).
  2. Elementary Pair-Degree-24 Venn-MIR Extension (n_7 = 17, 3 profiles:
     7:17,6:2,3:1, 7:17,6:1,5:1,4:1, 7:17,5:3):
     - Without any external Z19 table (using only triple capacities <= 2 and elementary
       pair-degree sum_{|c_j| ni r1,r2} (|c_j| - 2) <= 2*(14 - 2) = 24 + integer MIR),
       produces exact pure-integer 2-col fixed-point Farkas certificates closing all 3
       n_7 = 17 profiles, advancing Chain B to 1,827 / 1,857 (98.38%, open c_max=7: 10 -> 4).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: ZAR14X20-W134-CMAX7-N7EQ18-4COL-LRAT-20261219 | Zero ast.Assert | Zero ASCII-36
"""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import math
import multiprocessing as _mp
import os
import subprocess
import sys
import tempfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np
import scipy.sparse as sp
from pysat.solvers import Cadical195
from scipy.optimize import linprog

R_ROWS = 14
C_COLS = 20
W_TOTAL = 134

TRIPLES_L = [
    (1 << a) | (1 << b) | (1 << c)
    for a, b, c in itertools.combinations(range(R_ROWS), 3)
]
TRIPLES = np.array(TRIPLES_L, dtype=np.int32)
ALL_MASKS_L = {
    w: [sum(1 << r for r in comb) for comb in itertools.combinations(range(R_ROWS), w)]
    for w in range(1, 9)
}
ALL_MASKS_NP = {w: np.array(ms, dtype=np.int32) for w, ms in ALL_MASKS_L.items()}
COMB = [[math.comb(n, k) for k in range(4)] for n in range(15)]

N7EQ18_PROFILES = [
    ("7:18,6:1,2:1", {7: 18, 6: 1, 2: 1}),
    ("7:18,5:1,3:1", {7: 18, 5: 1, 3: 1}),
    ("7:18,4:2", {7: 18, 4: 2}),
]

N7EQ17_PROFILES = [
    ("7:17,6:2,3:1", {7: 17, 6: 2, 3: 1}),
    ("7:17,6:1,5:1,4:1", {7: 17, 6: 1, 5: 1, 4: 1}),
    ("7:17,5:3", {7: 17, 5: 3}),
]

REMAINING4_CMAX7 = [
    "7:16,6:3,4:1",
    "7:16,6:2,5:2",
    "7:15,6:4,5:1",
    "7:14,6:6",
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def enum_3col_orbits(c1: int, c2: int, c3: int) -> list[tuple[int, ...]]:
    orbits = []
    for s7 in range(3):
        for s6 in range(0, min(c1, c2) - s7 + 1):
            for s5 in range(0, min(c1, c3) - s7 + 1):
                s4 = c1 - s7 - s6 - s5
                if s4 < 0:
                    continue
                for s3 in range(0, min(c2, c3) - s7 + 1):
                    s2 = c2 - s7 - s6 - s3
                    if s2 < 0:
                        continue
                    s1 = c3 - s7 - s5 - s3
                    if s1 < 0:
                        continue
                    s0 = R_ROWS - (s7 + s6 + s5 + s4 + s3 + s2 + s1)
                    if s0 < 0:
                        continue
                    if c1 == c2 and s5 < s3:
                        continue
                    if c2 == c3 and s6 < s5:
                        continue
                    orbits.append((s0, s1, s2, s3, s4, s5, s6, s7))
    return orbits


def cols_from_3col(s3: tuple[int, ...]) -> list[int]:
    cols = [0, 0, 0]
    r = 0
    for b, cnt in enumerate(s3):
        for _ in range(cnt):
            for j in range(3):
                if (b >> (2 - j)) & 1:
                    cols[j] |= 1 << r
            r += 1
    require(r == R_ROWS, "Invalid 3-col row sum")
    return cols


def gk_orbits(fixed_cols: list[int], pool: list[int]) -> dict[tuple, list[int]]:
    k = len(fixed_cols)
    if k == 3:
        sigs = [sum(((fixed_cols[j] >> r) & 1) << (2 - j) for j in range(3)) for r in range(R_ROWS)]
        box_sizes = [0] * 8
        for s in sigs:
            box_sizes[s] += 1
        valid_perms = []
        for perm in itertools.permutations(range(3)):
            ok = True
            for b in range(8):
                b0 = (b >> (2 - perm[0])) & 1
                b1 = (b >> (2 - perm[1])) & 1
                b2 = (b >> (2 - perm[2])) & 1
                nb = (b0 << 2) | (b1 << 1) | b2
                if box_sizes[nb] != box_sizes[b]:
                    ok = False
                    break
            if ok:
                valid_perms.append(perm)
        orbs: dict[tuple, list[int]] = {}
        for m in pool:
            best = None
            for perm in valid_perms:
                cnt = [0] * 16
                for r in range(R_ROWS):
                    s = sigs[r]
                    b0 = (s >> (2 - perm[0])) & 1
                    b1 = (s >> (2 - perm[1])) & 1
                    b2 = (s >> (2 - perm[2])) & 1
                    ns = (b0 << 3) | (b1 << 2) | (b2 << 1) | ((m >> r) & 1)
                    cnt[ns] += 1
                t = tuple(cnt)
                if best is None or t > best:
                    best = t
            orbs.setdefault(best, []).append(m)
        return {sig: sorted(ms) for sig, ms in orbs.items()}
    else:
        sigs = [sum(((fixed_cols[j] >> r) & 1) << j for j in range(k)) for r in range(R_ROWS)]
        orbs = {}
        for m in pool:
            key = tuple(sorted(((sigs[r] << 1) | ((m >> r) & 1)) for r in range(R_ROWS)))
            orbs.setdefault(key, []).append(m)
        return {sig: sorted(ms) for sig, ms in orbs.items()}


def filter_compat_c7(fixed_cols: list[int], pool: list[int]) -> list[int]:
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES_L]
    if max(cf) >= 3:
        return []
    bt = [TRIPLES_L[i] for i, v in enumerate(cf) if v >= 2]
    out = []
    for m in pool:
        if m in fixed_cols:
            continue
        if not all((m & c).bit_count() in (2, 3, 4) for c in fixed_cols):
            continue
        if any((m & t) == t for t in bt):
            continue
        out.append(m)
    return out


def extract_c7_single_lp_farkas(fixed_cols: list[int], need_c7: int, pool: list[int]) -> dict | None:
    """Fast single-LP bounded max-sum extractor for pure weight-7 submatrix systems:
    solves max 1^T x s.t. A x <= b, 0 <= x <= 1 (364 rows, zero equality rows, zero dense columns)."""
    fc = np.array(fixed_cols, dtype=np.int32)
    cf_np = np.sum((fc[None, :] & TRIPLES[:, None]) == TRIPLES[:, None], axis=1)
    cf = [int(v) for v in cf_np]
    if int(cf_np.max()) >= 3:
        return {"kind": "TRIVIAL", "reason": "FIXED_TRIPLE_GE3"}
    if len(pool) < need_c7:
        return {"kind": "TRIVIAL", "reason": "POOL_LT_W7"}
    bad_t = TRIPLES[cf_np >= 2]
    ms = np.array(sorted(pool), dtype=np.int32)
    keep = np.ones(len(ms), dtype=bool)
    if len(bad_t) > 0:
        keep &= ~np.any((ms[:, None] & bad_t[None, :]) == bad_t[None, :], axis=1)
    for c in fixed_cols:
        x = ms & c
        pop = np.unpackbits(x.view(np.uint8).reshape(-1, 4), axis=1).sum(axis=1)
        keep &= np.isin(pop, [2, 3, 4])
    ok = ms[keep]
    n_var = len(ok)
    if n_var < need_c7:
        return {"kind": "TRIVIAL", "reason": "POOL_LT_W7"}

    act_t_idx = [i for i, v in enumerate(cf) if v <= 1]
    act_t = TRIPLES[act_t_idx]
    act_cap_int = np.array([2 - cf[i] for i in act_t_idx], dtype=np.int64)
    blk_int = ((act_t[:, None] & ok[None, :]) == act_t[:, None]).astype(np.int64)
    A_ub = sp.csc_matrix(blk_int.astype(np.float64))

    res = linprog(
        -np.ones(n_var, dtype=np.float64),
        A_ub=A_ub,
        b_ub=act_cap_int.astype(np.float64),
        bounds=(0.0, 1.0),
        method="highs",
    )
    max_sum = -float(res.fun)
    if res.status != 0 or max_sum >= need_c7 - 1e-7:
        return None

    y_ub_f = -res.ineqlin.marginals
    for scale in (100, 1000, 10000, 100000, 1000000, 10000000, 10**9):
        y_ub_i = np.maximum(0, np.rint(scale * y_ub_f).astype(np.int64))
        y_eq_i = -scale
        rhs = int(np.dot(act_cap_int, y_ub_i)) + need_c7 * y_eq_i
        rc = y_eq_i + (y_ub_i @ blk_int)
        neg = rc[rc < 0]
        if len(neg) > 0:
            rhs += int((-neg).sum())
        if rhs < 0:
            nz_vals = [int(v) for v in y_ub_i if v > 0] + [abs(y_eq_i)]
            gd = math.gcd(*nz_vals)
            if gd > 1:
                y_ub_i = y_ub_i // gd
                y_eq_i = y_eq_i // gd
            nz = np.nonzero(y_ub_i > 0)[0]
            return {
                "kind": "FARKAS",
                "y_ub": [[int(act_t_idx[int(k)]), int(y_ub_i[int(k)])] for k in nz],
                "y_eq": {"7": int(y_eq_i)},
            }
    raise RuntimeError("Failed to rationalize single-LP c7 Farkas dual")


def extract_mbf_farkas_cert(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]] | None,
    allowed_c7: list[int] | None = None,
) -> dict | None:
    """Multi-weight MBF Farkas extractor: fast sparse feasibility precheck rp0, slack LP only on infeasible."""
    fc = np.array(fixed_cols, dtype=np.int32)
    cf_np = np.sum((fc[None, :] & TRIPLES[:, None]) == TRIPLES[:, None], axis=1)
    cf = [int(v) for v in cf_np]
    if int(cf_np.max()) >= 3:
        return {"kind": "TRIVIAL", "reason": "FIXED_TRIPLE_GE3"}
    bad_t = TRIPLES[cf_np >= 2]
    rem_w = sorted(w for w, cnt in rem_dict.items() if cnt > 0)
    by_w = {}
    for w in rem_w:
        ms = (
            np.array(sorted(allowed_c7), dtype=np.int32)
            if (w == 7 and allowed_c7 is not None)
            else ALL_MASKS_NP[w]
        )
        if len(ms) < rem_dict[w]:
            return {"kind": "TRIVIAL", "reason": f"POOL_LT_W{w}"}
        keep = np.ones(len(ms), dtype=bool)
        if len(bad_t) > 0:
            keep &= ~np.any((ms[:, None] & bad_t[None, :]) == bad_t[None, :], axis=1)
        if ap_eff is not None:
            for c in fixed_cols:
                wc = int(c).bit_count()
                k1, k2 = (w, wc) if w <= wc else (wc, w)
                key = f"{k1}_{k2}"
                if key in ap_eff:
                    x = ms & c
                    pop = np.unpackbits(x.view(np.uint8).reshape(-1, 4), axis=1).sum(axis=1)
                    keep &= np.isin(pop, ap_eff[key])
        ok = ms[keep]
        if len(ok) < rem_dict[w]:
            return {"kind": "TRIVIAL", "reason": f"POOL_LT_W{w}"}
        by_w[w] = ok

    act_t_idx = [i for i, v in enumerate(cf) if v <= 1]
    act_t = TRIPLES[act_t_idx]
    act_cap_int = np.array([2 - cf[i] for i in act_t_idx], dtype=np.int64)
    act_cap = act_cap_int.astype(np.float64)

    inc_blocks_int, inc_blocks, w_counts, ubs_list, w_ubs_int = [], [], [], [], []
    for w in rem_w:
        ms_arr = by_w[w]
        blk_b = (act_t[:, None] & ms_arr[None, :]) == act_t[:, None]
        inc_blocks_int.append(blk_b.astype(np.int64))
        inc_blocks.append(blk_b.astype(np.float64))
        w_counts.append(len(ms_arr))
        ub_i = 1 if (ap_eff is not None and f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        w_ubs_int.append(ub_i)
        ubs_list.extend([float(ub_i)] * len(ms_arr))

    A_ub_x = sp.csc_matrix(np.hstack(inc_blocks))
    n_var = A_ub_x.shape[1]
    n_ub = A_ub_x.shape[0]
    A_eq_x = np.zeros((len(rem_w), n_var), dtype=np.float64)
    pos = 0
    for i, k in enumerate(w_counts):
        A_eq_x[i, pos : pos + k] = 1.0
        pos += k
    b_eq = np.array([rem_dict[w] for w in rem_w], dtype=np.float64)
    bds0 = [(0.0, u) for u in ubs_list]

    rp0 = linprog(
        np.zeros(n_var, dtype=np.float64),
        A_ub=A_ub_x,
        b_ub=act_cap,
        A_eq=sp.csc_matrix(A_eq_x),
        b_eq=b_eq,
        bounds=bds0,
        method="highs",
    )
    if rp0.status != 2:
        return None

    c_obj = np.zeros(n_var + 1, dtype=np.float64)
    c_obj[-1] = 1.0
    A_ub = sp.hstack([A_ub_x, sp.csc_matrix(-np.ones((n_ub, 1), dtype=np.float64))], format="csc")
    A_eq = sp.hstack([sp.csc_matrix(A_eq_x), sp.csc_matrix((len(rem_w), 1), dtype=np.float64)], format="csc")
    bds = bds0 + [(0.0, None)]

    res = linprog(c_obj, A_ub=A_ub, b_ub=act_cap, A_eq=A_eq, b_eq=b_eq, bounds=bds, method="highs")
    if res.status != 0 or res.fun <= 1e-8:
        return None

    y_ub_f = -res.ineqlin.marginals
    y_eq_f = -res.eqlin.marginals

    for scale in (100, 1000, 10000, 100000, 1000000, 10000000, 10**9):
        y_ub_i = np.maximum(0, np.rint(scale * y_ub_f).astype(np.int64))
        y_eq_i = [int(round(scale * float(y_eq_f[i]))) for i in range(len(rem_w))]
        rhs = int(np.dot(act_cap_int, y_ub_i))
        for i, w in enumerate(rem_w):
            rhs += rem_dict[w] * y_eq_i[i]
        for i, blk in enumerate(inc_blocks_int):
            rc = y_eq_i[i] + (y_ub_i @ blk)
            neg = rc[rc < 0]
            if len(neg) > 0:
                rhs += w_ubs_int[i] * int((-neg).sum())
        if rhs < 0:
            nz_vals = [int(v) for v in y_ub_i if v > 0] + [abs(v) for v in y_eq_i if v != 0]
            g_div = math.gcd(*nz_vals) if nz_vals else 1
            if g_div > 1:
                y_ub_i = y_ub_i // g_div
                y_eq_i = [v // g_div for v in y_eq_i]
            nz = np.nonzero(y_ub_i > 0)[0]
            y_ub_sparse = [[int(act_t_idx[int(k_idx)]), int(y_ub_i[int(k_idx)])] for k_idx in nz]
            y_eq_dict = {str(rem_w[i]): int(y_eq_i[i]) for i in range(len(rem_w))}
            return {"kind": "FARKAS", "y_ub": y_ub_sparse, "y_eq": y_eq_dict}
    raise RuntimeError("Failed to rationalize exact MBF Farkas dual")


def build_c7_cnf(fixed_cols: list[int], need_c7: int, pool: list[int]):
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES_L]
    bad_t = [TRIPLES_L[i] for i, v in enumerate(cf) if v >= 2]
    cands = []
    nv = 0
    for m in sorted(pool):
        if m in fixed_cols:
            continue
        if not all((m & c).bit_count() in (2, 3, 4) for c in fixed_cols):
            continue
        if any((m & t) == t for t in bad_t):
            continue
        nv += 1
        cands.append((m, nv))
    base_vars = nv
    clauses: list[list[int]] = []

    def new_v() -> int:
        nonlocal nv
        nv += 1
        return nv

    lits = [v for _, v in cands]
    n = len(lits)
    if need_c7 > n:
        clauses.append([])
    else:
        s = [[new_v() for _ in range(need_c7)] for _ in range(n)]
        clauses.append([lits[0], -s[0][0]])
        for j in range(1, need_c7):
            clauses.append([-s[0][j]])
        for i in range(1, n):
            clauses.append([lits[i], s[i - 1][0], -s[i][0]])
            for j in range(1, need_c7):
                clauses.append([s[i - 1][j], lits[i], -s[i][j]])
                clauses.append([s[i - 1][j], s[i - 1][j - 1], -s[i][j]])
        clauses.append([s[n - 1][need_c7 - 1]])

    for i in range(n):
        m1, u1 = cands[i]
        for j in range(i + 1, n):
            m2, u2 = cands[j]
            if (m1 & m2).bit_count() not in (2, 3, 4):
                clauses.append([-u1, -u2])

    for ti, t in enumerate(TRIPLES_L):
        if cf[ti] >= 2:
            continue
        hits = [v for m, v in cands if (m & t) == t]
        if cf[ti] == 1:
            for a in range(len(hits)):
                for b in range(a + 1, len(hits)):
                    clauses.append([-hits[a], -hits[b]])
        elif len(hits) >= 3:
            s1 = [new_v() for _ in range(len(hits))]
            s2 = [new_v() for _ in range(len(hits))]
            clauses.append([-hits[0], s1[0]])
            for i in range(1, len(hits)):
                clauses.append([-hits[i], s1[i]])
                clauses.append([-s1[i - 1], s1[i]])
                clauses.append([-hits[i], -s1[i - 1], s2[i]])
                clauses.append([-s2[i - 1], s2[i]])
                clauses.append([-hits[i], -s2[i - 1]])
    return base_vars, nv, clauses


def try_pure_rup_lrat_c7(
    fixed_cols: list[int],
    need_c7: int,
    pool: list[int],
    drat2lrat_bin: str,
    budget_conf: int = 35000,
) -> dict | None:
    base_vars, nv, clauses = build_c7_cnf(fixed_cols, need_c7, pool)
    with Cadical195(bootstrap_with=clauses, with_proof=True) as slv:
        slv.conf_budget(budget_conf)
        res = slv.solve_limited()
        if res is None:
            return None
        require(res is False, f"Unexpected SAT at fixed_cols={fixed_cols} need_c7={need_c7}")
        drat_lines = slv.get_proof()

    with tempfile.TemporaryDirectory() as td:
        cnf_p = Path(td) / "inst.cnf"
        drat_p = Path(td) / "inst.drat"
        lrat_p = Path(td) / "inst.lrat"
        with cnf_p.open("w", encoding="utf-8") as f:
            f.write(f"p cnf {nv} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        with drat_p.open("w", encoding="utf-8") as f:
            for ln in drat_lines:
                f.write(ln + "\n")
        r = subprocess.run([drat2lrat_bin, str(cnf_p), str(drat_p), str(lrat_p)], capture_output=True)
        require(r.returncode == 0 and lrat_p.exists(), f"drat2lrat failed rc={r.returncode}")
        lrat_txt = lrat_p.read_text(encoding="utf-8")

    add_cnt = 0
    for line in lrat_txt.splitlines():
        toks = line.split()
        if not toks or toks[1] == "d":
            continue
        add_cnt += 1
        z1 = toks.index("0", 1)
        hints = [int(x) for x in toks[z1 + 1 : -1]]
        require(all(h > 0 for h in hints), "RAT negative hint detected in Pure-RUP LRAT")
    return {
        "kind": "LRAT_C7",
        "need_c7": int(need_c7),
        "base_vars": int(base_vars),
        "nvars": int(nv),
        "nclauses": len(clauses),
        "add_steps": int(add_cnt),
        "lrat_txt": lrat_txt,
    }


def certify_c7_node(
    fixed_cols: list[int],
    pool: list[int],
    need_c7: int,
    drat2lrat_bin: str,
) -> dict:
    pool = sorted(pool)
    c_direct = extract_c7_single_lp_farkas(fixed_cols, need_c7, pool)
    if c_direct is not None:
        return {
            "need_c7": need_c7,
            "pool_in": len(pool),
            "sieve_rounds": [],
            "closure": c_direct,
        }

    sieve_rounds = []
    max_rounds = 6 if len(fixed_cols) == 3 else 3
    cur_pool = list(pool)
    closed_cert = None
    for _ in range(max_rounds):
        orbs = gk_orbits(fixed_cols, cur_pool)
        kills = []
        nxt_pool = []
        for _, ms in sorted(orbs.items(), key=lambda kv: kv[1][0]):
            rep = ms[0]
            p_sub = filter_compat_c7(fixed_cols + [rep], cur_pool)
            c_sub = extract_c7_single_lp_farkas(fixed_cols + [rep], need_c7 - 1, p_sub)
            if c_sub is not None:
                kills.append({"rep": int(rep), "orb_size": len(ms), "cert": c_sub})
            else:
                nxt_pool.extend(ms)
        nxt_pool.sort()
        if len(kills) > 0:
            sieve_rounds.append(
                {
                    "pool_in": len(cur_pool),
                    "pool_out": len(nxt_pool),
                    "total_orbits": len(orbs),
                    "kills": kills,
                }
            )
        cur_pool = nxt_pool
        c_after = extract_c7_single_lp_farkas(fixed_cols, need_c7, cur_pool)
        if c_after is not None:
            closed_cert = c_after
            break
        if len(kills) == 0:
            break

    if closed_cert is not None:
        return {
            "need_c7": need_c7,
            "pool_in": len(pool),
            "sieve_rounds": sieve_rounds,
            "closure": closed_cert,
        }

    if len(cur_pool) <= 220:
        lrat_cert = try_pure_rup_lrat_c7(fixed_cols, need_c7, cur_pool, drat2lrat_bin, budget_conf=35000)
        if lrat_cert is not None:
            return {
                "need_c7": need_c7,
                "pool_in": len(pool),
                "sieve_rounds": sieve_rounds,
                "closure": lrat_cert,
            }

    orbs = gk_orbits(fixed_cols, cur_pool)
    surv_orbs = sorted(orbs.values(), key=lambda ms: (-len(ms), ms[0]))
    rem_pool = list(cur_pool)
    peel_steps = []
    tail_cert = None
    for ms in surv_orbs:
        c_rem = extract_c7_single_lp_farkas(fixed_cols, need_c7, rem_pool)
        if c_rem is not None:
            tail_cert = c_rem
            break
        rep = ms[0]
        p_child = filter_compat_c7(fixed_cols + [rep], rem_pool)
        child_node = certify_c7_node(fixed_cols + [rep], p_child, need_c7 - 1, drat2lrat_bin)
        peel_steps.append(
            {
                "rep": int(rep),
                "orb_size": len(ms),
                "rem_pool_before": len(rem_pool),
                "child_pool_in": len(p_child),
                "child": child_node,
            }
        )
        ms_set = set(ms)
        rem_pool = [m for m in rem_pool if m not in ms_set]

    if tail_cert is None:
        tail_cert = extract_c7_single_lp_farkas(fixed_cols, need_c7, rem_pool)
        require(tail_cert is not None, "Expected residual pool after full peel to be trivially < need_c7")

    return {
        "need_c7": need_c7,
        "pool_in": len(pool),
        "sieve_rounds": sieve_rounds,
        "closure": {
            "kind": "ORBIT_PEEL",
            "steps": peel_steps,
            "rem_pool_after": len(rem_pool),
            "tail_cert": tail_cert,
        },
    }


def _baseline_job(args):
    fixed_cols, rem_dict, ap_eff = args
    return extract_mbf_farkas_cert(fixed_cols, rem_dict, ap_eff)


def _orb3_worker(args):
    idx, s3, cols3, drat2lrat_bin = args
    t0 = time.time()
    init_pool = filter_compat_c7(cols3, ALL_MASKS_L[7])
    tree = certify_c7_node(cols3, init_pool, 15, drat2lrat_bin)
    dt = round(time.time() - t0, 3)
    print(f"  [orb777 idx={idx:2d}] closed in {dt:.2f}s", flush=True)
    return idx, {
        "orb3_idx": idx,
        "s3": list(s3),
        "cols3": cols3,
        "init_c7_pool": len(init_pool),
        "elapsed_s": dt,
        "tree": tree,
    }


def mir_int(u: int, a: int, v: int) -> int:
    q, r = divmod(v, u)
    return q * (u - a) + (r - a if r > a else 0)


def build_2col_pair24_mir(s2: tuple[int, int, int, int], rem_c: Counter, cs2: tuple[int, int], ap: dict[str, list[int]]):
    nz = [b for b in range(4) if s2[b] > 0]
    knz = len(nz)
    ws = sorted(rem_c.keys())
    mw = max(ws)
    pm = [tuple(idx for idx, b in enumerate(nz) if ((b >> 1) & 1) and (b & 1))]
    col_idxs = [[idx for idx, b in enumerate(nz) if (b >> (1 - i)) & 1] for i in range(2)]
    caps = [s2[b] for b in nz]
    vbw: dict[int, list[tuple[int, ...]]] = {w: [] for w in ws}
    vec = [0] * knz
    psums = [0]
    b2p = [[] for _ in range(knz)]
    for idx in pm[0]:
        b2p[idx].append(0)

    def dfs(idx: int, cw: int) -> None:
        if idx == knz:
            if cw in vbw:
                for bi in range(2):
                    ov = sum(vec[i] for i in col_idxs[bi])
                    k1, k2 = (cw, cs2[bi]) if cw <= cs2[bi] else (cs2[bi], cw)
                    kstr = f"{k1}_{k2}"
                    if kstr in ap and ov not in ap[kstr]:
                        return
                vbw[cw].append(tuple(vec))
            return
        if cw + sum(caps[idx:]) < ws[0]:
            return
        ub = min(caps[idx], mw - cw)
        for pi in b2p[idx]:
            if 2 - psums[pi] < ub:
                ub = 2 - psums[pi]
        for v in range(ub + 1):
            vec[idx] = v
            for pi in b2p[idx]:
                psums[pi] += v
            dfs(idx + 1, cw + v)
            for pi in b2p[idx]:
                psums[pi] -= v

    dfs(0, 0)
    for w in ws:
        if not vbw[w]:
            return None, w
    ac, cwi, degs = [], [], []
    for wi, w in enumerate(ws):
        for a in vbw[w]:
            ac.append(a)
            cwi.append(wi)
            degs.append(w)
    Ac = np.array(ac, dtype=np.int64)
    nv = len(ac)
    deg_m2 = np.array([max(0, d - 2) for d in degs], dtype=np.int64)
    Cv = np.zeros((nv, knz, 4), dtype=np.int64)
    Cv[:, :, 0] = 1
    Cv[:, :, 1] = Ac
    Cv[:, :, 2] = Ac * (Ac - 1) // 2
    Cv[:, :, 3] = Ac * (Ac - 1) * (Ac - 2) // 6
    ubr, bub = [], []
    for c3 in itertools.combinations_with_replacement(range(knz), 3):
        br = [nz[i] for i in c3]
        cov = sum(1 for bi in range(2) if all(((b >> (1 - bi)) & 1) for b in br))
        if 2 - cov <= 0:
            continue
        cap = 2 - cov
        ok = True
        ct = Counter(c3)
        for pi, k in ct.items():
            if caps[pi] < k:
                ok = False
                break
            cap *= COMB[caps[pi]][k]
        if not ok:
            continue
        pr = np.ones(nv, dtype=np.int64)
        for pi, k in ct.items():
            pr *= Cv[:, pi, k]
        if np.any(pr):
            ubr.append(pr)
            bub.append(cap)
    pacts = []
    for ia in range(knz):
        if caps[ia] >= 2:
            pacts.append(((ia, 2),))
        for ib in range(ia + 1, knz):
            pacts.append(((ia, 1), (ib, 1)))
    for act in pacts:
        npairs = COMB[caps[act[0][0]]][2] if len(act) == 1 else caps[act[0][0]] * caps[act[1][0]]
        used = sum(cs2[bi] - 2 for bi in range(2) if all((nz[i] >> (1 - bi)) & 1 for i, _ in act))
        scap = 24 - used
        wcol = Cv[:, act[0][0], 2] if len(act) == 1 else Ac[:, act[0][0]] * Ac[:, act[1][0]]
        row_pb = wcol * deg_m2
        if np.any(row_pb) or scap < 0:
            ubr.append(row_pb)
            bub.append(npairs * scap)
        if scap >= 0:
            for um in (2, 3, 4, 5, 6):
                al = scap % um
                if al != 0:
                    mir_dm = np.array([mir_int(um, al, int(dm)) for dm in deg_m2], dtype=np.int64)
                    row_pm = wcol * mir_dm
                    if np.any(row_pm):
                        ubr.append(row_pm)
                        bub.append(npairs * (scap // um) * (um - al))
    Aub = np.array(ubr, dtype=np.int64) if ubr else np.zeros((0, nv), dtype=np.int64)
    bub_a = np.array(bub, dtype=np.int64)
    Aeq = np.zeros((len(ws), nv), dtype=np.int64)
    Aeq[cwi, np.arange(nv)] = 1
    beq_a = np.array([rem_c[w] for w in ws], dtype=np.int64)
    return (Aub, bub_a, Aeq, beq_a), None


def extract_venn_farkas(A_ub: np.ndarray, b_ub: np.ndarray, A_eq: np.ndarray, b_eq: np.ndarray) -> dict | None:
    m_ub, n_var = A_ub.shape
    m_eq = A_eq.shape[0]
    rp = linprog(np.zeros(n_var), A_ub=A_ub.astype(float), b_ub=b_ub.astype(float), A_eq=A_eq.astype(float), b_eq=b_eq.astype(float), bounds=(0, None), method="highs")
    if rp.status != 2:
        return None
    c_d = np.concatenate([b_ub.astype(float), b_eq.astype(float)])
    A_d = np.hstack([-A_ub.T.astype(float), -A_eq.T.astype(float)])
    bds_d = [(0.0, 1.0)] * m_ub + [(-1.0, 1.0)] * m_eq
    rd = None
    for eps in (1e-6, 1e-8, 0.0):
        cand = linprog(c_d, A_ub=A_d, b_ub=np.full(n_var, -eps), bounds=bds_d, method="highs")
        if cand.status == 0 and cand.fun < -1e-11:
            rd = cand
            break
    require(rd is not None, "Dual extraction failed on infeasible Venn-MIR LP")
    y_raw = rd.x
    for max_den in (1000, 100000, 10000000):
        fracs = [
            Fraction(0) if (i < m_ub and val < 1e-11) or abs(val) < 1e-11
            else Fraction(float(val)).limit_denominator(max_den)
            for i, val in enumerate(y_raw)
        ]
        lcm = 1
        for f in fracs:
            lcm = math.lcm(lcm, f.denominator)
        yi = [int(f * lcm) for f in fracs]
        yu = [max(0, v) for v in yi[:m_ub]]
        ye = yi[m_ub:]
        lhs = [sum(ye[k] * int(A_eq[k, j]) for k in range(m_eq)) + sum(yu[i] * int(A_ub[i, j]) for i in range(m_ub) if yu[i] > 0) for j in range(n_var)]
        if any(x < 0 for x in lhs):
            for k in range(m_eq):
                cols_k = [j for j in range(n_var) if A_eq[k, j] == 1]
                mn = min((lhs[j] for j in cols_k), default=0)
                if mn < 0:
                    ye[k] += -mn
            lhs = [sum(ye[k] * int(A_eq[k, j]) for k in range(m_eq)) + sum(yu[i] * int(A_ub[i, j]) for i in range(m_ub) if yu[i] > 0) for j in range(n_var)]
        rhs = sum(yu[i] * int(b_ub[i]) for i in range(m_ub)) + sum(ye[k] * int(b_eq[k]) for k in range(m_eq))
        if rhs < 0 and all(x >= 0 for x in lhs):
            nz_vals = [v for v in yu if v > 0] + [abs(v) for v in ye if v != 0]
            g_div = math.gcd(*nz_vals) if nz_vals else 1
            if g_div > 1:
                yu = [v // g_div for v in yu]
                ye = [v // g_div for v in ye]
                rhs //= g_div
            return {
                "y_ub_nz": [[i, v] for i, v in enumerate(yu) if v > 0],
                "y_eq": ye,
                "rhs": int(rhs),
            }
    raise RuntimeError("Failed to rationalize exact Venn-MIR Farkas vector")


def certify_n7eq17_profiles() -> list[dict]:
    out = []
    for pstr, pc in N7EQ17_PROFILES:
        ws = sorted(pc.keys())
        ap = {
            f"{w1}_{w2}": list(range(max(0, w1 + w2 - 14), min(w1, w2) + 1))
            for i, w1 in enumerate(ws)
            for w2 in ws[i:]
            if not (w1 == w2 and pc[w1] < 2)
        }
        steps = []
        emptied_pair = None
        changed = True
        while changed and emptied_pair is None:
            changed = False
            for kstr in sorted(ap.keys()):
                w1, w2 = (int(x) for x in kstr.split("_"))
                rem2 = Counter(pc)
                rem2[w1] -= 1
                rem2[w2] -= 1
                rem2 = Counter({k: v for k, v in rem2.items() if v > 0})
                for ov in list(ap[kstr]):
                    s2 = (14 - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
                    pk2, ew2 = build_2col_pair24_mir(s2, rem2, (w1, w2), ap)
                    if ew2 is not None:
                        steps.append({"pair": kstr, "ov": int(ov), "kind": "EMPTY", "empty_weight": int(ew2)})
                        ap[kstr].remove(ov)
                        changed = True
                    else:
                        fc2 = extract_venn_farkas(pk2[0], pk2[1], pk2[2], pk2[3])
                        if fc2 is not None:
                            steps.append({"pair": kstr, "ov": int(ov), "kind": "FARKAS", "farkas": fc2})
                            ap[kstr].remove(ov)
                            changed = True
                    if len(ap[kstr]) == 0:
                        emptied_pair = kstr
                        break
                if emptied_pair is not None:
                    break
        require(emptied_pair is not None, f"Failed to close n_7=17 profile {pstr}")
        out.append(
            {
                "profile": pstr,
                "counts": {str(k): v for k, v in pc.items()},
                "steps": steps,
                "emptied_pair": emptied_pair,
                "final_ap": ap,
            }
        )
    return out


def main() -> None:
    t0 = time.time()
    self_raw = Path(__file__).read_bytes()
    require(36 not in self_raw, "ASCII-36 byte found in generator")
    require(
        not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(self_raw.decode("utf-8")))),
        "ast.Assert found in generator",
    )

    stage = os.environ.get("ZAR_STAGE", "all")
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("zar14x20_w134_cmax7_n7eq18_4col_lrat_certs_20261221.json")
    drat2lrat_bin = os.environ.get(
        "DRAT2LRAT_BIN",
        str(Path(__file__).resolve().parent / "drat2lrat"),
    )
    require(Path(drat2lrat_bin).exists(), f"Missing drat2lrat binary at {drat2lrat_bin}")
    workers = min(int(os.environ.get("ZAR_WORKERS", "2")), 4)
    ctx = _mp.get_context("spawn")

    valid_orbs777 = []
    for s3 in enum_3col_orbits(7, 7, 7):
        cols = cols_from_3col(s3)
        if all((cols[i] & cols[j]).bit_count() in (2, 3, 4) for i in range(3) for j in range(i + 1, 3)):
            valid_orbs777.append((s3, cols))
    require(len(valid_orbs777) == 20, f"Expected 20 valid (7,7,7) orbits, got {len(valid_orbs777)}")

    if stage == "baseline":
        with ctx.Pool(workers) as pool:
            n7eq18_baseline = []
            for pstr, pc in N7EQ18_PROFILES:
                rem2 = dict(pc)
                rem2[7] -= 2
                ov_jobs = []
                for ov in range(8):
                    c1 = (1 << 7) - 1
                    c2 = ((1 << ov) - 1) | (((1 << (7 - ov)) - 1) << 7)
                    ov_jobs.append(([c1, c2], rem2, None))
                ov_certs = pool.map(_baseline_job, ov_jobs)
                ov_kills = {}
                ov_surv = []
                for ov, (cols2, _, _), cert in zip(range(8), ov_jobs, ov_certs):
                    if cert is not None:
                        ov_kills[str(ov)] = {"cols2": cols2, "cert": cert}
                    else:
                        ov_surv.append(ov)
                require(ov_surv == [2, 3, 4], f"Expected ov_surv=[2,3,4] on {pstr}, got {ov_surv}")
                rem3 = dict(pc)
                rem3[7] -= 3
                orb3_jobs = [(cols3, rem3, {"7_7": [2, 3, 4]}) for _, cols3 in valid_orbs777]
                orb3_certs = pool.map(_baseline_job, orb3_jobs)
                orb3_kills = {}
                orb3_surv = []
                for idx, ((s3, cols3), c3) in enumerate(zip(valid_orbs777, orb3_certs)):
                    if c3 is not None:
                        orb3_kills[str(idx)] = {"s3": list(s3), "cols3": cols3, "cert": c3}
                    else:
                        orb3_surv.append(idx)
                n7eq18_baseline.append(
                    {
                        "profile": pstr,
                        "counts": {str(k): v for k, v in pc.items()},
                        "ov77_kills": ov_kills,
                        "ov77_surv": ov_surv,
                        "flex_aab9a6_orb777_kills": orb3_kills,
                        "flex_aab9a6_orb777_surv": orb3_surv,
                    }
                )
                print(
                    f"[n7=18 baseline] {pstr}: ov77_surv={ov_surv}, 3col_killed={len(orb3_kills)}/20, "
                    f"remaining={len(orb3_surv)} ({time.time()-t0:.1f}s)",
                    flush=True,
                )
        Path("ckpt_baseline.json").write_text(json.dumps(n7eq18_baseline, separators=(",", ":")), encoding="utf-8")
        print(f"STAGE baseline DONE in {time.time()-t0:.2f}s", flush=True)
        return

    if stage == "orbs_a":
        with ctx.Pool(workers) as pool:
            jobs = [(idx, valid_orbs777[idx][0], valid_orbs777[idx][1], drat2lrat_bin) for idx in range(10)]
            res = dict(pool.map(_orb3_worker, jobs))
        Path("ckpt_orbs_a.json").write_text(json.dumps([res[i] for i in range(10)], separators=(",", ":")), encoding="utf-8")
        print(f"STAGE orbs_a DONE in {time.time()-t0:.2f}s", flush=True)
        return

    if stage == "orbs_b":
        with ctx.Pool(workers) as pool:
            jobs = [(idx, valid_orbs777[idx][0], valid_orbs777[idx][1], drat2lrat_bin) for idx in range(10, 20)]
            res = dict(pool.map(_orb3_worker, jobs))
        Path("ckpt_orbs_b.json").write_text(json.dumps([res[i] for i in range(10, 20)], separators=(",", ":")), encoding="utf-8")
        print(f"STAGE orbs_b DONE in {time.time()-t0:.2f}s", flush=True)
        return

    if stage == "merge":
        n7eq18_baseline = json.loads(Path("ckpt_baseline.json").read_text(encoding="utf-8"))
        orb777_closures = (
            json.loads(Path("ckpt_orbs_a.json").read_text(encoding="utf-8"))
            + json.loads(Path("ckpt_orbs_b.json").read_text(encoding="utf-8"))
        )
    else:
        with ctx.Pool(workers) as pool:
            n7eq18_baseline = []
            for pstr, pc in N7EQ18_PROFILES:
                rem2 = dict(pc)
                rem2[7] -= 2
                ov_jobs = [([(1 << 7) - 1, ((1 << ov) - 1) | (((1 << (7 - ov)) - 1) << 7)], rem2, None) for ov in range(8)]
                ov_certs = pool.map(_baseline_job, ov_jobs)
                ov_kills, ov_surv = {}, []
                for ov, (cols2, _, _), cert in zip(range(8), ov_jobs, ov_certs):
                    if cert is not None:
                        ov_kills[str(ov)] = {"cols2": cols2, "cert": cert}
                    else:
                        ov_surv.append(ov)
                rem3 = dict(pc)
                rem3[7] -= 3
                orb3_certs = pool.map(_baseline_job, [(cols3, rem3, {"7_7": [2, 3, 4]}) for _, cols3 in valid_orbs777])
                orb3_kills, orb3_surv = {}, []
                for idx, ((s3, cols3), c3) in enumerate(zip(valid_orbs777, orb3_certs)):
                    if c3 is not None:
                        orb3_kills[str(idx)] = {"s3": list(s3), "cols3": cols3, "cert": c3}
                    else:
                        orb3_surv.append(idx)
                n7eq18_baseline.append(
                    {
                        "profile": pstr,
                        "counts": {str(k): v for k, v in pc.items()},
                        "ov77_kills": ov_kills,
                        "ov77_surv": ov_surv,
                        "flex_aab9a6_orb777_kills": orb3_kills,
                        "flex_aab9a6_orb777_surv": orb3_surv,
                    }
                )
            orb_res = dict(pool.map(_orb3_worker, [(idx, s3, cols3, drat2lrat_bin) for idx, (s3, cols3) in enumerate(valid_orbs777)]))
            orb777_closures = [orb_res[i] for i in range(20)]

    n7eq17_closures = certify_n7eq17_profiles()
    bundle = {
        "schema_version": "zar14x20_w134_cmax7_n7eq18_4col_lrat_and_n7eq17_pair24_v1",
        "package_code": "ZAR14X20-W134-CMAX7-N7EQ18-4COL-LRAT-20261219",
        "parent_package": "FLEX-202612120344-AAB9A6",
        "author": "Alp Albayrak (ORCID 0009-0008-9737-4477)",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "dimensions": {"R": R_ROWS, "C": C_COLS, "W": W_TOTAL},
        "n7eq18_baseline_and_remaining40": n7eq18_baseline,
        "universal_orb777_ov234_closures": orb777_closures,
        "n7eq17_elementary_pair24_mir_closures": n7eq17_closures,
        "summary": {
            "kst_total_profiles": 1857,
            "chain_b_before": 1821,
            "chain_b_after_n7eq18_pure_mbf_lrat": 1824,
            "chain_b_after_n7eq17_pair24_mir": 1827,
            "n7eq18_profiles_closed": [p for p, _ in N7EQ18_PROFILES],
            "n7eq18_remaining_orb3_pairs_closed": 40,
            "universal_orb777_orbits_closed": 20,
            "n7eq17_profiles_closed": [p for p, _ in N7EQ17_PROFILES],
            "remaining_cmax7_profiles": REMAINING4_CMAX7,
            "elapsed_s": round(time.time() - t0, 3),
        },
    }

    raw = json.dumps(bundle, separators=(",", ":")).encode("utf-8")
    require(36 not in raw, "ASCII-36 byte found in output JSON")
    out_path.write_bytes(raw)
    sha = hashlib.sha256(raw).hexdigest()
    print(f"DONE in {time.time()-t0:.2f}s | JSON={len(raw)} B | SHA256={sha}", flush=True)


if __name__ == "__main__":
    main()
