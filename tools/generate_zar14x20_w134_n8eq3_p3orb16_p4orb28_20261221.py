#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate self-contained exact integer Farkas + Pure-RUP LRAT certificate bundle
closing 3 of the last 6 open n_8 = 3 (profile, ORB3) pairs of Zarankiewicz
z(14, 20; 3, 3) at w = 134:

  1. P4 = 8:3,7:8,6:9 on ORB3[8]:
     Stage 0 (4-col Venn-MIR + MBF) + Wave 1 (5-col MBF) closes all 4-col orbits.
  2. P4 = 8:3,7:8,6:9 on ORB3[2]:
     Stage 0 + Wave 1 (5-col MBF) + (8,8,8,6) MBF weight-6 pool sieve +
     2-wave joint c_7 x c_6 iterated 5-col self-tightening closes all 4-col orbits.
  3. P3 = 8:3,7:9,6:7,5:1 on ORB3[16]:
     Stage 0 eliminates all ov(7,8)=5 orbits; Wave 1 (5-col MBF) + (8,8,8,6) MBF
     weight-6 pool sieve + joint iterated 5-col self-tightening collapses non-T5461
     survivors into core32_p2 (<= 32 masks). Embeds both Pure-RUP LRAT barriers
     (|T5461| <= 8, |core32_p2| <= 4), forcing k_T5461 in {5,6,7,8}:
     k in {5,6} (9 branches) close via Stab-equivariant pair-orbit MBF + clique
     Farkas, and k in {7,8} (68 pair orbits + 4 singleton orbits) close via
     12-column weight-6 1-step MBF Farkas sieve.

Reduces open n_8 = 3 (profile, ORB3) pairs from 6 -> 3 (P3 ORB3[3], P4 ORB3[3, 16]).
Author: Alp Albayrak (Istanbul, Turkiye)
"""
from __future__ import annotations

import ast
import base64
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
import lzma
import math
from multiprocessing import Pool
import os
from pathlib import Path
import sys
import time

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

R_ROWS = 14
Z19 = {9: 75, 8: 69, 7: 62, 6: 57}
Z_TABLE = {19: Z19}
for _m in range(18, 12, -1):
    Z_TABLE[_m] = {k: (_m * v) // (_m + 1) for k, v in Z_TABLE[_m + 1].items()}
COMB = [[math.comb(n, k) for k in range(4)] for n in range(15)]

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
T5461_L = [m for m in ALL_MASKS_L[7] if all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7))]
T5461_SET = set(T5461_L)
CORE32_P2_REPS = {508, 892, 4303, 12367}

P3_STR = "8:3,7:9,6:7,5:1"
P3_AP = {
    "5_5": [0, 1, 2, 3, 4],
    "5_6": [0, 1, 2, 3, 4],
    "5_7": [0, 1, 2, 3, 4],
    "5_8": [0, 1, 2, 3, 4],
    "6_6": [0, 1, 2, 3, 4],
    "6_7": [1, 2, 3, 4],
    "6_8": [1, 2, 3, 4],
    "7_7": [2, 3, 4],
    "7_8": [2, 3, 4, 5],
    "8_8": [3, 4],
}

P4_STR = "8:3,7:8,6:9"
P4_AP = {
    "6_6": [0, 1, 2, 3, 4],
    "6_7": [0, 1, 2, 3, 4],
    "6_8": [1, 2, 3, 4, 5],
    "7_7": [2, 3, 4, 5],
    "7_8": [2, 3, 4, 5],
    "8_8": [3, 4],
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def mir_int(u: int, a: int, v: int) -> int:
    q, r = divmod(v, u)
    return q * (u - a) + (r - a if r > a else 0)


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
    require(r == R_ROWS, "Row count mismatch")
    return cols


def canon4_w8887(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << (3 - j) for j in range(4)) for r in range(R_ROWS)]
    best = None
    for perm in itertools.permutations(range(3)):
        cnt = [0] * 16
        for s in sigs:
            b0 = (s >> (3 - perm[0])) & 1
            b1 = (s >> (3 - perm[1])) & 1
            b2 = (s >> (3 - perm[2])) & 1
            cnt[(b0 << 3) | (b1 << 2) | (b2 << 1) | (s & 1)] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    return best


def canon5_s3(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << (4 - j) for j in range(5)) for r in range(R_ROWS)]
    best = None
    for perm in itertools.permutations(range(3)):
        cnt = [0] * 32
        for s in sigs:
            b0 = (s >> (4 - perm[0])) & 1
            b1 = (s >> (4 - perm[1])) & 1
            b2 = (s >> (4 - perm[2])) & 1
            cnt[(b0 << 4) | (b1 << 3) | (b2 << 2) | (s & 3)] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    return best


def build_venn4_mir(s4: tuple[int, ...], rem_c: Counter, cs_4: tuple[int, ...], ap: dict[str, list[int]]):
    nz = [b for b in range(16) if s4[b] > 0]
    knz = len(nz)
    ws = sorted(rem_c.keys())
    mw = max(ws)
    pm = [
        tuple(idx for idx, b in enumerate(nz) if ((b >> (3 - i)) & 1) and ((b >> (3 - j)) & 1))
        for i in range(4)
        for j in range(i + 1, 4)
    ]
    col_idxs = [[idx for idx, b in enumerate(nz) if (b >> (3 - i)) & 1] for i in range(4)]
    caps = [s4[b] for b in nz]
    vbw: dict[int, list[tuple[int, ...]]] = {w: [] for w in ws}
    vec = [0] * knz
    psums = [0] * len(pm)
    b2p = [[] for _ in range(knz)]
    for pi, p in enumerate(pm):
        for idx in p:
            b2p[idx].append(pi)

    def dfs(idx: int, cw: int) -> None:
        if idx == knz:
            if cw in vbw:
                for bi in range(4):
                    ov = sum(vec[i] for i in col_idxs[bi])
                    k1, k2 = (cw, cs_4[bi]) if cw <= cs_4[bi] else (cs_4[bi], cw)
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
        cov = sum(1 for bi in range(4) if all(((b >> (3 - bi)) & 1) for b in br))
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
        used = sum(cs_4[bi] - 2 for bi in range(4) if all((nz[i] >> (3 - bi)) & 1 for i, _ in act))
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
    for bi in range(4):
        ci = cs_4[bi]
        if ci in Z19:
            ovs = [
                sum(s4[b] for b in nz if ((b >> (3 - bi)) & 1) and ((b >> (3 - bj)) & 1))
                for bj in range(4)
                if bj != bi
            ]
            cap = min(
                Z_TABLE[19 - md][ci] - sum(c)
                for md in range(4)
                for c in itertools.combinations(ovs, 3 - md)
            )
            idxs = col_idxs[bi]
            ubr.append(Ac[:, idxs].sum(axis=1) if idxs else np.zeros(nv, dtype=np.int64))
            bub.append(cap)
    Aub = np.array(ubr, dtype=np.int64) if ubr else np.zeros((0, nv), dtype=np.int64)
    bub_a = np.array(bub, dtype=np.int64)
    Aeq = np.zeros((len(ws), nv), dtype=np.int64)
    Aeq[cwi, np.arange(nv)] = 1
    beq_a = np.array([rem_c[w] for w in ws], dtype=np.int64)
    return (Aub, bub_a, Aeq, beq_a), None


def extract_venn_farkas(A_ub: np.ndarray, b_ub: np.ndarray, A_eq: np.ndarray, b_eq: np.ndarray) -> dict | None:
    m_ub, n_var = A_ub.shape
    m_eq = A_eq.shape[0]
    Aub_sp = sp.csc_matrix(A_ub)
    Aeq_sp = sp.csc_matrix(A_eq)
    rp = linprog(np.zeros(n_var), A_ub=Aub_sp, b_ub=b_ub, A_eq=Aeq_sp, b_eq=b_eq, bounds=(0, None), method="highs")
    if rp.status != 2:
        return None
    c_d = np.concatenate([b_ub.astype(float), b_eq.astype(float)])
    A_d = sp.hstack([-Aub_sp.T, -Aeq_sp.T], format="csc")
    bds_d = [(0.0, 1.0)] * m_ub + [(-1.0, 1.0)] * m_eq
    rd = None
    for eps in (0.0, 1e-8, 1e-6):
        cand = linprog(c_d, A_ub=A_d, b_ub=np.full(n_var, -eps), bounds=bds_d, method="highs")
        if cand.status == 0 and cand.fun < -1e-11:
            rd = cand
            break
    require(rd is not None, "Dual extraction failed on infeasible Venn4 LP")
    y_raw = rd.x
    for scale in (100, 1000, 10000, 100000, 1000000, 10000000):
        yu = np.maximum(0, np.rint(y_raw[:m_ub] * scale).astype(np.int64))
        ye = np.rint(y_raw[m_ub:] * scale).astype(np.int64)
        lhs = yu @ A_ub + ye @ A_eq
        if int(lhs.min()) < 0:
            for r_idx in range(m_eq):
                cols_r = A_eq[r_idx] == 1
                if np.any(cols_r):
                    mn = int(lhs[cols_r].min())
                    if mn < 0:
                        ye[r_idx] += -mn
            lhs = yu @ A_ub + ye @ A_eq
        if int(lhs.min()) >= 0:
            rhs = int(yu @ b_ub + ye @ b_eq)
            if rhs < 0:
                nz_vals = [int(v) for v in yu if v > 0] + [abs(int(v)) for v in ye if v != 0]
                g = math.gcd(*nz_vals) if nz_vals else 1
                if g > 1:
                    yu //= g
                    ye //= g
                    rhs //= g
                return {
                    "y_ub_nz": [[int(i), int(v)] for i, v in enumerate(yu) if v > 0],
                    "y_eq": [int(v) for v in ye],
                    "rhs": int(rhs),
                }
    for max_den in (10000, 1000000, 100000000):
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
        lhs = [
            sum(ye[k] * int(A_eq[k, j]) for k in range(m_eq))
            + sum(yu[i] * int(A_ub[i, j]) for i in range(m_ub) if yu[i] > 0)
            for j in range(n_var)
        ]
        if min(lhs) < 0:
            for k in range(m_eq):
                mn = min((lhs[j] for j in range(n_var) if A_eq[k, j] == 1), default=0)
                if mn < 0:
                    ye[k] += -mn
            lhs = [
                sum(ye[k] * int(A_eq[k, j]) for k in range(m_eq))
                + sum(yu[i] * int(A_ub[i, j]) for i in range(m_ub) if yu[i] > 0)
                for j in range(n_var)
            ]
        rhs = sum(yu[i] * int(b_ub[i]) for i in range(m_ub)) + sum(ye[k] * int(b_eq[k]) for k in range(m_eq))
        if rhs < 0 and min(lhs) >= 0:
            return {
                "y_ub_nz": [[int(i), int(v)] for i, v in enumerate(yu) if v > 0],
                "y_eq": [int(v) for v in ye],
                "rhs": int(rhs),
            }
    raise RuntimeError("Failed to rationalize Venn4 Farkas dual")


def extract_mbf_farkas_job(args) -> dict | None:
    fixed_cols, rem_dict, ap_eff, allowed = args
    fc = np.array(fixed_cols, dtype=np.int32)
    cf_np = np.sum((fc[None, :] & TRIPLES[:, None]) == TRIPLES[:, None], axis=1)
    cf = [int(v) for v in cf_np]
    if int(cf_np.max()) >= 3:
        return {"kind": "TRIVIAL", "reason": "FIXED_TRIPLE_GE3"}
    bad_t = TRIPLES[cf_np >= 2]
    rem_w = sorted(w for w, cnt in rem_dict.items() if cnt > 0)
    by_w = {}
    for w in rem_w:
        if allowed and w in allowed and allowed[w] is not None:
            ms = np.array(sorted(allowed[w]), dtype=np.int32)
        else:
            ms = ALL_MASKS_NP[w]
        if len(ms) < rem_dict[w]:
            return {"kind": "TRIVIAL", "reason": f"POOL_LT_W{w}"}
        keep = np.ones(len(ms), dtype=bool)
        if len(bad_t) > 0:
            keep &= ~np.any((ms[:, None] & bad_t[None, :]) == bad_t[None, :], axis=1)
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
        ub_i = 1 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        w_ubs_int.append(ub_i)
        ubs_list.extend([float(ub_i)] * len(ms_arr))

    A_ub_x = sp.csc_matrix(np.hstack(inc_blocks))
    n_var, n_ub = A_ub_x.shape[1], A_ub_x.shape[0]
    A_eq_x = np.zeros((len(rem_w), n_var), dtype=np.float64)
    pos = 0
    for i, k in enumerate(w_counts):
        A_eq_x[i, pos : pos + k] = 1.0
        pos += k
    b_eq = np.array([rem_dict[w] for w in rem_w], dtype=np.float64)
    bds0 = [(0.0, u) for u in ubs_list]

    rp0 = linprog(np.zeros(n_var), A_ub=A_ub_x, b_ub=act_cap, A_eq=sp.csc_matrix(A_eq_x), b_eq=b_eq, bounds=bds0, method="highs")
    if rp0.status != 2:
        return None

    c_obj = np.zeros(n_var + 1, dtype=np.float64)
    c_obj[-1] = 1.0
    A_ub = sp.hstack([A_ub_x, sp.csc_matrix(-np.ones((n_ub, 1), dtype=np.float64))], format="csc")
    A_eq = sp.hstack([sp.csc_matrix(A_eq_x), sp.csc_matrix((len(rem_w), 1), dtype=np.float64)], format="csc")
    res = linprog(c_obj, A_ub=A_ub, b_ub=act_cap, A_eq=A_eq, b_eq=b_eq, bounds=bds0 + [(0.0, None)], method="highs")
    if res.status != 0 or res.fun <= 1e-9:
        return None

    y_ub_f = -res.ineqlin.marginals
    y_eq_f = -res.eqlin.marginals
    for scale in (1000, 10000, 100000, 1000000, 10000000, 10**9, 10**12):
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
            gd = math.gcd(*nz_vals) if nz_vals else 1
            if gd > 1:
                y_ub_i = y_ub_i // gd
                y_eq_i = [v // gd for v in y_eq_i]
            nz = np.nonzero(y_ub_i > 0)[0]
            return {
                "kind": "FARKAS",
                "y_ub": [[int(act_t_idx[int(k_idx)]), int(y_ub_i[int(k_idx)])] for k_idx in nz],
                "y_eq": {str(rem_w[i]): int(y_eq_i[i]) for i in range(len(rem_w))},
            }
    raise RuntimeError("Failed to rationalize MBF Farkas dual")


def stage0_sieve(cols3: list[int], rem_base: dict[int, int], ap_eff: dict[str, list[int]]):
    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES_L]
    bt3 = [TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    c7_all = [
        m for m in ALL_MASKS_L[7]
        if all((m & c).bit_count() in ap_eff["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4: dict[tuple[int, ...], list[int]] = {}
    for m in c7_all:
        orbs4.setdefault(canon4_w8887(cols3 + [m]), []).append(m)
    rem3_c = Counter([w for w, cnt in rem_base.items() for _ in range(cnt)])
    rem4_7 = Counter(rem3_c)
    rem4_7[7] -= 1
    rem_m1 = dict(rem_base)
    rem_m1[7] -= 1
    killed4 = []
    surv4: dict[int, list[int]] = {}
    for k4 in sorted(orbs4.keys()):
        ms = sorted(int(x) for x in orbs4[k4])
        rep = ms[0]
        pk4, ew4 = build_venn4_mir(k4, rem4_7, (8, 8, 8, 7), ap_eff)
        if ew4 is not None:
            killed4.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "VENN4_EMPTY", "empty_weight": int(ew4)})
            continue
        fc4 = extract_venn_farkas(pk4[0], pk4[1], pk4[2], pk4[3])
        if fc4 is not None:
            killed4.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "VENN4_FARKAS", "farkas": fc4})
            continue
        mbf4 = extract_mbf_farkas_job((cols3 + [rep], rem_m1, ap_eff, None))
        if mbf4 is not None:
            killed4.append({"sig4": list(k4), "rep": rep, "size": len(ms), "kind": "MBF4", "cert": mbf4})
            continue
        surv4[rep] = ms
    return killed4, surv4


def single_wave_5col_close(pool_mp, cols3, r4, ms4, cur_pool7, rem_m1, rem_m2, ap_eff):
    fixed4 = cols3 + [r4]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
    bt4 = [TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [m for m in cur_pool7 if (m & r4).bit_count() in ap_eff["7_7"] and not any((m & t) == t for t in bt4)]
    orbs5 = {}
    for m in cand5:
        orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
    items5 = sorted(orbs5.items())
    certs5 = pool_mp.map(
        extract_mbf_farkas_job,
        [(fixed4 + [int(ms5[0])], rem_m2, ap_eff, {7: cur_pool7}) for _, ms5 in items5],
    )
    sub5_kills = {}
    surv5 = []
    for (_, ms5), c5 in zip(items5, certs5):
        r5 = int(ms5[0])
        if c5 is not None:
            sub5_kills[str(r5)] = {"orb_size": len(ms5), "cert": c5}
        else:
            surv5.extend(int(x) for x in ms5)
    surv5.sort()
    fc = extract_mbf_farkas_job((fixed4, rem_m1, ap_eff, {7: surv5}))
    if fc is None:
        return None
    return {
        "orb_size": len(ms4),
        "sub5_kills": sub5_kills,
        "surv5_count": len(surv5),
        "final_cert": fc,
    }


def build_c6_pool_sieve(pool_mp, cols3, cur_pool7, rem_m1_6, ap_eff):
    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES_L]
    bt3 = [TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    c6_all = [
        m for m in ALL_MASKS_L[6]
        if all((m & c).bit_count() in ap_eff["6_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4_6 = {}
    for m in c6_all:
        orbs4_6.setdefault(canon4_w8887(cols3 + [m]), []).append(m)
    items6 = sorted(orbs4_6.items())
    certs6 = pool_mp.map(
        extract_mbf_farkas_job,
        [(cols3 + [int(ms6[0])], rem_m1_6, ap_eff, {7: cur_pool7}) for _, ms6 in items6],
    )
    killed6 = {}
    pool6 = []
    for (_, ms6), c6 in zip(items6, certs6):
        r6 = int(ms6[0])
        if c6 is not None:
            killed6[str(r6)] = {"orb_size": len(ms6), "cert": c6}
        else:
            pool6.extend(int(x) for x in ms6)
    pool6.sort()
    return killed6, pool6


def iter_5col_joint_close(pool_mp, cols3, r4, ms4, cur_pool7, pool6, rem_m1, rem_m2, ap_eff, max_it=6):
    fixed4 = cols3 + [r4]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
    bt4 = [TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
    pool = sorted(
        m for m in cur_pool7
        if (m & r4).bit_count() in ap_eff["7_7"] and not any((m & t) == t for t in bt4)
    )
    rounds = []
    for it in range(max_it):
        fc_now = extract_mbf_farkas_job((fixed4, rem_m1, ap_eff, {7: pool, 6: pool6}))
        if fc_now is not None:
            return {
                "orb_size": len(ms4),
                "rounds": rounds,
                "final_pool_count": len(pool),
                "final_cert": fc_now,
            }
        orbs5 = {}
        for m in pool:
            orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
        items5 = sorted(orbs5.items())
        sub_c7_pool = pool if it > 0 else cur_pool7
        certs5 = pool_mp.map(
            extract_mbf_farkas_job,
            [(fixed4 + [int(ms5[0])], rem_m2, ap_eff, {7: sub_c7_pool, 6: pool6}) for _, ms5 in items5],
        )
        kills_it = {}
        nxt = []
        for (_, ms5), c5 in zip(items5, certs5):
            r5 = int(ms5[0])
            if c5 is not None:
                kills_it[str(r5)] = {"orb_size": len(ms5), "cert": c5}
            else:
                nxt.extend(int(x) for x in ms5)
        nxt.sort()
        rounds.append({
            "iter": it,
            "sub_c7_domain": "SELF" if it > 0 else "CUR_POOL7",
            "pool_in": len(pool),
            "pool_out": len(nxt),
            "kills": kills_it,
        })
        if len(nxt) == len(pool) and it > 0:
            break
        pool = nxt
    fc_end = extract_mbf_farkas_job((fixed4, rem_m1, ap_eff, {7: pool, 6: pool6}))
    if fc_end is None:
        return None
    return {
        "orb_size": len(ms4),
        "rounds": rounds,
        "final_pool_count": len(pool),
        "final_cert": fc_end,
    }


def apply_perm(mask: int, pi: list[int]) -> int:
    out = 0
    for r in range(R_ROWS):
        if (mask >> r) & 1:
            out |= 1 << pi[r]
    return out


def enum_t5461_clqs_orb16(cols16: list[int], ap_eff: dict[str, list[int]]):
    cf0 = [sum(1 for c in cols16 if (c & t) == t) for t in TRIPLES_L]
    t1 = [TRIPLES_L[i] for i, v in enumerate(cf0) if v == 1]
    t2 = [TRIPLES_L[i] for i, v in enumerate(cf0) if v >= 2]
    valid_t = [
        m for m in T5461_L
        if all((m & c).bit_count() in (2, 3, 4) for c in cols16)
        and not any((m & t) == t for t in t2)
    ]
    adj = {m: set() for m in valid_t}
    for i, m1 in enumerate(valid_t):
        for j in range(i + 1, len(valid_t)):
            m2 = valid_t[j]
            if (m1 & m2).bit_count() not in ap_eff["7_7"]:
                continue
            inter = m1 & m2
            if any((inter & t) == t for t in t1):
                continue
            adj[m1].add(m2)
            adj[m2].add(m1)

    def to_v7(m: int) -> int:
        return sum((((m >> (2 * p + 1)) & 1) << p) for p in range(7))

    pms = [sum(1 << p for p in range(7) if (c >> (2 * p)) & 1) for c in cols16]
    pset = set(pms)
    pauts = [
        perm for perm in itertools.permutations(range(7))
        if all(sum(1 << perm[p] for p in range(7) if (pm >> p) & 1) in pset for pm in pms)
    ]

    def canon(clq: list[int]):
        vs = [to_v7(m) for m in clq]
        best = None
        for anc in vs:
            sh = [v ^ anc for v in vs]
            for perm in pauts:
                mp = tuple(sorted(sum((((v >> p) & 1) << perm[p]) for p in range(7)) for v in sh))
                if best is None or mp < best:
                    best = mp
        return best

    orbs = {0: [[]]}
    orb1 = {}
    for m in valid_t:
        c = canon([m])
        if c not in orb1:
            orb1[c] = [m]
    orbs[1] = list(orb1.values())
    for k in range(2, 9):
        nxt = {}
        for clq in orbs[k - 1]:
            cands = set.intersection(*(adj[m] for m in clq))
            for m in sorted(cands):
                if any((a & b & m).bit_count() >= 3 for a, b in itertools.combinations(clq, 2)):
                    continue
                c = canon(clq + [m])
                if c not in nxt:
                    nxt[c] = clq + [m]
        orbs[k] = list(nxt.values())
    return orbs, pauts


def get_orb16_k_stabilizer(cols16: list[int], pauts16, K: list[int]) -> list[list[int]]:
    def to_v7(m: int) -> int:
        return sum((((m >> (2 * p + 1)) & 1) << p) for p in range(7))

    vs = [to_v7(m) for m in K]
    vset = set(vs)
    v0 = vs[0]
    stab, seen = [], set()
    for perm in pauts16:
        inv = [0] * 7
        for p in range(7):
            inv[perm[p]] = p
        for tgt in vs:
            tgt_inv = sum((((tgt >> q) & 1) << inv[q]) for q in range(7))
            fl = v0 ^ tgt_inv
            if all(sum(((((v ^ fl) >> p) & 1) << perm[p]) for p in range(7)) in vset for v in vs):
                pi = [0] * R_ROWS
                for p in range(7):
                    q = perm[p]
                    if (fl >> p) & 1:
                        pi[2 * p] = 2 * q + 1
                        pi[2 * p + 1] = 2 * q
                    else:
                        pi[2 * p] = 2 * q
                        pi[2 * p + 1] = 2 * q + 1
                tpi = tuple(pi)
                if tpi not in seen:
                    seen.add(tpi)
                    stab.append(pi)
    return stab


def certify_fixed12_mbf6_sieve(pool_mp, fixed12: list[int], ap_eff: dict[str, list[int]]) -> dict:
    c_direct = extract_mbf_farkas_job((fixed12, {6: 7, 5: 1}, ap_eff, {7: []}))
    if c_direct is not None:
        return {"mode": "DIRECT_MBF", "cert": c_direct}
    cf = [sum(1 for c in fixed12 if (c & t) == t) for t in TRIPLES_L]
    bt = [TRIPLES_L[i] for i, v in enumerate(cf) if v >= 2]
    c6 = [
        m for m in ALL_MASKS_L[6]
        if all((m & c).bit_count() in ap_eff["6_8" if c.bit_count() == 8 else "6_7"] for c in fixed12)
        and not any((m & t) == t for t in bt)
    ]
    c5 = [
        m for m in ALL_MASKS_L[5]
        if all((m & c).bit_count() in ap_eff["5_8" if c.bit_count() == 8 else "5_7"] for c in fixed12)
        and not any((m & t) == t for t in bt)
    ]
    certs6 = pool_mp.map(
        extract_mbf_farkas_job,
        [(fixed12 + [m6], {6: 6, 5: 1}, ap_eff, {6: c6, 5: c5}) for m6 in c6],
    )
    kills6 = {}
    surv6 = []
    for m6, cert in zip(c6, certs6):
        if cert is not None:
            kills6[str(m6)] = cert
        else:
            surv6.append(int(m6))
    fc_end = extract_mbf_farkas_job((fixed12, {6: 7, 5: 1}, ap_eff, {6: surv6, 5: c5}))
    require(fc_end is not None, "Expected 12-col weight-6 MBF sieve closure")
    return {
        "mode": "MBF6_1STEP_SIEVE",
        "c6_in": len(c6),
        "c5_in": len(c5),
        "c6_kills": kills6,
        "surv6_count": len(surv6),
        "final_cert": fc_end,
    }


def build_p4_orb8(pool_mp, t0: float) -> dict:
    orbs3 = enum_3col_orbits(8, 8, 8)
    s3 = orbs3[8]
    cols3 = cols_from_3col(s3)
    rem_base = {7: 8, 6: 9}
    rem_m1 = {7: 7, 6: 9}
    rem_m2 = {7: 6, 6: 9}
    killed4, surv4 = stage0_sieve(cols3, rem_base, P4_AP)
    cur_pool7 = sorted(m for ms in surv4.values() for m in ms)
    wave1_kills = {}
    for r4 in sorted(surv4.keys()):
        rec = single_wave_5col_close(pool_mp, cols3, r4, surv4[r4], cur_pool7, rem_m1, rem_m2, P4_AP)
        require(rec is not None, f"P4 ORB3[8] failed on r4={r4}")
        wave1_kills[str(r4)] = rec
    print(f"[DONE] P4 ORB3[8] closed ({len(wave1_kills)} 4-col orbits) in {time.time()-t0:.1f}s", flush=True)
    return {
        "profile": P4_STR,
        "orb3_idx": 8,
        "sig3": list(s3),
        "cols3": cols3,
        "killed_4col_orbs": killed4,
        "wave1_5col_kills": wave1_kills,
    }


def build_p4_orb2(pool_mp, t0: float) -> dict:
    orbs3 = enum_3col_orbits(8, 8, 8)
    s3 = orbs3[2]
    cols3 = cols_from_3col(s3)
    rem_base = {7: 8, 6: 9}
    rem_m1 = {7: 7, 6: 9}
    rem_m2 = {7: 6, 6: 9}
    killed4, surv4 = stage0_sieve(cols3, rem_base, P4_AP)
    pool_w1 = sorted(m for ms in surv4.values() for m in ms)
    wave1_kills = {}
    for r4 in [r for r in (1231, 1245) if r in surv4]:
        rec = single_wave_5col_close(pool_mp, cols3, r4, surv4[r4], pool_w1, rem_m1, rem_m2, P4_AP)
        require(rec is not None, f"P4 ORB3[2] Wave1 failed on r4={r4}")
        wave1_kills[str(r4)] = rec
        del surv4[r4]
    pool_after_w1 = sorted(m for ms in surv4.values() for m in ms)
    killed6, pool6 = build_c6_pool_sieve(pool_mp, cols3, pool_after_w1, {7: 8, 6: 8}, P4_AP)
    joint_rounds = []
    for sched in ((3275, 3278), (3271, 3289)):
        targets = [r for r in sched if r in surv4]
        if not targets:
            continue
        cur_p7 = sorted(m for ms in surv4.values() for m in ms)
        rkills = {}
        for r4 in targets:
            rec = iter_5col_joint_close(pool_mp, cols3, r4, surv4[r4], cur_p7, pool6, rem_m1, rem_m2, P4_AP, max_it=6)
            require(rec is not None, f"P4 ORB3[2] joint ST failed on r4={r4}")
            rkills[str(r4)] = rec
        for r4 in targets:
            del surv4[r4]
        joint_rounds.append({"killed": rkills})
    while len(surv4) > 0:
        cur_p7 = sorted(m for ms in surv4.values() for m in ms)
        rkills = {}
        for r4 in sorted(list(surv4.keys())):
            rec = iter_5col_joint_close(pool_mp, cols3, r4, surv4[r4], cur_p7, pool6, rem_m1, rem_m2, P4_AP, max_it=6)
            if rec is not None:
                rkills[str(r4)] = rec
        require(len(rkills) > 0, f"P4 ORB3[2] joint ST stalled on {sorted(surv4.keys())}")
        for r4_s in rkills:
            del surv4[int(r4_s)]
        joint_rounds.append({"killed": rkills})
    print(f"[DONE] P4 ORB3[2] closed in {time.time()-t0:.1f}s", flush=True)
    return {
        "profile": P4_STR,
        "orb3_idx": 2,
        "sig3": list(s3),
        "cols3": cols3,
        "killed_4col_orbs": killed4,
        "wave1_5col_kills": wave1_kills,
        "c6_4col_sieve_kills": killed6,
        "pool6_surv_count": len(pool6),
        "joint_iter5_waves": joint_rounds,
    }


def build_p3_orb16(pool_mp, t0: float) -> dict:
    orbs3 = enum_3col_orbits(8, 8, 8)
    s3 = orbs3[16]
    cols16 = cols_from_3col(s3)
    rem_base = {7: 9, 6: 7, 5: 1}
    rem_m1 = {7: 8, 6: 7, 5: 1}
    rem_m2 = {7: 7, 6: 7, 5: 1}
    killed4, surv4 = stage0_sieve(cols16, rem_base, P3_AP)
    for r4 in surv4:
        require(all((r4 & c).bit_count() in (2, 3, 4) for c in cols16), f"Unexpected ov=5 survivor {r4}")

    pool_w1 = sorted(m for ms in surv4.values() for m in ms)
    w1_cands = [
        r4 for r4 in sorted(surv4.keys())
        if r4 not in T5461_SET and r4 not in CORE32_P2_REPS
    ]
    wave1_kills = {}
    for r4 in w1_cands:
        rec = single_wave_5col_close(pool_mp, cols16, r4, surv4[r4], pool_w1, rem_m1, rem_m2, P3_AP)
        if rec is not None:
            wave1_kills[str(r4)] = rec
    for r4_s in wave1_kills:
        del surv4[int(r4_s)]
    print(f"  [P3 ORB3[16]] Wave1 killed {len(wave1_kills)} orbits, left {len(surv4)} ({time.time()-t0:.1f}s)", flush=True)

    pool_after_w1 = sorted(m for ms in surv4.values() for m in ms)
    killed6, pool6 = build_c6_pool_sieve(pool_mp, cols16, pool_after_w1, {7: 9, 6: 6, 5: 1}, P3_AP)
    print(f"  [P3 ORB3[16]] pool6={len(pool6)}, killed6={len(killed6)} ({time.time()-t0:.1f}s)", flush=True)

    joint_waves = []
    while True:
        rem_j = [
            r4 for r4 in sorted(surv4.keys())
            if r4 not in T5461_SET and r4 not in CORE32_P2_REPS
        ]
        if not rem_j:
            break
        cur_p7 = sorted(m for ms in surv4.values() for m in ms)
        rkills = {}
        for r4 in rem_j:
            rec = iter_5col_joint_close(pool_mp, cols16, r4, surv4[r4], cur_p7, pool6, rem_m1, rem_m2, P3_AP, max_it=6)
            if rec is not None:
                rkills[str(r4)] = rec
        require(len(rkills) > 0, f"P3 ORB3[16] joint ST stalled on {rem_j}")
        for r4_s in rkills:
            del surv4[int(r4_s)]
        joint_waves.append({"killed": rkills})
        print(f"  [P3 ORB3[16]] joint wave killed {sorted(rkills.keys())} ({time.time()-t0:.1f}s)", flush=True)

    rem_non5461_reps = {r for r in surv4 if r not in T5461_SET}
    require(rem_non5461_reps.issubset(CORE32_P2_REPS), f"Unexpected non-T5461 reps {rem_non5461_reps}")
    core32 = sorted(m for r, ms in surv4.items() if r not in T5461_SET for m in ms)

    clqs16, pauts16 = enum_t5461_clqs_orb16(cols16, P3_AP)
    t5461_branches = []
    for k in (5, 6, 7, 8):
        rk = dict(rem_base)
        rk[7] -= k
        need_core = rk[7]
        for b_idx, K in enumerate(clqs16[k]):
            fixed_k = cols16 + K
            cf_k = [sum(1 for col in fixed_k if (col & t) == t) for t in TRIPLES_L]
            bt_k = [TRIPLES_L[i] for i, v in enumerate(cf_k) if v >= 2]
            compat = [
                m for m in core32
                if all((m & col).bit_count() in P3_AP["7_7"] for col in K)
                and not any((m & t) == t for t in bt_k)
            ]
            c_dir = extract_mbf_farkas_job((fixed_k, rk, P3_AP, {7: compat}))
            if c_dir is not None:
                t5461_branches.append({
                    "k_t5461": k,
                    "branch_idx": b_idx,
                    "K_t5461": K,
                    "compat_count": len(compat),
                    "mode": "DIRECT_MBF",
                    "cert": c_dir,
                })
                continue

            stab = get_orb16_k_stabilizer(cols16, pauts16, K)
            if need_core == 1:
                sing_orbs = {}
                for m in compat:
                    best = min(apply_perm(m, pi) for pi in stab)
                    sing_orbs.setdefault(best, []).append(m)
                sing_kills = {}
                for s_rep, s_ms in sorted(sing_orbs.items()):
                    sing_kills[str(s_rep)] = {
                        "rep": s_rep,
                        "orb_size": len(s_ms),
                        "closure": certify_fixed12_mbf6_sieve(pool_mp, fixed_k + [s_rep], P3_AP),
                    }
                t5461_branches.append({
                    "k_t5461": k,
                    "branch_idx": b_idx,
                    "K_t5461": K,
                    "compat_count": len(compat),
                    "mode": "STAB_SINGLETON_MBF6",
                    "singleton_orb_kills": sing_kills,
                })
                continue

            pairs = []
            for i in range(len(compat)):
                m1 = compat[i]
                for j in range(i + 1, len(compat)):
                    m2 = compat[j]
                    if (m1 & m2).bit_count() not in P3_AP["7_7"]:
                        continue
                    inter = m1 & m2
                    if any(((inter & t) == t and cf_k[ti] >= 1) for ti, t in enumerate(TRIPLES_L)):
                        continue
                    pairs.append((m1, m2))
            pair_orbs = {}
            for pr in pairs:
                best = min(tuple(sorted((apply_perm(pr[0], pi), apply_perm(pr[1], pi)))) for pi in stab)
                pair_orbs.setdefault(best, []).append(pr)

            if need_core == 2:
                pair_mbf6_kills = {}
                for p_rep, p_ms in sorted(pair_orbs.items()):
                    pair_mbf6_kills[f"{p_rep[0]}_{p_rep[1]}"] = {
                        "pair": list(p_rep),
                        "orb_size": len(p_ms),
                        "closure": certify_fixed12_mbf6_sieve(pool_mp, fixed_k + list(p_rep), P3_AP),
                    }
                t5461_branches.append({
                    "k_t5461": k,
                    "branch_idx": b_idx,
                    "K_t5461": K,
                    "compat_count": len(compat),
                    "total_pairs": len(pairs),
                    "mode": "STAB_PAIR_MBF6",
                    "pair_mbf6_kills": pair_mbf6_kills,
                })
                continue

            rk_m2 = dict(rk)
            rk_m2[7] -= 2
            p_items = sorted(pair_orbs.items())
            p_certs = pool_mp.map(
                extract_mbf_farkas_job,
                [(fixed_k + list(p_rep), rk_m2, P3_AP, {7: compat}) for p_rep, _ in p_items],
            )
            pair_kills = {}
            surv_pairs = []
            for (p_rep, p_ms), cp in zip(p_items, p_certs):
                if cp is not None:
                    pair_kills[f"{p_rep[0]}_{p_rep[1]}"] = {"pair": list(p_rep), "orb_size": len(p_ms), "cert": cp}
                else:
                    surv_pairs.extend(p_ms)
            adj_c = {m: set() for m in compat}
            for m1, m2 in surv_pairs:
                adj_c[m1].add(m2)
                adj_c[m2].add(m1)
            found_clqs = []

            def bt_clq(cur, cands):
                if len(cur) == need_core:
                    found_clqs.append(tuple(cur))
                    return
                need_more = need_core - len(cur)
                for idx_c, m in enumerate(cands):
                    if len(cands) - idx_c < need_more:
                        break
                    nxt_c = [x for x in cands[idx_c + 1 :] if x in adj_c[m]]
                    if len(nxt_c) >= need_more - 1:
                        bt_clq(cur + [m], nxt_c)

            bt_clq([], sorted(adj_c.keys()))
            rk_done = {6: 7, 5: 1}
            c_certs = pool_mp.map(
                extract_mbf_farkas_job,
                [(fixed_k + list(clq), rk_done, P3_AP, {7: []}) for clq in found_clqs],
            )
            clq_kills = []
            for clq, cc in zip(found_clqs, c_certs):
                require(cc is not None, f"Surviving clique {clq} at k={k} b={b_idx}")
                clq_kills.append({"clique": list(clq), "cert": cc})
            t5461_branches.append({
                "k_t5461": k,
                "branch_idx": b_idx,
                "K_t5461": K,
                "compat_count": len(compat),
                "total_pairs": len(pairs),
                "mode": "PAIR_SIEVE_AND_CLIQUE_MBF",
                "pair_orb_kills": pair_kills,
                "surv_pair_count": len(surv_pairs),
                "clq_kills": clq_kills,
            })

    print(f"[DONE] P3 ORB3[16] closed in {time.time()-t0:.1f}s", flush=True)
    return {
        "profile": P3_STR,
        "orb3_idx": 16,
        "sig3": list(s3),
        "cols3": cols16,
        "killed_4col_orbs": killed4,
        "wave1_5col_kills": wave1_kills,
        "c6_4col_sieve_kills": killed6,
        "pool6_surv_count": len(pool6),
        "joint_iter5_waves": joint_waves,
        "core_non5461_masks": core32,
        "lrat_barriers_used": [
            "fano_orb16_tight77_t5461_kmax8_pure_rup_lrat",
            "fano_orb16_core32_p2_max4_pure_rup_lrat",
        ],
        "t5461_branches": t5461_branches,
    }


def load_orb16_lrat_barriers(here: Path) -> dict:
    candidates = [
        here.parent / "zar14x20_w134_n8eq3_final4_certs_20261212.json.xz",
        here.parent.parent / "zarankiewicz" / "zar14x20_w134_n8eq3_final4_certs_20261212.json.xz",
    ]
    for fp in candidates:
        if fp.is_file():
            d = json.loads(lzma.decompress(fp.read_bytes()).decode("utf-8"))
            return {
                "fano_orb16_tight77_t5461_kmax8_pure_rup_lrat": d["fano_orb16_tight77_t5461_kmax8_pure_rup_lrat"],
                "fano_orb16_core32_p2_max4_pure_rup_lrat": d["fano_orb16_core32_p2_max4_pure_rup_lrat"],
            }
    raise RuntimeError("zar14x20_w134_n8eq3_final4_certs_20261212.json.xz required to embed Pure-RUP LRAT barriers")


def main() -> None:
    t0 = time.time()
    here = Path(__file__).resolve()
    self_raw = here.read_bytes()
    require(36 not in self_raw, "Unexpected byte 36 in generator")
    require(
        not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(self_raw.decode("utf-8")))),
        "Unexpected assert node in generator",
    )
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (here.parent / "zar14x20_w134_n8eq3_p3orb16_p4orb28_certs_20261221.json.xz")
    embedded_lrat = load_orb16_lrat_barriers(here)
    workers = min(int(os.environ.get("ZAR_WORKERS", "4")), 6)
    ckpt_dir = os.environ.get("ZAR_CKPT_DIR", "")
    def run_or_ckpt(name, fn, pool_mp):
        if ckpt_dir:
            cp = Path(ckpt_dir) / f"{name}.json"
            if cp.is_file():
                print(f"[CKPT] Loaded {name} from {cp.name}", flush=True)
                return json.loads(cp.read_text(encoding="utf-8"))
        val = fn(pool_mp, t0)
        if ckpt_dir:
            cp = Path(ckpt_dir) / f"{name}.json"
            cp.parent.mkdir(parents=True, exist_ok=True)
            cp.write_text(json.dumps(val, separators=(",", ":")), encoding="utf-8")
        return val

    with Pool(workers) as pool_mp:
        p4_orb8 = run_or_ckpt("p4_orb8", build_p4_orb8, pool_mp)
        p4_orb2 = run_or_ckpt("p4_orb2", build_p4_orb2, pool_mp)
        p3_orb16 = run_or_ckpt("p3_orb16", build_p3_orb16, pool_mp)

    bundle = {
        "schema_version": "zar14x20_w134_n8eq3_p3orb16_p4orb28_exact_farkas_v1",
        "package_code": "FLEX-202612150740-FDEFA9",
        "author": "Alp Albayrak (Istanbul, Turkiye)",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "upstream_final4_sha256": "6ed3feca0e391dc069ac15e2b441196e5d733b758585c58f50c288aa0196c220",
        "upstream_p3_orb27_sha256": "918a7387bebfd6f71f3630e49bcd7eaf813b45b43ce23aadef49b8257cde254e",
        "upstream_p4_orb7_sha256": "5790ffba9efd65fad53dd1b53de1e21f4bc2dc01ed4ed2fb5cce221430b83c6f",
        "ap_p3": P3_AP,
        "ap_p4": P4_AP,
        "embedded_orb16_pure_rup_lrat": embedded_lrat,
        "closures": {
            "P4_ORB8": p4_orb8,
            "P4_ORB2": p4_orb2,
            "P3_ORB16": p3_orb16,
        },
        "summary": {
            "orbits_closed_this_wave": [
                [P4_STR, 8],
                [P4_STR, 2],
                [P3_STR, 16],
            ],
            "open_n8eq3_pairs_before": 6,
            "open_n8eq3_pairs_after": 3,
            "remaining_open_n8eq3_pairs": [
                [P3_STR, 3],
                [P4_STR, 3],
                [P4_STR, 16],
            ],
            "elapsed_s": round(time.time() - t0, 3),
        },
    }
    raw = json.dumps(bundle, separators=(",", ":")).encode("utf-8")
    require(36 not in raw, "Unexpected byte 36 in bundle JSON")
    xz_raw = lzma.compress(raw, preset=9)
    out_path.write_bytes(xz_raw)
    Path(str(out_path) + '.b64').write_bytes(base64.b64encode(xz_raw) + b'\n')
    sha = hashlib.sha256(xz_raw).hexdigest()
    print(
        f"BUNDLE_READY | Raw={len(raw)} B | XZ={len(xz_raw)} B | SHA256={sha} | elapsed={time.time()-t0:.2f}s",
        flush=True,
    )


if __name__ == "__main__":
    main()
