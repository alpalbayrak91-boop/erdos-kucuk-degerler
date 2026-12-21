#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate exact pure-integer Farkas certificates for the remaining 3 c_max = 7
profiles of Zarankiewicz z(14, 20; 3, 3) at w = 134 via Subset-Pair-MIR
(S-Restricted Pair-Degree Mixed-Integer Rounding) and Canonical-Cached Lazy
k=3 -> k=4 Support Sieving:

  1. 7:14,6:6     : Stage 1 k=2 narrowing + COMPLETE Stage 2 k=3->4 closure of
                    ov(6,6) = 5 (9/9 orbits, narrowing 6_6 to {0,1,2,3,4}).
  2. 7:15,6:4,5:1 : Stage 1 k=2 narrowing + COMPLETE Stage 2 k=3 closure of
                    ov(5,7) = 5 (9/9) and ov(6,7) = 5 (18/18) + 6/17 direct k=3
                    Subset-Pair-MIR closures of ov(7,7) = 5 (including orb[5]).
  3. 7:16,6:2,5:2 : Stage 1 k=2 narrowing + COMPLETE Stage 2 k=3 closure of
                    ov(7,7) = 5 (17/17) + certified boundary-breaking Subset-Pair-MIR
                    k=3->4 closures of PR #70 stalling orbits orb[7] and orb[8].

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: ZAR14X20-W134-CMAX7-REM3-FINAL-20261223
"""
from __future__ import annotations

import base64
import hashlib
import itertools
import json
import lzma
import math
import os
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

R_ROWS = 14
C_COLS = 20
W_TOTAL = 134
COMB = [[math.comb(n, k) for k in range(4)] for n in range(15)]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def mir_vec(um: int, al: int, v_arr: np.ndarray) -> np.ndarray:
    q = v_arr // um
    r = v_arr - q * um
    return q * (um - al) + np.maximum(0, r - al)


def enum_3col_orbits(c1: int, c2: int, c3: int, ap: dict[str, list[int]]) -> list[tuple[int, ...]]:
    orbits = []
    ap12 = set(ap.get(f"{min(c1, c2)}_{max(c1, c2)}", range(15)))
    ap13 = set(ap.get(f"{min(c1, c3)}_{max(c1, c3)}", range(15)))
    ap23 = set(ap.get(f"{min(c2, c3)}_{max(c2, c3)}", range(15)))
    for s7 in range(3):
        for s6 in range(0, min(c1, c2) - s7 + 1):
            if s6 + s7 not in ap12:
                continue
            for s5 in range(0, min(c1, c3) - s7 + 1):
                if s5 + s7 not in ap13:
                    continue
                s4 = c1 - s7 - s6 - s5
                if s4 < 0:
                    continue
                for s3 in range(0, min(c2, c3) - s7 + 1):
                    if s3 + s7 not in ap23:
                        continue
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


def apply_col_perm(
    cs: tuple[int, ...], s_vec: tuple[int, ...], perm: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    k = len(cs)
    cs_out = tuple(cs[perm[p]] for p in range(k))
    s_out = [0] * (1 << k)
    for b, cnt in enumerate(s_vec):
        if cnt == 0:
            continue
        nb = 0
        for p in range(k):
            bit = (b >> (k - 1 - perm[p])) & 1
            nb = (nb << 1) | bit
        s_out[nb] = cnt
    return cs_out, tuple(s_out)


def canonical_kcol_with_perm(
    cs: tuple[int, ...], s_vec: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]:
    k = len(cs)
    order = sorted(range(k), key=lambda i: (-cs[i], i))
    cs_sorted = tuple(cs[i] for i in order)
    groups = []
    i = 0
    while i < k:
        j = i
        while j < k and cs_sorted[j] == cs_sorted[i]:
            j += 1
        groups.append(list(range(i, j)))
        i = j
    group_perms = [list(itertools.permutations(g)) for g in groups]
    best_s = None
    best_perm = None
    for prod in itertools.product(*group_perms):
        p_flat = tuple(order[idx] for grp in prod for idx in grp)
        _, cand_s = apply_col_perm(cs, s_vec, p_flat)
        if best_s is None or cand_s > best_s:
            best_s = cand_s
            best_perm = p_flat
    require(best_s is not None and best_perm is not None, "Canonicalization failed")
    return cs_sorted, best_s, best_perm


def lift_s_vec(s_vec: tuple[int, ...], nz: list[int], vec: tuple[int, ...]) -> tuple[int, ...]:
    k = int(math.log2(len(s_vec)))
    out = [0] * (1 << (k + 1))
    for idx, b in enumerate(nz):
        v = vec[idx]
        c = s_vec[b]
        out[(b << 1) | 0] = c - v
        out[(b << 1) | 1] = v
    return tuple(out)


def build_kcol_subset_mir(
    s_vec: tuple[int, ...],
    rem_c: Counter,
    cs: tuple[int, ...],
    ap: dict[str, list[int]],
    subset_mir: bool = True,
):
    """Build deterministic integer matrix (Aub, bub, Aeq, beq) for Pair24-MIR
    and optional Subset-Pair-MIR (single-cell and fixed-column support/complement
    row subsets S with canonical sorted ordering)."""
    k = len(cs)
    nz = [b for b in range(1 << k) if s_vec[b] > 0]
    knz = len(nz)
    ws = sorted(rem_c.keys())
    require(len(ws) > 0, "Empty remaining weights")
    mw = max(ws)
    pairs = list(itertools.combinations(range(k), 2))
    pm = [
        tuple(idx for idx, b in enumerate(nz) if ((b >> (k - 1 - i)) & 1) and ((b >> (k - 1 - j)) & 1))
        for i, j in pairs
    ]
    col_idxs = [[idx for idx, b in enumerate(nz) if (b >> (k - 1 - i)) & 1] for i in range(k)]
    caps = [s_vec[b] for b in nz]
    vbw: dict[int, list[tuple[int, ...]]] = {w: [] for w in ws}
    vec = [0] * knz
    psums = [0] * len(pairs)
    b2p: list[list[int]] = [[] for _ in range(knz)]
    for pi, p_idxs in enumerate(pm):
        for idx in p_idxs:
            b2p[idx].append(pi)
    suffix_caps = [0] * (knz + 1)
    for i in range(knz - 1, -1, -1):
        suffix_caps[i] = suffix_caps[i + 1] + caps[i]

    def dfs(idx: int, cw: int) -> None:
        if idx == knz:
            if cw in vbw:
                for bi in range(k):
                    ov = sum(vec[i] for i in col_idxs[bi])
                    k1, k2 = (cw, cs[bi]) if cw <= cs[bi] else (cs[bi], cw)
                    kstr = f"{k1}_{k2}"
                    if kstr in ap and ov not in ap[kstr]:
                        return
                vbw[cw].append(tuple(vec))
            return
        if cw + suffix_caps[idx] < ws[0]:
            return
        ub = min(caps[idx], mw - cw)
        for pi in b2p[idx]:
            rem_p = 2 - psums[pi]
            if rem_p < ub:
                ub = rem_p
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
            return None, w, nz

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
        cov = sum(1 for bi in range(k) if all(((b >> (k - 1 - bi)) & 1) for b in br))
        if 2 - cov <= 0:
            continue
        cap = 2 - cov
        ok = True
        ct = Counter(c3)
        for pi, cnt in ct.items():
            if caps[pi] < cnt:
                ok = False
                break
            cap *= COMB[caps[pi]][cnt]
        if not ok:
            continue
        pr = np.ones(nv, dtype=np.int64)
        for pi, cnt in ct.items():
            pr *= Cv[:, pi, cnt]
        if np.any(pr):
            ubr.append(pr)
            bub.append(cap)

    pacts = []
    for ia in range(knz):
        if caps[ia] >= 2:
            pacts.append(((ia, 2),))
        for ib in range(ia + 1, knz):
            pacts.append(((ia, 1), (ib, 1)))

    sorted_subsets: list[tuple[int, ...]] = []
    sub_sums: dict[tuple[int, ...], np.ndarray] = {}
    if subset_mir:
        base_set: set[tuple[int, ...]] = {(ic,) for ic in range(knz)}
        for bi in range(k):
            s_in = tuple(ic for ic in range(knz) if (nz[ic] >> (k - 1 - bi)) & 1)
            s_out = tuple(ic for ic in range(knz) if not ((nz[ic] >> (k - 1 - bi)) & 1))
            if s_in:
                base_set.add(s_in)
            if s_out:
                base_set.add(s_out)
        sorted_subsets = sorted(base_set)
        sub_sums = {
            S_: (Ac[:, S_[0]] if len(S_) == 1 else np.sum(Ac[:, list(S_)], axis=1))
            for S_ in sorted_subsets
        }

    for act in pacts:
        npairs = COMB[caps[act[0][0]]][2] if len(act) == 1 else caps[act[0][0]] * caps[act[1][0]]
        used = sum(cs[bi] - 2 for bi in range(k) if all((nz[i] >> (k - 1 - bi)) & 1 for i, _ in act))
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
                    row_pm = wcol * mir_vec(um, al, deg_m2)
                    if np.any(row_pm):
                        ubr.append(row_pm)
                        bub.append(npairs * (scap // um) * (um - al))
        if subset_mir:
            cell_cov = [
                sum(
                    1
                    for bi in range(k)
                    if all(
                        ((b >> (k - 1 - bi)) & 1)
                        for b in (
                            [nz[act[0][0]], nz[act[0][0]], nz[ic]]
                            if len(act) == 1
                            else [nz[act[0][0]], nz[act[1][0]], nz[ic]]
                        )
                    )
                )
                for ic in range(knz)
            ]
            for S_ in sorted_subsets:
                B = 0
                sub_r = 0
                for ic in S_:
                    rem_rows = caps[ic]
                    for i_act, cnt_act in act:
                        if ic == i_act:
                            rem_rows -= cnt_act
                            sub_r += cnt_act
                    if rem_rows > 0:
                        B += rem_rows * max(0, 2 - cell_cov[ic])
                if B < 2 or B > 12:
                    continue
                s_arr = sub_sums[S_]
                v_arr = np.maximum(0, s_arr - sub_r) if sub_r else s_arr
                vmax = int(v_arr.max())
                for um in (2, 3, 4):
                    al = B % um
                    if al != 0 and B >= um and vmax > al:
                        row_pm = wcol * mir_vec(um, al, v_arr)
                        if np.any(row_pm):
                            ubr.append(row_pm)
                            bub.append(npairs * (B // um) * (um - al))

    Aub = np.array(ubr, dtype=np.int64) if ubr else np.zeros((0, nv), dtype=np.int64)
    bub_a = np.array(bub, dtype=np.int64)
    Aeq = np.zeros((len(ws), nv), dtype=np.int64)
    Aeq[cwi, np.arange(nv)] = 1
    beq_a = np.array([rem_c[w] for w in ws], dtype=np.int64)
    return (Aub, bub_a, Aeq, beq_a, ac, degs), None, nz


def solve_primal(Aub: np.ndarray, bub: np.ndarray, Aeq: np.ndarray, beq: np.ndarray, tl: float | None = 2.0):
    nv = Aub.shape[1]
    opts = {"time_limit": tl} if tl is not None else None
    if Aub.size > 30000:
        return linprog(
            np.zeros(nv),
            A_ub=sp.csc_matrix(Aub.astype(float)),
            b_ub=bub.astype(float),
            A_eq=sp.csc_matrix(Aeq.astype(float)),
            b_eq=beq.astype(float),
            bounds=(0, None),
            method="highs",
            options=opts,
        )
    return linprog(
        np.zeros(nv),
        A_ub=Aub.astype(float),
        b_ub=bub.astype(float),
        A_eq=Aeq.astype(float),
        b_eq=beq.astype(float),
        bounds=(0, None),
        method="highs",
        options=opts,
    )


def extract_farkas(
    A_ub: np.ndarray, b_ub: np.ndarray, A_eq: np.ndarray, b_eq: np.ndarray, skip_primal: bool = False
) -> dict | None:
    m_ub, n_var = A_ub.shape
    m_eq = A_eq.shape[0]
    if not skip_primal:
        rp = solve_primal(A_ub, b_ub, A_eq, b_eq, tl=2.0)
        if rp.status != 2:
            return None
    for i in range(m_ub):
        if int(b_ub[i]) < 0 and int(np.min(A_ub[i])) >= 0:
            return {"y_ub_nz": [[i, 1]], "y_eq": [0] * m_eq, "rhs": int(b_ub[i])}
    c_d = np.concatenate([b_ub.astype(float), b_eq.astype(float)])
    if A_ub.size > 30000:
        A_d = sp.hstack([-sp.csc_matrix(A_ub.T.astype(float)), -sp.csc_matrix(A_eq.T.astype(float))], format="csc")
    else:
        A_d = np.hstack([-A_ub.T.astype(float), -A_eq.T.astype(float)])
    bds_d = [(0.0, 1.0)] * m_ub + [(-1.0, 1.0)] * m_eq
    rd = None
    for eps in (1e-6, 1e-8, 0.0):
        cand = linprog(c_d, A_ub=A_d, b_ub=np.full(n_var, -eps), bounds=bds_d, method="highs")
        if cand.status == 0 and cand.fun < -1e-11:
            rd = cand
            break
    require(rd is not None, "Dual extraction failed on infeasible LP")
    y_raw = rd.x
    for max_den in (1000, 100000, 10000000):
        fracs = [
            Fraction(0)
            if (i < m_ub and val < 1e-11) or abs(val) < 1e-11
            else Fraction(float(val)).limit_denominator(max_den)
            for i, val in enumerate(y_raw)
        ]
        lcm = 1
        for f in fracs:
            lcm = math.lcm(lcm, f.denominator)
        yi = [int(f * lcm) for f in fracs]
        yu = [max(0, v) for v in yi[:m_ub]]
        ye = yi[m_ub:]
        nz_u = [(i, v) for i, v in enumerate(yu) if v > 0]
        lhs = [
            sum(ye[k] * int(A_eq[k, j]) for k in range(m_eq))
            + sum(v * int(A_ub[i, j]) for i, v in nz_u)
            for j in range(n_var)
        ]
        if any(x < 0 for x in lhs):
            for k in range(m_eq):
                cols_k = [j for j in range(n_var) if A_eq[k, j] == 1]
                mn = min((lhs[j] for j in cols_k), default=0)
                if mn < 0:
                    ye[k] += -mn
            lhs = [
                sum(ye[k] * int(A_eq[k, j]) for k in range(m_eq))
                + sum(v * int(A_ub[i, j]) for i, v in nz_u)
                for j in range(n_var)
            ]
        rhs = sum(v * int(b_ub[i]) for i, v in nz_u) + sum(ye[k] * int(b_eq[k]) for k in range(m_eq))
        if rhs < 0 and all(x >= 0 for x in lhs):
            nz_vals = [v for _, v in nz_u] + [abs(v) for v in ye if v != 0]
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
    raise RuntimeError("Failed to rationalize exact Subset-Pair-MIR Farkas vector")


def stage1_narrow(pc: dict[int, int]) -> tuple[dict[str, list[int]], list[dict]]:
    ws = sorted(pc.keys())
    ap = {
        f"{w1}_{w2}": list(range(max(0, w1 + w2 - R_ROWS), min(w1, w2) + 1))
        for i, w1 in enumerate(ws)
        for w2 in ws[i:]
        if not (w1 == w2 and pc[w1] < 2)
    }
    steps = []
    changed = True
    while changed:
        changed = False
        for kstr in sorted(ap.keys()):
            w1, w2 = (int(x) for x in kstr.split("_"))
            rem2 = Counter(pc)
            rem2[w1] -= 1
            rem2[w2] -= 1
            rem2 = Counter({k: v for k, v in rem2.items() if v > 0})
            for ov in list(ap[kstr]):
                s2 = (R_ROWS - w1 - w2 + ov, w2 - ov, w1 - ov, ov)
                pk2, ew2, _ = build_kcol_subset_mir(s2, rem2, (w1, w2), ap, subset_mir=False)
                if ew2 is not None:
                    steps.append({"pair": kstr, "ov": int(ov), "kind": "EMPTY", "empty_weight": int(ew2), "subset_mir": False})
                    ap[kstr].remove(ov)
                    changed = True
                else:
                    fc2 = extract_farkas(pk2[0], pk2[1], pk2[2], pk2[3])
                    if fc2 is not None:
                        steps.append({"pair": kstr, "ov": int(ov), "kind": "FARKAS", "farkas": fc2, "subset_mir": False})
                        ap[kstr].remove(ov)
                        changed = True
    return ap, steps


def certify_orbit_lazy_subset_mir(
    s3: tuple[int, ...],
    cs3: tuple[int, int, int],
    rem3: Counter,
    ap: dict[str, list[int]],
    k4_cache: dict[tuple, tuple[bool, dict | None]],
    max_rounds: int = 20,
) -> dict:
    pk, ew, nz = build_kcol_subset_mir(s3, rem3, cs3, ap, subset_mir=True)
    if ew is not None:
        return {"s3": list(s3), "kind": "DIRECT_EMPTY", "empty_weight": int(ew), "subset_mir": True}
    Aub, bub, Aeq, beq, ac, degs = pk
    fc_direct = extract_farkas(Aub, bub, Aeq, beq)
    if fc_direct is not None:
        return {"s3": list(s3), "kind": "DIRECT_FARKAS", "farkas": fc_direct, "subset_mir": True}

    active = np.ones(len(ac), dtype=bool)
    forbidden_list: list[list] = []
    rem_ws = sorted(rem3.keys())

    for _rnd in range(1, max_rounds + 1):
        idx_map = np.flatnonzero(active)
        if len(idx_map) == 0:
            return {
                "s3": list(s3),
                "kind": "LAZY_K3_K4_EMPTY",
                "subset_mir": True,
                "forbidden_children": forbidden_list,
                "empty_weight": int(rem_ws[0]),
            }
        for wi, w in enumerate(rem_ws):
            if int(np.sum(Aeq[wi, idx_map])) == 0:
                return {
                    "s3": list(s3),
                    "kind": "LAZY_K3_K4_EMPTY",
                    "subset_mir": True,
                    "forbidden_children": forbidden_list,
                    "empty_weight": int(w),
                }
        res = solve_primal(Aub[:, idx_map], bub, Aeq[:, idx_map], beq, tl=3.0)
        if res.status == 2:
            fc_final = extract_farkas(Aub[:, idx_map], bub, Aeq[:, idx_map], beq, skip_primal=True)
            require(fc_final is not None, f"Final k=3 Farkas failed on {s3}")
            return {
                "s3": list(s3),
                "kind": "LAZY_K3_K4_FARKAS",
                "subset_mir": True,
                "forbidden_children": forbidden_list,
                "farkas": fc_final,
            }
        require(res.status == 0, f"Unexpected LP status {res.status} on {s3}")
        supp = [int(idx_map[k]) for k, val in enumerate(res.x) if val > 1e-7]
        newly = 0
        for i in supp:
            w4, vec4 = degs[i], ac[i]
            s4 = lift_s_vec(s3, nz, vec4)
            cs4_c, s4_c, perm = canonical_kcol_with_perm(cs3 + (w4,), s4)
            ck = (cs4_c, s4_c)
            if ck in k4_cache:
                dead, _cert = k4_cache[ck]
            else:
                rem4 = Counter(rem3)
                rem4[w4] -= 1
                rem4 = Counter({k: v for k, v in rem4.items() if v > 0})
                # Try fast plain Pair24-MIR first, then Subset-Pair-MIR
                pk4, ew4, _ = build_kcol_subset_mir(s4_c, rem4, cs4_c, ap, subset_mir=False)
                if ew4 is not None:
                    dead, _cert = True, {"kind": "EMPTY", "empty_weight": int(ew4), "subset_mir": False}
                else:
                    r4 = solve_primal(pk4[0], pk4[1], pk4[2], pk4[3], tl=0.8)
                    if r4.status == 2:
                        fc4 = extract_farkas(pk4[0], pk4[1], pk4[2], pk4[3], skip_primal=True)
                        dead, _cert = True, {"kind": "FARKAS", "farkas": fc4, "subset_mir": False}
                    else:
                        pk4s, ew4s, _ = build_kcol_subset_mir(s4_c, rem4, cs4_c, ap, subset_mir=True)
                        if ew4s is not None:
                            dead, _cert = True, {"kind": "EMPTY", "empty_weight": int(ew4s), "subset_mir": True}
                        else:
                            r4s = solve_primal(pk4s[0], pk4s[1], pk4s[2], pk4s[3], tl=1.5)
                            if r4s.status == 2:
                                fc4s = extract_farkas(pk4s[0], pk4s[1], pk4s[2], pk4s[3], skip_primal=True)
                                dead, _cert = True, {"kind": "FARKAS", "farkas": fc4s, "subset_mir": True}
                            else:
                                dead, _cert = False, None
                k4_cache[ck] = (dead, _cert)
            if dead:
                active[i] = False
                forbidden_list.append([int(i), list(cs4_c), list(s4_c), list(perm)])
                newly += 1
        require(newly > 0, f"Lazy Subset-Pair-MIR stalled on {s3}")
    raise RuntimeError(f"Lazy Subset-Pair-MIR exceeded max_rounds on {s3}")


def main() -> None:
    t_all = time.time()
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("zar14x20_w134_cmax7_rem3_subset_mir_certs_20261223.json.xz.b64")
    profiles_out = []

    # --- Profile 1: 7:14,6:6 -> Stage 1 + COMPLETE Stage 2 ov(6,6)=5 closure (9/9) ---
    t0 = time.time()
    pc_p3 = {7: 14, 6: 6}
    ap_p3, st1_p3 = stage1_narrow(pc_p3)
    orbs_p3_66 = [s for s in enum_3col_orbits(6, 6, 6, ap_p3) if s[6] + s[7] == 5]
    rem_p3_66 = Counter({7: 14, 6: 3})
    k4_cache_p3: dict[tuple, tuple[bool, dict | None]] = {}
    orb_recs_p3 = [certify_orbit_lazy_subset_mir(s3, (6, 6, 6), rem_p3_66, ap_p3, k4_cache_p3) for s3 in orbs_p3_66]
    used_k4_p3 = {}
    for rec in orb_recs_p3:
        for _, cs4_l, s4_l, _ in rec.get("forbidden_children", []):
            ck = (tuple(cs4_l), tuple(s4_l))
            if ck not in used_k4_p3:
                used_k4_p3[ck] = k4_cache_p3[ck][1]
    ap_p3_after = {k: list(v) for k, v in ap_p3.items()}
    ap_p3_after["6_6"].remove(5)
    profiles_out.append({
        "profile": "7:14,6:6",
        "counts": {str(k): v for k, v in pc_p3.items()},
        "stage1_k2_narrowing": st1_p3,
        "ap_after_stage1": ap_p3,
        "stage2_complete_eliminations": [{
            "pair": "6_6",
            "ov": 5,
            "w3": 6,
            "cs3": [6, 6, 6],
            "orbits": orb_recs_p3,
            "k4_certs": [
                {"cs4": list(ck[0]), "s4": list(ck[1]), "cert": cert}
                for ck, cert in sorted(used_k4_p3.items())
            ],
        }],
        "ap_after_stage2": ap_p3_after,
        "certified_partial_orbits": [],
    })
    print(f"[7:14,6:6] ov(6,6)=5 CLOSED 9/9 (unique_k4={len(used_k4_p3)}) in {time.time()-t0:.2f}s", flush=True)

    # --- Profile 2: 7:15,6:4,5:1 -> Stage 1 + COMPLETE ov(5,7)=5 (9/9) & ov(6,7)=5 (18/18) + 6 direct k=3 ov(7,7)=5 ---
    t0 = time.time()
    pc_p2 = {7: 15, 6: 4, 5: 1}
    ap_p2, st1_p2 = stage1_narrow(pc_p2)
    st2_p2 = []
    for pair, w3 in [("5_7", 6), ("6_7", 6)]:
        w1, w2 = (int(x) for x in pair.split("_"))
        rem_ov = Counter(pc_p2)
        rem_ov[w1] -= 1
        rem_ov[w2] -= 1
        rem_ov[w3] -= 1
        rem_ov = Counter({k: v for k, v in rem_ov.items() if v > 0})
        orbs_ov = [s for s in enum_3col_orbits(w1, w2, w3, ap_p2) if s[6] + s[7] == 5]
        recs = []
        for s3 in orbs_ov:
            pk, ew, _ = build_kcol_subset_mir(s3, rem_ov, (w1, w2, w3), ap_p2, subset_mir=False)
            if ew is not None:
                recs.append({"s3": list(s3), "kind": "DIRECT_EMPTY", "empty_weight": int(ew), "subset_mir": False})
            else:
                fc = extract_farkas(pk[0], pk[1], pk[2], pk[3])
                require(fc is not None, f"7:15,6:4,5:1 {pair}=5 failed on {s3}")
                recs.append({"s3": list(s3), "kind": "DIRECT_FARKAS", "farkas": fc, "subset_mir": False})
        st2_p2.append({"pair": pair, "ov": 5, "w3": w3, "cs3": [w1, w2, w3], "orbits": recs, "k4_certs": []})
        ap_p2[pair].remove(5)
    # Direct k=3 Subset-Pair-MIR on ov(7,7)=5 (closes 6/17 including orb[5] = (4,1,0,2,0,2,5,0)!)
    orbs_p2_77 = [s for s in enum_3col_orbits(7, 7, 5, ap_p2) if s[6] + s[7] == 5]
    rem_p2_77 = Counter({7: 13, 6: 4})
    partial_p2 = []
    for idx, s3 in enumerate(orbs_p2_77):
        pk, ew, _ = build_kcol_subset_mir(s3, rem_p2_77, (7, 7, 5), ap_p2, subset_mir=True)
        if ew is not None:
            partial_p2.append({"label": f"ov77_5_orb{idx}", "cs3": [7, 7, 5], "s3": list(s3), "kind": "DIRECT_EMPTY", "empty_weight": int(ew), "subset_mir": True})
        else:
            fc = extract_farkas(pk[0], pk[1], pk[2], pk[3])
            if fc is not None:
                partial_p2.append({"label": f"ov77_5_orb{idx}", "cs3": [7, 7, 5], "s3": list(s3), "kind": "DIRECT_FARKAS", "farkas": fc, "subset_mir": True})
    profiles_out.append({
        "profile": "7:15,6:4,5:1",
        "counts": {str(k): v for k, v in pc_p2.items()},
        "stage1_k2_narrowing": st1_p2,
        "ap_after_stage1": {k: list(v) for k, v in ap_p2.items()},
        "stage2_complete_eliminations": st2_p2,
        "ap_after_stage2": {k: list(v) for k, v in ap_p2.items()},
        "certified_partial_orbits": partial_p2,
        "partial_k4_certs": [],
    })
    print(f"[7:15,6:4,5:1] ov(5,7)=5 (9/9) + ov(6,7)=5 (18/18) + {len(partial_p2)}/17 direct ov(7,7)=5 in {time.time()-t0:.2f}s", flush=True)

    # --- Profile 3: 7:16,6:2,5:2 -> Stage 1 + COMPLETE ov(7,7)=5 (17/17) + boundary-breaking orb[7], orb[8] ---
    t0 = time.time()
    pc_p1 = {7: 16, 6: 2, 5: 2}
    ap_p1, st1_p1 = stage1_narrow(pc_p1)
    orbs_p1_77 = [s for s in enum_3col_orbits(7, 7, 6, ap_p1) if s[6] + s[7] == 5]
    rem_p1_77 = Counter({7: 14, 6: 1, 5: 2})
    recs_p1_77 = []
    for s3 in orbs_p1_77:
        pk, ew, _ = build_kcol_subset_mir(s3, rem_p1_77, (7, 7, 6), ap_p1, subset_mir=False)
        if ew is not None:
            recs_p1_77.append({"s3": list(s3), "kind": "DIRECT_EMPTY", "empty_weight": int(ew), "subset_mir": False})
        else:
            fc = extract_farkas(pk[0], pk[1], pk[2], pk[3])
            require(fc is not None, f"7:16,6:2,5:2 ov(7,7)=5 failed on {s3}")
            recs_p1_77.append({"s3": list(s3), "kind": "DIRECT_FARKAS", "farkas": fc, "subset_mir": False})
    ap_p1_after = {k: list(v) for k, v in ap_p1.items()}
    ap_p1_after["7_7"].remove(5)
    # Certify boundary-breaking stalling orbits orb[7] and orb[8] of (6,6,5) via lazy Subset-Pair-MIR!
    orbs_p1_665 = enum_3col_orbits(6, 6, 5, ap_p1_after)
    rem_p1_665 = Counter({7: 16, 5: 1})
    k4_cache_p1: dict[tuple, tuple[bool, dict | None]] = {}
    partial_p1 = []
    for idx in (7, 8):
        rec = certify_orbit_lazy_subset_mir(orbs_p1_665[idx], (6, 6, 5), rem_p1_665, ap_p1_after, k4_cache_p1)
        rec["label"] = f"base665_stalling_orb{idx}"
        rec["cs3"] = [6, 6, 5]
        partial_p1.append(rec)
    used_k4_p1 = {}
    for rec in partial_p1:
        for _, cs4_l, s4_l, _ in rec.get("forbidden_children", []):
            ck = (tuple(cs4_l), tuple(s4_l))
            if ck not in used_k4_p1:
                used_k4_p1[ck] = k4_cache_p1[ck][1]
    profiles_out.append({
        "profile": "7:16,6:2,5:2",
        "counts": {str(k): v for k, v in pc_p1.items()},
        "stage1_k2_narrowing": st1_p1,
        "ap_after_stage1": ap_p1,
        "stage2_complete_eliminations": [{
            "pair": "7_7",
            "ov": 5,
            "w3": 6,
            "cs3": [7, 7, 6],
            "orbits": recs_p1_77,
            "k4_certs": [],
        }],
        "ap_after_stage2": ap_p1_after,
        "certified_partial_orbits": partial_p1,
        "partial_k4_certs": [
            {"cs4": list(ck[0]), "s4": list(ck[1]), "cert": cert}
            for ck, cert in sorted(used_k4_p1.items())
        ],
    })
    print(f"[7:16,6:2,5:2] ov(7,7)=5 (17/17) + stalling orb[7],orb[8] CLOSED (unique_k4={len(used_k4_p1)}) in {time.time()-t0:.2f}s", flush=True)

    bundle = {
        "schema": "zar14x20_w134_cmax7_rem3_subset_mir_v1",
        "package": "ZAR14X20-W134-CMAX7-REM3-FINAL-20261223",
        "author": "Alp Albayrak (ORCID 0009-0008-9737-4477)",
        "problem": {"R": R_ROWS, "C": C_COLS, "w": W_TOTAL, "s": 3, "t": 3},
        "subset_mir_params": {"max_B": 12, "moduli": [2, 3, 4], "subset_family": "single_cells_plus_fixed_col_support_and_complement"},
        "profiles": profiles_out,
    }
    raw_json = json.dumps(bundle, separators=(",", ":")).encode("utf-8")
    comp = lzma.compress(raw_json, preset=6)
    b64 = base64.b64encode(comp).decode("ascii")
    out_path.write_text(b64 + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "status": "GENERATED_OK",
                "elapsed_s": round(time.time() - t_all, 3),
                "json_bytes": len(raw_json),
                "b64_bytes": len(b64) + 1,
                "file_sha256": hashlib.sha256((b64 + "\n").encode("ascii")).hexdigest(),
                "out_path": str(out_path),
            },
            indent=2,
        ),
        flush=True,
    )


if __name__ == "__main__":
    main()
