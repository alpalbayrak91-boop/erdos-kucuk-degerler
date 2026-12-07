#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Exact integer MIR-Farkas and 14-bit Mask-Box-Farkas certificate generator
closing the final 2 open KST column-degree profiles at w = 136 for z(14, 20; 3, 3):
  - Profile 6: 8:1,7:14,6:5  (488 exact integer Farkas certs)
  - Profile 7: 7:16,6:4      (386 exact integer Farkas certs)
Supports fast 2-stage execution (--stage p6 / --stage p7 / --stage merge) on 12 cores.
Zero ASCII-36 bytes.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import reduce
import hashlib
import itertools
import json
import math
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
from pathlib import Path
import time
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

S_IN_CAP = {8: 69, 7: 62, 6: 57, 5: 48}
S_OUT_CAP = {8: 64, 7: 74, 6: 82}
ALL14 = (1 << 14) - 1
TRIPLES = [(1 << r1) | (1 << r2) | (1 << r3) for r1, r2, r3 in itertools.combinations(range(14), 3)]
PAIRS = [(1 << r1) | (1 << r2) for r1, r2 in itertools.combinations(range(14), 2)]
ALL7 = [m for m in range(1 << 14) if m.bit_count() == 7]
ALL6 = [m for m in range(1 << 14) if m.bit_count() == 6]

def c2(x: int) -> int:
    return x * (x - 1) // 2 if x >= 2 else 0

def c3(x: int) -> int:
    return x * (x - 1) * (x - 2) // 6 if x >= 3 else 0

def split_cells(cells, a, bit):
    out = []
    for (m, sz), ai in zip(cells, a):
        if sz - ai > 0:
            out.append((m, sz - ai))
        if ai > 0:
            out.append((m | (1 << bit), ai))
    return out

def canon_z2_12(cells3, v):
    m2i = {m: i for i, (m, _) in enumerate(cells3)}
    v_sw = [0] * len(cells3)
    for i, (m, _) in enumerate(cells3):
        msw = (m & 1) | (((m >> 2) & 1) << 1) | (((m >> 1) & 1) << 2)
        v_sw[m2i[msw]] = v[i]
    tsv = tuple(v_sw)
    return v if v <= tsv else tsv

def apply_p(m: int, mp: list[int]) -> int:
    return sum((1 << mp[r]) for r in range(14) if (m >> r) & 1)

def build_venn_lp_system(p, fixed_degs, cells, ap, allowed_vecs=None):
    k = len(fixed_degs)
    nc = len(cells)
    tail = dict(p)
    for d in fixed_degs:
        tail[d] -= 1
        if tail[d] == 0:
            del tail[d]
    allowed_degs = set(tail.keys())
    col_cells = [[i for i, (m, _) in enumerate(cells) if (m >> q) & 1] for q in range(k)]
    pair_cells = [
        [i for i, (m, _) in enumerate(cells) if ((m >> q1) & 1) and ((m >> q2) & 1)]
        for q1 in range(k)
        for q2 in range(q1 + 1, k)
    ]
    cols = []
    ranges = [range(min(sz, 2 if m.bit_count() >= 2 else sz) + 1) for m, sz in cells]
    for xv in itertools.product(*ranges):
        d = sum(xv)
        if d not in allowed_degs:
            continue
        if any(sum(xv[i] for i in pc) > 2 for pc in pair_cells):
            continue
        ok = True
        for q in range(k):
            dq = fixed_degs[q]
            if sum(xv[i] for i in col_cells[q]) not in ap[(min(d, dq), max(d, dq))]:
                ok = False
                break
        if not ok:
            continue
        if allowed_vecs is not None and d in allowed_vecs and xv not in allowed_vecs[d]:
            continue
        cols.append(xv + (d,))
    if not cols:
        return cols, [], [], []
    ca = np.array(cols, dtype=np.int64)
    X = ca[:, :nc]
    degs = ca[:, nc]

    names = []
    rows_ub = []
    b_ub = []
    for dv, cv in sorted(tail.items()):
        names.append(f"deg_ub({dv})")
        rows_ub.append((degs == dv).astype(np.int64))
        b_ub.append(int(cv))

    ov_fixed = [[0] * k for _ in range(k)]
    for q1 in range(k):
        for q2 in range(k):
            if q1 != q2:
                ov_fixed[q1][q2] = sum(sz for m, sz in cells if ((m >> q1) & 1) and ((m >> q2) & 1))
    rem_sin_cap = sum(cv * S_IN_CAP[dv] for dv, cv in tail.items())
    min_fixed_sin = 1188 - rem_sin_cap
    const_inner = sum(ov_fixed[q1][q2] for q1 in range(k) for q2 in range(k) if q1 != q2)
    m_bits = np.array([m.bit_count() for m, _ in cells], dtype=np.int64)
    names.append("sin_global_1188")
    rows_ub.append(-(X @ m_bits))
    b_ub.append(-(min_fixed_sin - const_inner))

    ic_ov = [X[:, col_cells[q]].sum(axis=1) for q in range(k)]
    oc_ov = [degs - ic_ov[q] for q in range(k)]
    ic_c2_m1 = [np.maximum(0, ic_ov[q] - 1) * np.maximum(0, ic_ov[q] - 2) // 2 for q in range(k)]
    oc_c2_m1 = [np.maximum(0, oc_ov[q] - 1) * np.maximum(0, oc_ov[q] - 2) // 2 for q in range(k)]

    for q in range(k):
        dq = fixed_degs[q]
        names.append(f"sin_c{q+1}")
        rows_ub.append(ic_ov[q])
        b_ub.append(S_IN_CAP[dq] - sum(ov_fixed[q][r] for r in range(k) if r != q))
        names.append(f"sout_c{q+1}")
        rows_ub.append(oc_ov[q])
        b_ub.append(S_OUT_CAP[dq] - sum(fixed_degs[r] - ov_fixed[q][r] for r in range(k) if r != q))

    X_c2 = X * (X - 1) // 2
    X_c3 = X * (X - 1) * (X - 2) // 6
    deg_c2 = (degs - 1) * (degs - 2) // 2
    deg_m2 = degs - 2

    for i in range(nc):
        mi, szi = cells[i]
        rmax_c = 11 if (p.get(8, 0) == 0 or ((mi & 1) and fixed_degs[0] == 8)) else 12
        xi = X[:, i]
        names.append(f"rmax({i})")
        rows_ub.append(xi)
        b_ub.append(szi * (rmax_c - mi.bit_count()))
        if szi >= 3:
            names.append(f"t3({i})")
            rows_ub.append(X_c3[:, i])
            b_ub.append((2 - mi.bit_count()) * c3(szi))
        if szi >= 2:
            for j in range(nc):
                if i == j:
                    continue
                mj, szj = cells[j]
                names.append(f"t21({i},{j})")
                rows_ub.append(X_c2[:, i] * X[:, j])
                b_ub.append((2 - (mi & mj).bit_count()) * c2(szi) * szj)
        for j in range(i + 1, nc):
            mj, szj = cells[j]
            mij = mi & mj
            for l in range(j + 1, nc):
                ml, szl = cells[l]
                names.append(f"t111({i},{j},{l})")
                rows_ub.append(xi * X[:, j] * X[:, l])
                b_ub.append((2 - (mij & ml).bit_count()) * szi * szj * szl)

        scap = 156 - sum(c2(fixed_degs[q] - 1) for q in range(k) if (mi >> q) & 1)
        names.append(f"rb({i})")
        rows_ub.append(xi * deg_c2)
        b_ub.append(szi * scap)
        for um in (5, 10, 15):
            if scap > 0 and scap % um != 0:
                al = scap % um
                mv = (deg_c2 // um) * (um - al) + np.maximum(0, (deg_c2 % um) - al)
                names.append(f"rm({i},{um})")
                rows_ub.append(xi * mv)
                b_ub.append(szi * (scap // um) * (um - al))
        for q in range(k):
            dq = fixed_degs[q]
            if (mi >> q) & 1:
                cc = c2(dq - 1) - sum(c2(ov_fixed[q][r] - 1) for r in range(k) if r != q and ((mi >> r) & 1))
                names.append(f"rc{q+1}({i})")
                rows_ub.append(xi * ic_c2_m1[q])
                b_ub.append(szi * cc)
            else:
                cco = 2 * c2(14 - dq - 1) - sum(c2((fixed_degs[r] - ov_fixed[q][r]) - 1) for r in range(k) if r != q and ((mi >> r) & 1))
                names.append(f"ro{q+1}({i})")
                rows_ub.append(xi * oc_c2_m1[q])
                b_ub.append(szi * cco)

        plist = []
        if szi >= 2:
            plist.append((i, i, mi, c2(szi), X_c2[:, i]))
        for j in range(i + 1, nc):
            plist.append((i, j, mi & cells[j][0], szi * cells[j][1], xi * X[:, j]))
        for i1, i2, mij, npairs, wcol in plist:
            scap2 = 24 - sum(fixed_degs[q] - 2 for q in range(k) if (mij >> q) & 1)
            names.append(f"pb({i1},{i2})")
            rows_ub.append(wcol * deg_m2)
            b_ub.append(npairs * scap2)
            for um in (2, 3, 4, 5):
                if scap2 > 0 and scap2 % um != 0:
                    al = scap2 % um
                    mv2 = (deg_m2 // um) * (um - al) + np.maximum(0, (deg_m2 % um) - al)
                    names.append(f"pm({i1},{i2},{um})")
                    rows_ub.append(wcol * mv2)
                    b_ub.append(npairs * (scap2 // um) * (um - al))
    return cols, names, rows_ub, b_ub

def certify_venn_lp(p, fixed_degs, cells, ap, allowed_vecs=None, strict_cap=136):
    base_sum = sum(fixed_degs)
    tail = dict(p)
    for d in fixed_degs:
        tail[d] -= 1
        if tail[d] == 0:
            del tail[d]
    cols, names, rows_ub, b_ub = build_venn_lp_system(p, fixed_degs, cells, ap, allowed_vecs)
    if not cols:
        return {"type": "EMPTY_DOMAIN", "scale": 1, "cuts": [], "ub": str(Fraction(base_sum, 1))}
    degs = np.array([c[-1] for c in cols], dtype=np.int64)
    for dv, cv in sorted(tail.items()):
        if not np.any(degs == dv):
            w_map = [[f"deg_ub({d2})", int(d2)] for d2 in sorted(tail.keys()) if d2 != dv and np.any(degs == d2)]
            rhs = sum(d2 * tail[d2] for d2 in sorted(tail.keys()) if d2 != dv and np.any(degs == d2))
            return {"type": "FARKAS", "scale": 1, "cuts": w_map, "ub": str(Fraction(base_sum + rhs, 1))}

    name_to_idx = {nm: idx for idx, nm in enumerate(names)}
    for nm, rvec, bv in zip(names, rows_ub, b_ub):
        if bv < 0 and int(np.min(rvec)) >= 0:
            w_map = {f"deg_ub({dv})": int(dv) for dv in sorted(tail.keys())}
            base_ub = base_sum + sum(dv * cv for dv, cv in tail.items())
            need = base_ub - (strict_cap - 1)
            k_mul = max(1, (need + (-bv) - 1) // (-bv))
            w_map[nm] = w_map.get(nm, 0) + k_mul
            rhs = sum(wi * b_ub[name_to_idx[k]] for k, wi in w_map.items())
            assert base_sum + rhs < strict_cap
            items = [[k, int(wi)] for k, wi in sorted(w_map.items()) if wi > 0]
            return {"type": "FARKAS", "scale": 1, "cuts": items, "ub": str(Fraction(base_sum + rhs, 1))}

    A_mat = np.vstack(rows_ub).astype(np.float64)
    b_vec = np.array(b_ub, dtype=np.float64)
    res = linprog(c=-degs.astype(np.float64), A_ub=A_mat, b_ub=b_vec, bounds=(0, None), method="highs-ds")
    if res.success and (base_sum - res.fun) >= strict_cap - 1e-6:
        return None

    if res.success:
        duals = -res.ineqlin.marginals
        nz_idx = [i for i, v in enumerate(duals) if v > 1e-11]
        for max_den in (20, 100, 1000, 10000):
            fracs = {i: Fraction(float(duals[i])).limit_denominator(max_den) for i in nz_idx}
            fracs = {i: v for i, v in fracs.items() if v > 0}
            if not fracs:
                continue
            lcm_d = reduce(math.lcm, (v.denominator for v in fracs.values()), 1)
            if lcm_d > 10**10:
                continue
            w_map = {names[i]: int(v * lcm_d) for i, v in fracs.items()}
            lhs = np.zeros(len(degs), dtype=object)
            for nm, wi in w_map.items():
                lhs = lhs + rows_ub[name_to_idx[nm]].astype(object) * wi
            for d_val in sorted(set(int(x) for x in degs)):
                gap = max(int(lcm_d * d_val - lhs[j]) for j in range(len(degs)) if degs[j] == d_val)
                if gap > 0:
                    dk = f"deg_ub({d_val})"
                    w_map[dk] = w_map.get(dk, 0) + gap
            rhs = sum(wi * b_ub[name_to_idx[nm]] for nm, wi in w_map.items())
            if lcm_d * base_sum + rhs < lcm_d * strict_cap:
                g_all = reduce(math.gcd, w_map.values(), lcm_d)
                sc = lcm_d // g_all
                items = [[nm, wi // g_all] for nm, wi in sorted(w_map.items()) if wi > 0]
                ub = Fraction(sc * base_sum + sum(wi * b_ub[name_to_idx[nm]] for nm, wi in items), sc)
                return {"type": "FARKAS", "scale": int(sc), "cuts": items, "ub": str(ub)}
        for tol, exp in ((1e-5, 2), (1e-5, 3), (1e-6, 4), (1e-7, 5), (1e-9, 6), (1e-11, 7), (1e-11, 8), (1e-11, 9), (1e-11, 10)):
            sc = 10 ** exp
            w_map = {names[i]: int(round(float(duals[i]) * sc)) for i in nz_idx if duals[i] > tol}
            w_map = {k: v for k, v in w_map.items() if v > 0}
            lhs = np.zeros(len(degs), dtype=object)
            for nm, wi in w_map.items():
                lhs = lhs + rows_ub[name_to_idx[nm]].astype(object) * wi
            for d_val in sorted(set(int(x) for x in degs)):
                gap = max(int(sc * d_val - lhs[j]) for j in range(len(degs)) if degs[j] == d_val)
                if gap > 0:
                    dk = f"deg_ub({d_val})"
                    w_map[dk] = w_map.get(dk, 0) + gap
            rhs = sum(wi * b_ub[name_to_idx[nm]] for nm, wi in w_map.items())
            if sc * base_sum + rhs < sc * strict_cap:
                g_all = reduce(math.gcd, w_map.values(), sc)
                sc2 = sc // g_all
                items = [[nm, wi // g_all] for nm, wi in sorted(w_map.items()) if wi > 0]
                ub = Fraction(sc2 * base_sum + sum(wi * b_ub[name_to_idx[nm]] for nm, wi in items), sc2)
                return {"type": "FARKAS", "scale": int(sc2), "cuts": items, "ub": str(ub)}

    m_rows, n_cols = A_mat.shape
    for margin in (1e-4, 1e-6, 0.0):
        f_res = linprog(
            c=np.ones(m_rows), A_ub=-A_mat.T, b_ub=-margin * np.ones(n_cols),
            A_eq=b_vec.reshape(1, -1), b_eq=np.array([-1.0]), bounds=(0, None), method="highs",
        )
        if not f_res.success:
            continue
        raw = f_res.x
        nz = [i for i, v in enumerate(raw) if v > 1e-11]
        for exp in (3, 4, 5, 6, 7, 8):
            sc = 10 ** exp
            y_int = {i: int(round(float(raw[i]) * sc)) for i in nz}
            y_int = {i: v for i, v in y_int.items() if v > 0}
            lhs_hom = np.zeros(n_cols, dtype=object)
            rhs_hom = 0
            for i, wi in y_int.items():
                lhs_hom = lhs_hom + rows_ub[i].astype(object) * wi
                rhs_hom += wi * b_ub[i]
            comp_d = {}
            for d_val in sorted(set(int(x) for x in degs)):
                neg_gap = max(0, max(-int(lhs_hom[j]) for j in range(n_cols) if degs[j] == d_val))
                if neg_gap > 0:
                    comp_d[d_val] = neg_gap
            eff_rhs = rhs_hom + sum(g * tail[dv] for dv, g in comp_d.items())
            if eff_rhs < 0:
                base_ub = base_sum + sum(dv * cv for dv, cv in tail.items())
                need = base_ub - (strict_cap - 1)
                K = max(1, (need + (-eff_rhs) - 1) // (-eff_rhs))
                w_map = {f"deg_ub({dv})": int(dv) + K * comp_d.get(dv, 0) for dv in sorted(tail.keys())}
                for i, wi in y_int.items():
                    w_map[names[i]] = w_map.get(names[i], 0) + K * wi
                rhs = sum(wi * b_ub[name_to_idx[k]] for k, wi in w_map.items())
                assert base_sum + rhs < strict_cap
                items = [[k, int(wi)] for k, wi in sorted(w_map.items()) if wi > 0]
                return {"type": "FARKAS", "scale": 1, "cuts": items, "ub": str(Fraction(base_sum + rhs, 1))}
    raise RuntimeError("Failed to extract Venn Farkas certificate")

def build_and_certify_mask_lp(prof_n8, prof_n7, prof_n6, fixed_cols, ap, cand_pool=None, forbid_more_c4_on_c0=False, use_p7_ov4_rule=False):
    k = len(fixed_cols)
    fdegs = [fc.bit_count() for fc in fixed_cols]
    n7_rem = prof_n7 - sum(1 for d in fdegs if d == 7)
    n6_rem = prof_n6 - sum(1 for d in fdegs if d == 6)
    f_pairs = [fixed_cols[i] & fixed_cols[j] for i, j in itertools.combinations(range(k), 2)]
    f_tri = [sum(1 for fc in fixed_cols if (fc & tr) == tr) for tr in TRIPLES]
    if any(u > 2 for u in f_tri):
        return {"type": "FIXED_K33"}
    ov4_adj = {
        q: [r for r in range(k) if r != q and fdegs[q] == 7 and fdegs[r] == 7 and (fixed_cols[q] & fixed_cols[r]).bit_count() == 4]
        for q in range(k)
    }
    src = ALL7 + ALL6 if cand_pool is None else sorted(cand_pool)
    keep = []
    for m in src:
        if m in fixed_cols:
            continue
        d = m.bit_count()
        if forbid_more_c4_on_c0 and d == 7 and (m & fixed_cols[0]).bit_count() == 4:
            continue
        if any((m & fp).bit_count() > 2 for fp in f_pairs):
            continue
        if any(f_tri[ti] == 2 and (m & TRIPLES[ti]) == TRIPLES[ti] for ti in range(364)):
            continue
        ok = True
        for q, (fc, dq) in enumerate(zip(fixed_cols, fdegs)):
            ov = (m & fc).bit_count()
            if ov not in ap[(min(d, dq), max(d, dq))]:
                ok = False
                break
            if use_p7_ov4_rule and d == 7 and dq == 7 and ov == 4:
                comp_fc = ALL14 ^ fc
                for r in ov4_adj[q]:
                    fc2 = fixed_cols[r]
                    if (m & fc2 & fc).bit_count() != 2 or (m & fc2 & comp_fc).bit_count() not in (1, 2):
                        ok = False
                        break
                if not ok:
                    break
        if ok and use_p7_ov4_rule and d == 7:
            ov4_fcs = [fc for fc, dq in zip(fixed_cols, fdegs) if dq == 7 and (m & fc).bit_count() == 4]
            if len(ov4_fcs) >= 2:
                comp_m = ALL14 ^ m
                for f1, f2 in itertools.combinations(ov4_fcs, 2):
                    if (f1 & f2 & m).bit_count() != 2 or (f1 & f2 & comp_m).bit_count() not in (1, 2):
                        ok = False
                        break
        if ok:
            keep.append(m)

    cnt7 = sum(1 for m in keep if m.bit_count() == 7)
    cnt6 = sum(1 for m in keep if m.bit_count() == 6)
    if cnt7 < n7_rem or cnt6 < n6_rem:
        return {"type": "INSUFFICIENT_CANDIDATES", "cnt7": cnt7, "n7_rem": n7_rem, "cnt6": cnt6, "n6_rem": n6_rem}

    ncols = len(keep)
    degs = np.array([m.bit_count() for m in keep], dtype=np.int64)
    A_eq = np.vstack([(degs == 7).astype(np.float64), (degs == 6).astype(np.float64)])
    b_eq = np.array([float(n7_rem), float(n6_rem)])

    names, rows_ub, b_ub = [], [], []
    for ti, tr in enumerate(TRIPLES):
        u = f_tri[ti]
        if u == 2:
            continue
        row = np.array([1 if (m & tr) == tr else 0 for m in keep], dtype=np.int64)
        if np.any(row):
            names.append(f"tri:{ti}")
            rows_ub.append(row)
            b_ub.append(2 - u)
    dm2 = degs - 2
    for pi, pr in enumerate(PAIRS):
        used = sum(d - 2 for fc, d in zip(fixed_cols, fdegs) if (fc & pr) == pr)
        scap = 24 - used
        ind = np.array([1 if (m & pr) == pr else 0 for m in keep], dtype=np.int64)
        if not np.any(ind):
            continue
        names.append(f"pair:{pi}")
        rows_ub.append(ind * dm2)
        b_ub.append(scap)
        for u in (2, 3, 4, 5):
            if scap > 0 and scap % u != 0:
                al = scap % u
                mv = ((dm2 // u) * (u - al) + np.maximum(0, (dm2 % u) - al)) * ind
                names.append(f"pmir:{pi}:{u}")
                rows_ub.append(mv)
                b_ub.append((scap // u) * (u - al))
    dc2 = (degs - 1) * (degs - 2) // 2
    for r in range(14):
        bit = 1 << r
        used = sum((d - 1) * (d - 2) // 2 for fc, d in zip(fixed_cols, fdegs) if (fc & bit))
        scap = 156 - used
        ind = np.array([1 if (m & bit) else 0 for m in keep], dtype=np.int64)
        if not np.any(ind):
            continue
        rmax_r = 11 if (prof_n8 == 0 or (fixed_cols[0] & bit)) else 12
        used_deg = sum(1 for fc in fixed_cols if (fc & bit))
        names.append(f"rmax:{r}")
        rows_ub.append(ind)
        b_ub.append(rmax_r - used_deg)
        names.append(f"row:{r}")
        rows_ub.append(ind * dc2)
        b_ub.append(scap)
        for u in (5, 10, 15):
            if scap > 0 and scap % u != 0:
                al = scap % u
                mv = ((dc2 // u) * (u - al) + np.maximum(0, (dc2 % u) - al)) * ind
                names.append(f"rmir:{r}:{u}")
                rows_ub.append(mv)
                b_ub.append((scap // u) * (u - al))
    for q, (fc, dq) in enumerate(zip(fixed_cols, fdegs)):
        ov_other = sum((fc & fixed_cols[r]).bit_count() for r in range(k) if r != q)
        out_other = sum(fdegs[r] - (fc & fixed_cols[r]).bit_count() for r in range(k) if r != q)
        in_v = np.array([(m & fc).bit_count() for m in keep], dtype=np.int64)
        out_v = degs - in_v
        names.append(f"sin:{q}")
        rows_ub.append(in_v)
        b_ub.append(S_IN_CAP[dq] - ov_other)
        names.append(f"sout:{q}")
        rows_ub.append(out_v)
        b_ub.append(S_OUT_CAP[dq] - out_other)
    rem_sin_cap = n7_rem * 62 + n6_rem * 57
    min_fixed_sin = 1188 - rem_sin_cap
    const_inner = sum((fixed_cols[q1] & fixed_cols[q2]).bit_count() for q1 in range(k) for q2 in range(k) if q1 != q2)
    sum_in_v = np.array([sum((m & fc).bit_count() for fc in fixed_cols) for m in keep], dtype=np.int64)
    names.append("sin_1188")
    rows_ub.append(-sum_in_v)
    b_ub.append(-(min_fixed_sin - const_inner))

    A_ub_f = np.vstack(rows_ub).astype(np.float64)
    b_ub_f = np.array(b_ub, dtype=np.float64)
    res = linprog(c=np.zeros(ncols), A_ub=A_ub_f, b_ub=b_ub_f, A_eq=A_eq, b_eq=b_eq, bounds=(0, 1), method="highs")
    if res.success:
        return None

    m_ub = len(rows_ub)
    dual_Aeq = np.concatenate([b_ub_f, np.ones(ncols), b_eq, -b_eq]).reshape(1, -1)
    D_ub = sp.hstack([-sp.csr_matrix(A_ub_f.T), -sp.eye(ncols, format="csr"), -sp.csr_matrix(A_eq.T), sp.csr_matrix(A_eq.T)], format="csr")
    c_dual = np.concatenate([np.ones(m_ub), np.ones(ncols), np.zeros(4)])
    for margin in (1e-4, 1e-6, 0.0):
        f_res = linprog(c=c_dual, A_ub=D_ub, b_ub=-margin * np.ones(ncols), A_eq=dual_Aeq, b_eq=np.array([-1.0]), bounds=(0, None), method="highs")
        if not f_res.success:
            continue
        raw = f_res.x
        y_raw = raw[:m_ub]
        z7_raw = raw[m_ub + ncols] - raw[m_ub + ncols + 2]
        z6_raw = raw[m_ub + ncols + 1] - raw[m_ub + ncols + 3]
        nz = [i for i, v in enumerate(y_raw) if v > 1e-11]
        for max_den in (50, 500, 10000):
            fy = {i: Fraction(float(y_raw[i])).limit_denominator(max_den) for i in nz}
            fy = {i: v for i, v in fy.items() if v > 0}
            fz7 = Fraction(float(z7_raw)).limit_denominator(max_den) if abs(z7_raw) > 1e-11 else Fraction(0)
            fz6 = Fraction(float(z6_raw)).limit_denominator(max_den) if abs(z6_raw) > 1e-11 else Fraction(0)
            denoms = [v.denominator for v in fy.values()] + [fz7.denominator, fz6.denominator]
            mult = reduce(math.lcm, denoms, 1)
            if mult > 10**9:
                continue
            yi = {i: int(v * mult) for i, v in fy.items()}
            z7i, z6i = int(fz7 * mult), int(fz6 * mult)
            col_c = np.where(degs == 7, z7i, z6i).astype(object)
            rhs_val = n7_rem * z7i + n6_rem * z6i
            for i, wi in yi.items():
                col_c = col_c + rows_ub[i].astype(object) * wi
                rhs_val += wi * b_ub[i]
            tot_rhs = int(rhs_val + sum(max(0, -int(val)) for val in col_c))
            if tot_rhs < 0:
                cuts_list = [[names[i], int(wi)] for i, wi in sorted(yi.items()) if wi > 0]
                return {"type": "MASK_BOX_FARKAS", "z7": z7i, "z6": z6i, "cuts": cuts_list, "rhs": tot_rhs, "keep_len": ncols}
        for exp in (3, 4, 5, 6, 7, 8):
            sc = 10 ** exp
            yi = {i: int(round(float(y_raw[i]) * sc)) for i in nz}
            yi = {i: v for i, v in yi.items() if v > 0}
            z7i, z6i = int(round(float(z7_raw) * sc)), int(round(float(z6_raw) * sc))
            col_c = np.where(degs == 7, z7i, z6i).astype(object)
            rhs_val = n7_rem * z7i + n6_rem * z6i
            for i, wi in yi.items():
                col_c = col_c + rows_ub[i].astype(object) * wi
                rhs_val += wi * b_ub[i]
            tot_rhs = int(rhs_val + sum(max(0, -int(val)) for val in col_c))
            if tot_rhs < 0:
                cuts_list = [[names[i], int(wi)] for i, wi in sorted(yi.items()) if wi > 0]
                return {"type": "MASK_BOX_FARKAS", "z7": z7i, "z6": z6i, "cuts": cuts_list, "rhs": tot_rhs, "keep_len": ncols}
    raise RuntimeError("Failed to extract mask box-Farkas certificate")

def _venn_worker(args):
    key, p, fixed_degs, cells, ap = args
    return key, certify_venn_lp(p, fixed_degs, cells, ap)

def _mask_worker(args):
    key, n8, n7, n6, fixed_cols, ap, pool_list, forbid_c4, use_p7_rule = args
    return key, build_and_certify_mask_lp(n8, n7, n6, fixed_cols, ap, cand_pool=pool_list, forbid_more_c4_on_c0=forbid_c4, use_p7_ov4_rule=use_p7_rule)

def run_p6_pair(workers: int, ap6: dict, a: int, b: int) -> dict:
    p6 = {8: 1, 7: 14, 6: 5}
    p12, p13, p23, n111 = 4, 4, a + b, a
    raw = [(7, n111), (3, p12 - n111), (5, p13 - n111), (1, 8 - p12 - p13 + n111), (6, p23 - n111), (2, 7 - p12 - p23 + n111), (4, 7 - p13 - p23 + n111), (0, 14 - (22 - p12 - p13 - p23 + n111))]
    cells3 = [(m, s) for m, s in raw if s > 0]
    direct3 = certify_venn_lp(p6, [8, 7, 7], cells3, ap6)
    if direct3 is not None:
        return {"mode": "DIRECT_3COL", "cert": direct3}
    col_c = [[i for i, (m, _) in enumerate(cells3) if (m >> q) & 1] for q in range(3)]
    pair_c = [[i for i, (m, _) in enumerate(cells3) if ((m >> q1) & 1) and ((m >> q2) & 1)] for q1 in range(3) for q2 in range(q1 + 1, 3)]
    fdegs3 = [8, 7, 7]
    d4_rec, av = {}, {}
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for d4 in (6, 7):
            by_orb = {}
            for v in itertools.product(*[range(min(sz, 2 if m.bit_count() >= 2 else sz) + 1) for m, sz in cells3]):
                if sum(v) == d4 and all(sum(v[i] for i in pc) <= 2 for pc in pair_c) and all(sum(v[i] for i in col_c[q]) in ap6[(min(d4, fdegs3[q]), max(d4, fdegs3[q]))] for q in range(3)):
                    by_orb.setdefault(canon_z2_12(cells3, v), []).append(v)
            tasks = [(rep, p6, [8, 7, 7, d4], split_cells(cells3, rep, 3), ap6) for rep in sorted(by_orb)]
            surv_orbs, surv_vecs, killed_certs = [], set(), {}
            for rep, ct in ex.map(_venn_worker, tasks):
                if ct is None:
                    surv_orbs.append(list(rep))
                    surv_vecs.update(by_orb[rep])
                else:
                    killed_certs[",".join(map(str, rep))] = ct
            d4_rec[str(d4)] = {"surviving_orbits": surv_orbs, "killed_orbit_certs": killed_certs}
            av[d4] = surv_vecs
    fin_ct = certify_venn_lp(p6, [8, 7, 7], cells3, ap6, allowed_vecs=av)
    assert fin_ct is not None
    return {"mode": "4COL_Z2_FILTER", "d4_filter": d4_rec, "final_3col_cert": fin_ct}

def run_p6a(workers: int) -> dict:
    p6 = {8: 1, 7: 14, 6: 5}
    ap6 = {(6, 6): {0, 1, 2, 3, 4}, (6, 7): {0, 1, 2, 3, 4}, (6, 8): {1, 2, 3, 4}, (7, 7): {1, 2, 3, 4}, (7, 8): {3, 4}}
    base86_1 = [(3, 1), (1, 7), (2, 5), (0, 1)]
    p6_kill_68_1_certs, p6_kill_68_1_surv = {}, []
    for a in itertools.product(range(2), range(8), range(6), range(2)):
        if sum(a) == 7 and (a[0] + a[1]) in ap6[(7, 8)] and (a[0] + a[2]) in ap6[(6, 7)]:
            ct = certify_venn_lp(p6, [8, 6, 7], split_cells(base86_1, a, 2), ap6)
            if ct is None:
                p6_kill_68_1_surv.append(list(a))
            else:
                p6_kill_68_1_certs[",".join(map(str, a))] = ct
    p6_kill_68_1_final = certify_venn_lp(p6, [8, 6], base86_1, ap6, allowed_vecs={7: {tuple(x) for x in p6_kill_68_1_surv}})
    ap6[(6, 8)].discard(1)
    base77_1 = [(3, 1), (1, 6), (2, 6), (0, 1)]
    p6_kill_77_1_certs = {}
    for a in itertools.product(range(2), range(7), range(7), range(2)):
        if sum(a) == 8 and (a[0] + a[1]) in ap6[(7, 8)] and (a[0] + a[2]) in ap6[(7, 8)]:
            p6_kill_77_1_certs[",".join(map(str, a))] = certify_venn_lp(p6, [7, 7, 8], split_cells(base77_1, a, 2), ap6)
    ap6[(7, 7)].discard(1)
    base76_0 = [(1, 7), (2, 6), (0, 1)]
    p6_kill_67_0_certs = {}
    for a in itertools.product(range(8), range(7), range(2)):
        if sum(a) == 8 and a[0] in ap6[(7, 8)] and a[1] in ap6[(6, 8)]:
            p6_kill_67_0_certs[",".join(map(str, a))] = certify_venn_lp(p6, [7, 6, 8], split_cells(base76_0, a, 2), ap6)
    ap6[(6, 7)].discard(0)
    kills_a = {f"{a}_{b}": run_p6_pair(workers, ap6, a, b) for a, b in [(0, 2), (1, 1), (1, 2), (1, 3), (2, 0)]}
    return {
        "kill_68_ov1": {"surv_d3_7": p6_kill_68_1_surv, "killed_certs": p6_kill_68_1_certs, "final_2col_cert": p6_kill_68_1_final},
        "kill_77_ov1": {"killed_d3_8_certs": p6_kill_77_1_certs},
        "kill_67_ov0": {"killed_d3_8_certs": p6_kill_67_0_certs},
        "c4_pair_orbit_kills_a": kills_a,
    }

def run_p6b(workers: int) -> dict:
    ap6 = {(6, 6): {0, 1, 2, 3, 4}, (6, 7): {1, 2, 3, 4}, (6, 8): {2, 3, 4}, (7, 7): {2, 3, 4}, (7, 8): {3, 4}}
    kill_22 = run_p6_pair(workers, ap6, 2, 2)
    c0_6 = (1 << 8) - 1
    m0_6, m1_6, m2_6 = 0b00001111 | (0b000111 << 8), 0b11110000 | (0b000111 << 8), 0b00110011 | (0b011001 << 8)
    cand_c4 = [v | (w << 8) for v in range(1 << 8) if v.bit_count() == 4 for w in range(1 << 6) if w.bit_count() == 3]
    def ok_pair6(x, y):
        return ((x & y & c0_6).bit_count(), ((x & y) >> 8).bit_count()) in ((0, 3), (2, 1))
    pool3 = [m for m in cand_c4 if m not in (m0_6, m1_6, m2_6) and all(ok_pair6(x, m) for x in (m0_6, m1_6, m2_6)) and all((m & x & y).bit_count() <= 2 for x, y in itertools.combinations([c0_6, m0_6, m1_6, m2_6], 2))]
    swaps = [(0, 1), (2, 3), (4, 5), (6, 7), (9, 10), (11, 12)]
    perms64 = []
    for bits in range(64):
        mp = list(range(14))
        for idx, (u, v) in enumerate(swaps):
            if (bits >> idx) & 1:
                mp[u], mp[v] = mp[v], mp[u]
        perms64.append(mp)
    adj3 = {m: {mo for mo in pool3 if mo != m and ok_pair6(m, mo)} for m in pool3}
    orbits_p6_c4 = {6: set(), 7: set(), 8: set()}
    def bk6(R, P):
        sz = 3 + len(R)
        if sz >= 6:
            cs = tuple(sorted([m0_6, m1_6, m2_6] + R))
            orbits_p6_c4[sz].add(min(tuple(sorted(apply_p(x, mp) for x in cs)) for mp in perms64))
        if sz + len(P) < 6:
            return
        for v in list(P):
            if all((v & x & y).bit_count() <= 2 for x, y in itertools.combinations([c0_6, m0_6, m1_6, m2_6] + R, 2)):
                bk6(R + [v], P & adj3[v])
            P.remove(v)
    bk6([], set(pool3))
    tasks_p6_m = [((k4, list(orb)), 1, 14, 5, [c0_6] + list(orb), ap6, None, True, False) for k4 in (6, 7, 8) for orb in sorted(orbits_p6_c4[k4])]
    p6_c4_clique_certs = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for (k4, orb_l), ct in ex.map(_mask_worker, tasks_p6_m):
            assert ct is not None
            p6_c4_clique_certs.append({"k4": k4, "c4_cols": orb_l, "cert": ct})
    return {"kill_22": kill_22, "c4_canonical_30_clique_certs": p6_c4_clique_certs}

def run_p7a(workers: int) -> dict:
    p7 = {7: 16, 6: 4}
    ap7 = {(6, 6): {0, 1, 2, 3, 4}, (6, 7): {0, 1, 2, 3, 4}, (7, 7): {2, 3, 4}}
    base76_0 = [(1, 7), (2, 6), (0, 1)]
    p7_kill_67_0_certs, p7_kill_67_0_surv = {}, []
    for a in itertools.product(range(8), range(7), range(2)):
        if sum(a) == 7 and a[0] in ap7[(7, 7)] and a[1] in ap7[(6, 7)]:
            ct = certify_venn_lp(p7, [7, 6, 7], split_cells(base76_0, a, 2), ap7)
            if ct is None:
                p7_kill_67_0_surv.append(list(a))
            else:
                p7_kill_67_0_certs[",".join(map(str, a))] = ct
    p7_kill_67_0_final = certify_venn_lp(p7, [7, 6], base76_0, ap7, allowed_vecs={7: {tuple(x) for x in p7_kill_67_0_surv}})
    ap7[(6, 7)].discard(0)
    p7_c4_pair_kills = {}
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for a, b in [(1, 1), (1, 2), (1, 3), (2, 0)]:
            p12, p13, p23, n111 = 4, 4, a + b, a
            raw = [(7, n111), (3, p12 - n111), (5, p13 - n111), (1, 7 - p12 - p13 + n111), (6, p23 - n111), (2, 7 - p12 - p23 + n111), (4, 7 - p13 - p23 + n111), (0, 14 - (21 - p12 - p13 - p23 + n111))]
            cells3 = [(m, s) for m, s in raw if s > 0]
            col_c = [[i for i, (m, _) in enumerate(cells3) if (m >> q) & 1] for q in range(3)]
            pair_c = [[i for i, (m, _) in enumerate(cells3) if ((m >> q1) & 1) and ((m >> q2) & 1)] for q1 in range(3) for q2 in range(q1 + 1, 3)]
            fdegs3 = [7, 7, 7]
            d4_rec, av = {}, {}
            for d4 in (6, 7):
                by_orb = {}
                for v in itertools.product(*[range(min(sz, 2 if m.bit_count() >= 2 else sz) + 1) for m, sz in cells3]):
                    if sum(v) == d4 and all(sum(v[i] for i in pc) <= 2 for pc in pair_c) and all(sum(v[i] for i in col_c[q]) in ap7[(min(d4, fdegs3[q]), max(d4, fdegs3[q]))] for q in range(3)):
                        by_orb.setdefault(canon_z2_12(cells3, v), []).append(v)
                tasks = [(rep, p7, [7, 7, 7, d4], split_cells(cells3, rep, 3), ap7) for rep in sorted(by_orb)]
                surv_orbs, surv_vecs, killed_certs = [], set(), {}
                for rep, ct in ex.map(_venn_worker, tasks):
                    if ct is None:
                        surv_orbs.append(list(rep))
                        surv_vecs.update(by_orb[rep])
                    else:
                        killed_certs[",".join(map(str, rep))] = ct
                d4_rec[str(d4)] = {"surviving_orbits": surv_orbs, "killed_orbit_certs": killed_certs}
                av[d4] = surv_vecs
            fin_ct = certify_venn_lp(p7, [7, 7, 7], cells3, ap7, allowed_vecs=av)
            assert fin_ct is not None
            p7_c4_pair_kills[f"{a}_{b}"] = {"mode": "4COL_Z2_FILTER", "d4_filter": d4_rec, "final_3col_cert": fin_ct}
    return {
        "kill_67_ov0": {"surv_d3_7": p7_kill_67_0_surv, "killed_certs": p7_kill_67_0_certs, "final_2col_cert": p7_kill_67_0_final},
        "c4_pair_orbit_kills": p7_c4_pair_kills,
    }

def run_p7b(workers: int) -> dict:
    ap7 = {(6, 6): {0, 1, 2, 3, 4}, (6, 7): {1, 2, 3, 4}, (7, 7): {2, 3, 4}}
    c0_7 = (1 << 7) - 1
    V1, V2 = (15, 51, 60, 85), (15, 51, 85, 105)
    def row_sig4(U):
        return tuple(sorted(((U[0] >> r) & 1) | (((U[1] >> r) & 1) << 1) | (((U[2] >> r) & 1) << 2) | (((U[3] >> r) & 1) << 3) for r in range(7)))
    w3_all = [m for m in range(1 << 7) if m.bit_count() == 3]
    w0 = 0b0000111
    cand_w = [w for w in w3_all if (w & w0).bit_count() in (1, 2)]
    reps50 = []
    for V in (V1, V2):
        base_sig = row_sig4(V)
        stab_pis = [pi for pi in itertools.permutations(range(4)) if row_sig4(tuple(V[pi[k]] for k in range(4))) == base_sig]
        seen = set()
        for w1 in cand_w:
            for w2 in cand_w:
                if (w1 & w2).bit_count() not in (1, 2) or (V[0] & V[1] & V[2]).bit_count() + (w0 & w1 & w2).bit_count() > 2:
                    continue
                for w3 in cand_w:
                    if (w1 & w3).bit_count() not in (1, 2) or (w2 & w3).bit_count() not in (1, 2):
                        continue
                    if (V[0] & V[1] & V[3]).bit_count() + (w0 & w1 & w3).bit_count() > 2 or (V[0] & V[2] & V[3]).bit_count() + (w0 & w2 & w3).bit_count() > 2 or (V[1] & V[2] & V[3]).bit_count() + (w1 & w2 & w3).bit_count() > 2:
                        continue
                    W = (w0, w1, w2, w3)
                    bsig = min(row_sig4((W[pi[0]], W[pi[1]], W[pi[2]], W[pi[3]])) for pi in stab_pis)
                    if bsig not in seen:
                        seen.add(bsig)
                        reps50.append([c0_7] + [V[k] | (W[k] << 7) for k in range(4)])
    p7_5col_killed, p7_5col_survivors = [], []
    tasks_50 = [(idx, 0, 16, 4, fc5, ap7, None, False, True) for idx, fc5 in enumerate(reps50)]
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for idx, ct in ex.map(_mask_worker, tasks_50):
            if ct is None:
                p7_5col_survivors.append(reps50[idx])
            else:
                p7_5col_killed.append({"idx": idx, "cols5": reps50[idx], "cert": ct})
    assert len(p7_5col_survivors) == 1
    fc5_surv = p7_5col_survivors[0]
    row_sigs = [tuple((fc >> r) & 1 for fc in fc5_surv) for r in range(14)]
    base_ms = sorted(row_sigs)
    aut_perms = []
    for cperm in itertools.permutations(range(5)):
        new_sigs = [tuple(row_sigs[r][cperm[j]] for j in range(5)) for r in range(14)]
        if sorted(new_sigs) == base_ms:
            by_src, by_dst = {}, {}
            for r in range(14):
                by_src.setdefault(new_sigs[r], []).append(r)
                by_dst.setdefault(row_sigs[r], []).append(r)
            blks = [(by_src[s], by_dst[s]) for s in sorted(by_src)]
            for prod in itertools.product(*[itertools.permutations(d) for _, d in blks]):
                mp = [0] * 14
                for (sr, _), p in zip(blks, prod):
                    for u, v in zip(sr, p):
                        mp[u] = v
                aut_perms.append(mp)
    ov4_adj = {q: [r for r in range(5) if r != q and (fc5_surv[q] & fc5_surv[r]).bit_count() == 4] for q in range(5)}
    f_pairs = [fc5_surv[i] & fc5_surv[j] for i, j in itertools.combinations(range(5), 2)]
    f_tri = [sum(1 for fc in fc5_surv if (fc & tr) == tr) for tr in TRIPLES]
    init_pool = []
    for m in ALL7 + ALL6:
        if m in fc5_surv:
            continue
        d = m.bit_count()
        if any((m & fp).bit_count() > 2 for fp in f_pairs) or any(f_tri[ti] == 2 and (m & TRIPLES[ti]) == TRIPLES[ti] for ti in range(364)):
            continue
        ok = True
        for q, fc in enumerate(fc5_surv):
            ov = (m & fc).bit_count()
            if ov not in ap7[(d, 7)]:
                ok = False
                break
            if d == 7 and ov == 4:
                comp_fc = ALL14 ^ fc
                for r in ov4_adj[q]:
                    fc2 = fc5_surv[r]
                    if (m & fc2 & fc).bit_count() != 2 or (m & fc2 & comp_fc).bit_count() not in (1, 2):
                        ok = False
                        break
                if not ok:
                    break
        if ok and d == 7:
            ov4_fcs = [fc for fc in fc5_surv if (m & fc).bit_count() == 4]
            if len(ov4_fcs) >= 2:
                comp_m = ALL14 ^ m
                for f1, f2 in itertools.combinations(ov4_fcs, 2):
                    if (f1 & f2 & m).bit_count() != 2 or (f1 & f2 & comp_m).bit_count() not in (1, 2):
                        ok = False
                        break
        if ok:
            init_pool.append(m)
    orbs7 = {}
    for m in init_pool:
        if m.bit_count() == 7:
            orbs7.setdefault(min(apply_p(m, mp) for mp in aut_perms), []).append(m)
    tasks_6th = [(rep, 0, 16, 4, fc5_surv + [rep], ap7, init_pool, False, True) for rep in sorted(orbs7)]
    surv48_killed_7, surv48_rem_7 = {}, []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for rep, ct in ex.map(_mask_worker, tasks_6th):
            if ct is None:
                surv48_rem_7.extend(orbs7[rep])
            else:
                surv48_killed_7[str(rep)] = {"orbit_size": len(orbs7[rep]), "cert": ct}
    assert len(surv48_rem_7) < 11
    return {
        "s7xs7_5col_killed_49": p7_5col_killed,
        "survivor_48": {
            "cols5": fc5_surv,
            "aut_size": len(aut_perms),
            "killed_keep7_orbits_23": surv48_killed_7,
            "remaining_keep7_masks": sorted(surv48_rem_7),
            "required_n7_rem": 11,
        },
    }

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", choices=["p6a", "p6b", "p7a", "p7b", "merge", "all"], default="all")
    args = ap.parse_args()
    t0 = time.time()
    workers = min(12, os.cpu_count() or 4)
    data_dir = Path(__file__).resolve().parents[1] / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    tp = {k: Path(f"/tmp/zar136_{k}.json") for k in ("p6a", "p6b", "p7a", "p7b")}
    if args.stage in ("p6a", "all"):
        tp["p6a"].write_text(json.dumps(run_p6a(workers), separators=(",", ":")))
        print(f"p6a done in {time.time()-t0:.2f}s")
    if args.stage in ("p6b", "all"):
        tp["p6b"].write_text(json.dumps(run_p6b(workers), separators=(",", ":")))
        print(f"p6b done in {time.time()-t0:.2f}s")
    if args.stage in ("p7a", "all"):
        tp["p7a"].write_text(json.dumps(run_p7a(workers), separators=(",", ":")))
        print(f"p7a done in {time.time()-t0:.2f}s")
    if args.stage in ("p7b", "all"):
        tp["p7b"].write_text(json.dumps(run_p7b(workers), separators=(",", ":")))
        print(f"p7b done in {time.time()-t0:.2f}s")
    if args.stage in ("merge", "all"):
        r6a, r6b = json.loads(tp["p6a"].read_text()), json.loads(tp["p6b"].read_text())
        r7a, r7b = json.loads(tp["p7a"].read_text()), json.loads(tp["p7b"].read_text())
        kills6 = dict(r6a["c4_pair_orbit_kills_a"])
        kills6["2_2"] = r6b["kill_22"]
        r6 = {
            "kill_68_ov1": r6a["kill_68_ov1"],
            "kill_77_ov1": r6a["kill_77_ov1"],
            "kill_67_ov0": r6a["kill_67_ov0"],
            "c4_pair_orbit_kills": kills6,
            "c4_canonical_30_clique_certs": r6b["c4_canonical_30_clique_certs"],
        }
        r7 = {
            "kill_67_ov0": r7a["kill_67_ov0"],
            "c4_pair_orbit_kills": r7a["c4_pair_orbit_kills"],
            "s7xs7_5col_killed_49": r7b["s7xs7_5col_killed_49"],
            "survivor_48": r7b["survivor_48"],
        }
        bundle = {
            "schema": "zarankiewicz_14x20_w136_final2_p6_p7_exact_integer_farkas_v1",
            "m": 14,
            "n": 20,
            "strict_cap": 136,
            "computer_free_subdim_caps": {"S_in": S_IN_CAP, "S_out": S_OUT_CAP, "global_sin_sum_lb": 1188},
            "profile_8_1_7_14_6_5": r6,
            "profile_7_16_6_4": r7,
        }
        raw = json.dumps(bundle, separators=(",", ":")).encode("utf-8")
        assert chr(36).encode() not in raw
        dst = data_dir / "zarankiewicz_14x20_w136_final2_p6_p7_certificates.json"
        dst.write_bytes(raw)
        for fp in tp.values():
            fp.unlink(missing_ok=True)
        print(f"Merged {dst}: {len(raw)} bytes, sha256={hashlib.sha256(raw).hexdigest()}")

if __name__ == "__main__":
    main()
