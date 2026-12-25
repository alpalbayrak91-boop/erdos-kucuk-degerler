#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate exact-integer Farkas + k-core clique-exhaustion certificate bundle
for complete unconditional closure of P3 = 8:3,7:9,6:7,5:1 (ORB3[3]+3277 and ORB3[16])
in Zarankiewicz z(14, 20; 3, 3) at w = 134.

Combined with zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215.json.xz (closing ORB3[7], ORB3[2],
and Wave-1 5/11 5-col orbits on ORB3[3]+3277) and zar14x20_w134_n8eq3_final4_certs_20261212.json.xz
(closing the other 26/30 (8,8,8) orbits and overlap tightening), this closes ALL 30/30 (8,8,8)
orbits of P3 = 8:3,7:9,6:7,5:1 (27/28 n_8 = 3 KST profiles closed; only P4 = 8:3,7:8,6:9 open).

Zero ast.Assert, zero ASCII-36 bytes.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import lzma
import multiprocessing as mp
import os
import sys
import time
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

R_ROWS = 14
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

ROW_T = [0] * R_ROWS
for _ti, (_a, _b, _c) in enumerate(itertools.combinations(range(R_ROWS), 3)):
    _bit = 1 << _ti
    ROW_T[_a] |= _bit
    ROW_T[_b] |= _bit
    ROW_T[_c] |= _bit
ALL_T_MASK = (1 << len(TRIPLES_L)) - 1


def cov_t(m: int) -> int:
    miss = 0
    for r in range(R_ROWS):
        if not ((m >> r) & 1):
            miss |= ROW_T[r]
    return ALL_T_MASK ^ miss


COV6 = {m: cov_t(m) for m in ALL_MASKS_L[6]}
COV7 = {m: cov_t(m) for m in ALL_MASKS_L[7]}

P3_STR = "8:3,7:9,6:7,5:1"
P3_AP = {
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

WORKERS = int(os.environ.get("ZAR_WORKERS", "4"))
_POOL = None


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def get_pool():
    global _POOL
    if _POOL is None and WORKERS > 1:
        _POOL = mp.get_context("spawn").Pool(WORKERS)
    return _POOL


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


def canon_pointwise_box(fixed_cols: list[int], m: int) -> tuple[int, ...]:
    k = len(fixed_cols)
    cnt = [0] * (1 << (k + 1))
    for r in range(R_ROWS):
        s = 0
        for j in range(k):
            s |= ((fixed_cols[j] >> r) & 1) << (j + 1)
        s |= (m >> r) & 1
        cnt[s] += 1
    return tuple(cnt)


def canon6_32box(cols: list[int]) -> tuple[int, ...]:
    sigs = [sum(((cols[j] >> r) & 1) << j for j in range(6)) for r in range(R_ROWS)]
    cnt = [0] * 64
    for s in sigs:
        cnt[s] += 1
    return tuple(cnt)


def apply_perm(mask: int, pi: list[int]) -> int:
    out = 0
    for r in range(R_ROWS):
        if (mask >> r) & 1:
            out |= 1 << pi[r]
    return out


def valid_masks_for_lp(fixed_cols, rem_dict, ap_eff, allowed_c7=None):
    fc = np.array(fixed_cols, dtype=np.int32)
    cf_np = np.sum((fc[None, :] & TRIPLES[:, None]) == TRIPLES[:, None], axis=1)
    cf = [int(v) for v in cf_np]
    if int(cf_np.max()) >= 3:
        return cf, None, "FIXED_TRIPLE_GE3"
    bad_t = TRIPLES[cf_np >= 2]
    rem_w = sorted(w for w, cnt in rem_dict.items() if cnt > 0)
    by_w = {}
    for w in rem_w:
        ms = np.array(sorted(allowed_c7), dtype=np.int32) if (w == 7 and allowed_c7 is not None) else ALL_MASKS_NP[w]
        if len(ms) < rem_dict[w]:
            return cf, None, f"POOL_LT_W{w}"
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
            return cf, None, f"POOL_LT_W{w}"
        by_w[w] = ok
    return cf, by_w, None


def extract_farkas_cert(fixed_cols, rem_dict, ap_eff, allowed_c7=None):
    cf, by_w, trivial = valid_masks_for_lp(fixed_cols, rem_dict, ap_eff, allowed_c7=allowed_c7)
    if trivial is not None:
        return {"kind": "TRIVIAL", "reason": trivial}
    act_t_idx = [i for i, v in enumerate(cf) if v <= 1]
    act_t = TRIPLES[act_t_idx]
    act_cap_int = np.array([2 - cf[i] for i in act_t_idx], dtype=np.int64)
    act_cap = act_cap_int.astype(np.float64)
    rem_w = sorted(by_w.keys())
    inc_blocks_int, inc_blocks, w_counts, ubs_list, w_ubs_int = [], [], [], [], []
    for w in rem_w:
        ms_arr = by_w[w]
        blk_b = ((act_t[:, None] & ms_arr[None, :]) == act_t[:, None])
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
    rp0 = linprog(np.zeros(n_var, dtype=np.float64), A_ub=A_ub_x, b_ub=act_cap, A_eq=sp.csc_matrix(A_eq_x), b_eq=b_eq, bounds=bds0, method="highs")
    if rp0.status != 2:
        return None
    c_obj = np.zeros(n_var + 1, dtype=np.float64)
    c_obj[-1] = 1.0
    A_ub = sp.hstack([A_ub_x, sp.csc_matrix(-np.ones((n_ub, 1), dtype=np.float64))], format="csc")
    A_eq = sp.hstack([sp.csc_matrix(A_eq_x), sp.csc_matrix((len(rem_w), 1), dtype=np.float64)], format="csc")
    res = linprog(c_obj, A_ub=A_ub, b_ub=act_cap, A_eq=A_eq, b_eq=b_eq, bounds=bds0 + [(0.0, None)], method="highs")
    if res.status != 0 or res.fun <= 1e-9:
        return None
    y_ub_f, y_eq_f = -res.ineqlin.marginals, -res.eqlin.marginals
    for scale in (1000, 10000, 100000, 1000000, 10000000, 10**9):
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
            nz = np.nonzero(y_ub_i > 0)[0]
            y_ub_sparse = [[int(act_t_idx[int(k_idx)]), int(y_ub_i[int(k_idx)])] for k_idx in nz]
            y_eq_dict = {str(rem_w[i]): int(y_eq_i[i]) for i in range(len(rem_w))}
            return {"kind": "FARKAS", "y_ub": y_ub_sparse, "y_eq": y_eq_dict}
    return None


def _worker_farkas(args):
    fixed_cols, rem_dict, ap_eff, allowed_c7 = args
    return extract_farkas_cert(fixed_cols, rem_dict, ap_eff, allowed_c7=allowed_c7)


def batch_extract_farkas(jobs):
    if len(jobs) <= 1 or WORKERS <= 1:
        return [_worker_farkas(j) for j in jobs]
    return get_pool().map(_worker_farkas, jobs)


def verify_no_m6_7clique_exact(cols12: list[int]) -> dict:
    """Verify in exact bitmask arithmetic that cols12 (3 of w=8 + 9 of w=7) admits
    0 K_{3,3}-free 7-cliques of weight-6 columns under P3_AP."""
    require(len(cols12) == 12, f"Expected 12 cols, got {len(cols12)}")
    g1 = g2 = g3 = 0
    for c in cols12:
        ct = cov_t(c)
        g3 |= g2 & ct
        g2 |= g1 & ct
        g1 |= ct
    require(g3 == 0, "Unexpected K33 in cols12")
    m6 = [
        m for m in ALL_MASKS_L[6]
        if (COV6[m] & g2) == 0 and all(1 <= (m & c).bit_count() <= 4 for c in cols12)
    ]
    n = len(m6)
    if n < 7:
        return {"kind": "TRIVIAL", "reason": "POOL_LT_W6"}
    c6 = [COV6[m] for m in m6]
    adj = [0] * n
    for i in range(n):
        mi, ci = m6[i], c6[i]
        for j in range(i + 1, n):
            if (mi & m6[j]).bit_count() <= 4 and (ci & c6[j] & g1) == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    alive = (1 << n) - 1
    chg = True
    while chg:
        chg = False
        bb = alive
        while bb:
            lsb = bb & -bb
            u = lsb.bit_length() - 1
            bb ^= lsb
            if (adj[u] & alive).bit_count() < 6:
                alive ^= 1 << u
                chg = True
        if alive.bit_count() < 7:
            return {"kind": "NO_M6_7CLIQUE", "m6_count": n, "kcore6_alive": 0}
    found = [0]

    def bt6(d: int, g1c: int, g2c: int, cand: int) -> None:
        if d == 7:
            found[0] += 1
            return
        if d + cand.bit_count() < 7:
            return
        bb = cand
        while bb:
            lsb = bb & -bb
            v = lsb.bit_length() - 1
            bb ^= lsb
            cv = c6[v]
            if (cv & g2c) == 0:
                nc = bb & adj[v]
                if d + 1 + nc.bit_count() >= 7:
                    bt6(d + 1, g1c | cv, g2c | (g1c & cv), nc)

    bt6(0, g1, g2, alive)
    require(found[0] == 0, f"SURVIVING M6 7-CLIQUE FOUND on cols12={cols12}")
    return {"kind": "NO_M6_7CLIQUE", "m6_count": n, "kcore6_alive": alive.bit_count()}


def certify_12col_leaf(cols12: list[int]) -> dict:
    fc = extract_farkas_cert(cols12, {6: 7, 5: 1}, P3_AP, allowed_c7=[])
    if fc is not None:
        return fc
    return verify_no_m6_7clique_exact(cols12)


def kcore_vertices_and_edges(pool: list[int], fixed_cols: list[int], min_deg: int):
    g1 = g2 = 0
    for c in fixed_cols:
        ct = cov_t(c)
        g2 |= g1 & ct
        g1 |= ct
    n = len(pool)
    adj = [0] * n
    for i in range(n):
        mi, ci = pool[i], COV7[pool[i]]
        for j in range(i + 1, n):
            mj = pool[j]
            if 2 <= (mi & mj).bit_count() <= 4 and (ci & COV7[mj] & g1) == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    alive = (1 << n) - 1
    rounds = []
    while True:
        removed = []
        bb = alive
        while bb:
            lsb = bb & -bb
            u = lsb.bit_length() - 1
            bb ^= lsb
            if (adj[u] & alive).bit_count() < min_deg:
                removed.append(pool[u])
                alive ^= 1 << u
        if not removed:
            break
        rounds.append(removed)
    surv_idx = []
    bb = alive
    while bb:
        lsb = bb & -bb
        surv_idx.append(lsb.bit_length() - 1)
        bb ^= lsb
    edges = []
    for a_i, i in enumerate(surv_idx):
        for j in surv_idx[a_i + 1 :]:
            if (adj[i] >> j) & 1:
                edges.append((pool[i], pool[j]))
    return [pool[i] for i in surv_idx], edges, rounds


def close_fixed5_node(fixed5: list[int], cur_pool: list[int], label: str) -> dict:
    """Close a 5-column node fixed5 (3 of w=8 + 2 of w=7, need 7 more w=7 cols from cur_pool)."""
    rem_m2 = {7: 7, 6: 7, 5: 1}
    rem_m3 = {7: 6, 6: 7, 5: 1}
    rem_m4 = {7: 5, 6: 7, 5: 1}
    g1_5 = g2_5 = 0
    for c in fixed5:
        ct = cov_t(c)
        g2_5 |= g1_5 & ct
        g1_5 |= ct
    fset = set(fixed5)
    cand6 = [
        m for m in cur_pool
        if m not in fset
        and (COV7[m] & g2_5) == 0
        and all((m & c).bit_count() in (P3_AP["7_8"] if c.bit_count() == 8 else P3_AP["7_7"]) for c in fixed5)
    ]
    orbs6 = {}
    for m in cand6:
        orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
    items6 = sorted(orbs6.items())
    certs6 = batch_extract_farkas([(fixed5 + [int(ms6[0])], rem_m3, P3_AP, cur_pool) for _, ms6 in items6])
    sub6_kills = {}
    surv_m3 = []
    for (_, ms6), c6 in zip(items6, certs6):
        r6 = int(ms6[0])
        if c6 is not None:
            sub6_kills[str(r6)] = {"orb_size": len(ms6), "cert": c6}
        else:
            surv_m3.extend(int(x) for x in ms6)
    surv_m3.sort()
    if len(surv_m3) < 7:
        return {
            "mode": "SUB6_FARKAS",
            "cand6_count": len(cand6),
            "sub6_kills": sub6_kills,
            "surv_m3_count": len(surv_m3),
            "iter_rounds": [],
            "final_cert": {"kind": "TRIVIAL", "reason": "POOL_LT_W7"},
        }
    fc0 = extract_farkas_cert(fixed5, rem_m2, P3_AP, allowed_c7=surv_m3)
    if fc0 is not None:
        return {
            "mode": "SUB6_FARKAS",
            "cand6_count": len(cand6),
            "sub6_kills": sub6_kills,
            "surv_m3_count": len(surv_m3),
            "iter_rounds": [],
            "final_cert": fc0,
        }

    pool = list(surv_m3)
    iter_rounds = []
    for it in range(2):
        m_certs = batch_extract_farkas([(fixed5 + [m], rem_m3, P3_AP, pool) for m in pool])
        rk, nxt = {}, []
        for m, cm in zip(pool, m_certs):
            if cm is not None:
                rk[str(m)] = cm
            else:
                nxt.append(m)
        iter_rounds.append({"iter": it, "pool_in": len(pool), "pool_out": len(nxt), "kills": rk})
        pool = nxt
        if len(pool) < 7:
            return {
                "mode": "ITER_FARKAS",
                "cand6_count": len(cand6),
                "sub6_kills": sub6_kills,
                "surv_m3_count": len(surv_m3),
                "iter_rounds": iter_rounds,
                "final_cert": {"kind": "TRIVIAL", "reason": "POOL_LT_W7"},
            }
        fc_it = extract_farkas_cert(fixed5, rem_m2, P3_AP, allowed_c7=pool)
        if fc_it is not None:
            return {
                "mode": "ITER_FARKAS",
                "cand6_count": len(cand6),
                "sub6_kills": sub6_kills,
                "surv_m3_count": len(surv_m3),
                "iter_rounds": iter_rounds,
                "final_cert": fc_it,
            }
        if not rk:
            break

    # Degree >= 6 k-core pruning before pair-edge MBF
    kpool, edges, kcore_pre = kcore_vertices_and_edges(pool, fixed5, 6)
    if len(kpool) < 7:
        return {
            "mode": "KCORE6_EMPTY",
            "cand6_count": len(cand6),
            "sub6_kills": sub6_kills,
            "surv_m3_count": len(surv_m3),
            "iter_rounds": iter_rounds,
            "pool_before_kcore": pool,
            "kcore_pre_rounds": kcore_pre,
            "kpool_masks": kpool,
        }

    pair_kills = {}
    surv_edges = edges
    if len(edges) <= 1800:
        p_certs = batch_extract_farkas([(fixed5 + [m1, m2], rem_m4, P3_AP, kpool) for m1, m2 in edges])
        surv_edges = []
        for (m1, m2), cp in zip(edges, p_certs):
            if cp is not None:
                pair_kills[f"{m1}_{m2}"] = cp
            else:
                surv_edges.append((m1, m2))

    # Enumerate all K_{3,3}-free 7-cliques in (kpool, surv_edges)
    idx_of = {m: i for i, m in enumerate(kpool)}
    nk = len(kpool)
    adj = [0] * nk
    for m1, m2 in surv_edges:
        i, j = idx_of[m1], idx_of[m2]
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    alive = (1 << nk) - 1
    chg = True
    while chg:
        chg = False
        bb = alive
        while bb:
            lsb = bb & -bb
            u = lsb.bit_length() - 1
            bb ^= lsb
            if (adj[u] & alive).bit_count() < 6:
                alive ^= 1 << u
                chg = True
    found7 = []
    if alive.bit_count() >= 7:
        kcov = [COV7[m] for m in kpool]

        def bt7(d: int, g1c: int, g2c: int, cur_m: list[int], cand: int) -> None:
            if d == 7:
                found7.append(list(cur_m))
                return
            if d + cand.bit_count() < 7:
                return
            bb = cand
            while bb:
                lsb = bb & -bb
                v = lsb.bit_length() - 1
                bb ^= lsb
                cv = kcov[v]
                if (cv & g2c) == 0:
                    nc = bb & adj[v]
                    if d + 1 + nc.bit_count() >= 7:
                        bt7(d + 1, g1c | cv, g2c | (g1c & cv), cur_m + [kpool[v]], nc)

        bt7(0, g1_5, g2_5, [], alive)

    # Certify all 12-col leaves
    f_certs = batch_extract_farkas([(fixed5 + clq, {6: 7, 5: 1}, P3_AP, []) for clq in found7])
    clq7_kills = []
    for clq, cc in zip(found7, f_certs):
        leaf_cert = cc if cc is not None else verify_no_m6_7clique_exact(fixed5 + clq)
        clq7_kills.append({"clique": clq, "cert": leaf_cert})
    print(
        f"    [{label}] kpool={nk} edges={len(edges)} pair_kills={len(pair_kills)} "
        f"surv_edges={len(surv_edges)} clq7={len(clq7_kills)}",
        flush=True,
    )
    return {
        "mode": "PAIR_CLQ7",
        "cand6_count": len(cand6),
        "sub6_kills": sub6_kills,
        "surv_m3_count": len(surv_m3),
        "iter_rounds": iter_rounds,
        "pool_before_kcore": pool,
        "kcore_pre_rounds": kcore_pre,
        "kpool_masks": kpool,
        "total_pairs": len(edges),
        "pair_kills": pair_kills,
        "surv_pair_count": len(surv_edges),
        "clq7_kills": clq7_kills,
    }


def enum_t5461_clqs(fixed_cols: list[int], mode: str):
    cf0 = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES_L]
    t1 = [TRIPLES_L[i] for i, v in enumerate(cf0) if v == 1]
    t2 = [TRIPLES_L[i] for i, v in enumerate(cf0) if v >= 2]
    valid_t = [
        m for m in T5461_L
        if all((m & c).bit_count() in (P3_AP["7_7"] if c.bit_count() == 7 else P3_AP["7_8"]) for c in fixed_cols)
        and not any((m & t) == t for t in t2)
    ]
    adj = {m: set() for m in valid_t}
    for i, m1 in enumerate(valid_t):
        for m2 in valid_t[i + 1 :]:
            if (m1 & m2).bit_count() not in P3_AP["7_7"]:
                continue
            inter = m1 & m2
            if any((inter & t) == t for t in t1):
                continue
            adj[m1].add(m2)
            adj[m2].add(m1)

    def to_v7(m: int) -> int:
        return sum((((m >> (2 * p + 1)) & 1) << p) for p in range(7))

    if mode == "orb16":
        pms = [sum(1 << p for p in range(7) if (c >> (2 * p)) & 1) for c in fixed_cols]
        pset = set(pms)
        pauts = [
            perm for perm in itertools.permutations(range(7))
            if all(sum(1 << perm[p] for p in range(7) if (pm >> p) & 1) in pset for pm in pms)
        ]

        def canon(clq):
            vs = [to_v7(m) for m in clq]
            best = None
            for anc in vs:
                sh = [v ^ anc for v in vs]
                for perm in pauts:
                    mp_t = tuple(sorted(sum((((v >> p) & 1) << perm[p]) for p in range(7)) for v in sh))
                    if best is None or mp_t < best:
                        best = mp_t
            return best
    else:
        pauts = [
            (0, 1 + 2 * cp[0], 2 + 2 * cp[0], 1 + 2 * cp[1], 2 + 2 * cp[1], 1 + 2 * cp[2], 2 + 2 * cp[2])
            for cp in itertools.permutations((0, 1, 2))
        ]

        def canon(clq):
            vs = [to_v7(m) for m in clq]
            best = None
            for fl6 in range(64):
                fl = fl6 << 1
                for pm in pauts:
                    mp_t = tuple(sorted(sum(((((v ^ fl) >> p) & 1) << pm[p]) for p in range(7)) for v in vs))
                    if best is None or mp_t < best:
                        best = mp_t
            return best

    orbs = {0: [[]]}
    orb1 = {}
    for m in valid_t:
        c = canon([m])
        if c not in orb1:
            orb1[c] = [m]
    orbs[1] = list(orb1.values())
    for k in range(2, 10):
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
    require(len(orbs[9]) == 0, f"Expected 0 T5461 9-cliques on {mode}")
    return orbs, pauts


def get_orb16_k_stabilizer(cols16, pauts16, K):
    def to_v7(m: int) -> int:
        return sum((((m >> (2 * p + 1)) & 1) << p) for p in range(7))

    vs = [to_v7(m) for m in K]
    vset = set(vs)
    v0 = vs[0]
    stab = []
    seen = set()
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


def build_p3_orb3_closure(t0: float) -> dict:
    print("=== Building P3 ORB3[3] + 3277 complete closure ===", flush=True)
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols3 = cols_from_3col(orbs3[3])
    fixed4 = cols3 + [3277]
    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES_L]
    bt3 = [TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    c7_3 = [m for m in ALL_MASKS_L[7] if all((m & c).bit_count() in P3_AP["7_8"] for c in cols3) and not any((m & t) == t for t in bt3)]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
    bt4 = [TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [m for m in c7_3 if (m & 3277).bit_count() in P3_AP["7_7"] and not any((m & t) == t for t in bt4)]
    orbs5 = {}
    for m in cand5:
        orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
    s5 = {int(ms[0]): sorted(int(x) for x in ms) for _, ms in orbs5.items()}

    # Upstream Wave-1 killed 5 orbits (verified in zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215.json.xz)
    w1_upstream = [4887, 12375, 12630, 13077, 12629]
    for r in w1_upstream:
        del s5[r]

    peel_order = [1367, 4439, 4879, 13063, 13070]
    peeled_5col = []
    for rep5 in peel_order:
        cur_pool = sorted(m for ms in s5.values() for m in ms)
        node = close_fixed5_node(fixed4 + [rep5], cur_pool, f"P3_ORB3_rep5_{rep5}")
        peeled_5col.append({"rep5": rep5, "orb_size": len(s5[rep5]), "pool_in": len(cur_pool), "node": node})
        del s5[rep5]
        print(f"  [P3 ORB3+3277] peeled rep5={rep5} ({time.time()-t0:.1f}s)", flush=True)

    core3 = sorted(m for r, ms in s5.items() if r not in T5461_SET for m in ms)
    require(core3 == [3889, 12529, 13069], f"Unexpected core3: {core3}")

    clqs3, _ = enum_t5461_clqs(fixed4, "orb3")
    t5461_branches = []
    rem_m1 = {7: 8, 6: 7, 5: 1}
    for k in (5, 6, 7, 8):
        rk = dict(rem_m1)
        rk[7] -= k
        need_core = rk[7]
        for b_idx, K in enumerate(clqs3[k]):
            c_dir = extract_farkas_cert(fixed4 + K, rk, P3_AP, allowed_c7=core3)
            if c_dir is not None:
                t5461_branches.append({"k_t5461": k, "branch_idx": b_idx, "K_t5461": K, "mode": "DIRECT", "cert": c_dir})
            else:
                sub_kills = []
                for sub in itertools.combinations(core3, need_core):
                    sub_kills.append({"subset": list(sub), "cert": certify_12col_leaf(fixed4 + K + list(sub))})
                t5461_branches.append({"k_t5461": k, "branch_idx": b_idx, "K_t5461": K, "mode": "SUBSET_SPLIT", "subset_kills": sub_kills})
    print(f"  [P3 ORB3+3277] T5461 {len(t5461_branches)} branches closed ({time.time()-t0:.1f}s)", flush=True)
    return {
        "profile": P3_STR,
        "orb3_idx": 3,
        "cols3": cols3,
        "fixed_4th_col": 3277,
        "upstream_w1_killed_reps": w1_upstream,
        "peeled_5col_orbits": peeled_5col,
        "core_non5461_masks": core3,
        "t5461_branches": t5461_branches,
    }


def build_p3_orb16_closure(t0: float) -> dict:
    print("=== Building P3 ORB3[16] complete closure ===", flush=True)
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols16 = cols_from_3col(orbs3[16])
    rem_base = {7: 9, 6: 7, 5: 1}
    rem_m1 = {7: 8, 6: 7, 5: 1}
    rem_m2 = {7: 7, 6: 7, 5: 1}

    cf3 = [sum(1 for c in cols16 if (c & t) == t) for t in TRIPLES_L]
    bt3 = [TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    c7_0 = [
        m for m in ALL_MASKS_L[7]
        if all((m & c).bit_count() in P3_AP["7_8"] for c in cols16)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4 = {}
    for m in c7_0:
        orbs4.setdefault(canon4_w8887(cols16 + [m]), []).append(m)
    items4 = sorted(orbs4.items())
    certs4 = batch_extract_farkas([(cols16 + [int(ms[0])], rem_m1, P3_AP, c7_0) for _, ms in items4])
    w0_killed, surv4 = {}, {}
    for (_, ms), cert in zip(items4, certs4):
        rep = int(ms[0])
        if cert is not None:
            w0_killed[str(rep)] = {"orb_size": len(ms), "cert": cert}
        else:
            surv4[rep] = sorted(int(x) for x in ms)
    print(f"  [P3 ORB16] Wave0 killed={len(w0_killed)}, surv4={len(surv4)} ({time.time()-t0:.1f}s)", flush=True)

    sieve_waves = []
    for w_idx in range(1, 4):
        cur_pool = sorted(m for ms in surv4.values() for m in ms)
        wave_kills = {}
        for rep4 in sorted(surv4.keys()):
            if rep4 in T5461_SET or rep4 in (4303, 12367, 1807, 3847):
                continue
            fixed4 = cols16 + [rep4]
            cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
            bt4 = [TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
            cand5 = [m for m in cur_pool if (m & rep4).bit_count() in P3_AP["7_7"] and not any((m & t) == t for t in bt4)]
            orbs5 = {}
            for m in cand5:
                orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
            items5 = sorted(orbs5.items())
            certs5 = batch_extract_farkas([(fixed4 + [int(ms5[0])], rem_m2, P3_AP, cur_pool) for _, ms5 in items5])
            k5_certs, surv5 = {}, []
            for (_, ms5), c5 in zip(items5, certs5):
                r5 = int(ms5[0])
                if c5 is not None:
                    k5_certs[str(r5)] = {"orb_size": len(ms5), "cert": c5}
                else:
                    surv5.extend(int(x) for x in ms5)
            surv5.sort()
            fc = {"kind": "TRIVIAL", "reason": "POOL_LT_W7"} if len(surv5) < 8 else extract_farkas_cert(fixed4, rem_m1, P3_AP, allowed_c7=surv5)
            if fc is not None:
                wave_kills[str(rep4)] = {"orb_size": len(surv4[rep4]), "sub_kills": k5_certs, "surv5_count": len(surv5), "final_cert": fc}
        if not wave_kills:
            break
        for r_str in wave_kills:
            del surv4[int(r_str)]
        sieve_waves.append({"wave": w_idx, "killed": wave_kills})
        print(f"  [P3 ORB16] 5-col Wave{w_idx}: killed={len(wave_kills)}, left={len(surv4)} ({time.time()-t0:.1f}s)", flush=True)

    # Peel remaining non-core32 non-T5461 4-col orbits (e.g. 5207, 1367, 1359) largest first!
    rem_non_core = sorted(
        [r for r in surv4 if r not in T5461_SET and r not in (4303, 12367, 1807, 3847)],
        key=lambda r: len(surv4[r]),
        reverse=True,
    )
    peeled_4col = []
    for rep4 in rem_non_core:
        cur_pool = sorted(m for ms in surv4.values() for m in ms)
        fixed4 = cols16 + [rep4]
        cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
        bt4 = [TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
        cand5 = [m for m in cur_pool if m != rep4 and (m & rep4).bit_count() in P3_AP["7_7"] and not any((m & t) == t for t in bt4)]
        # Group by 16-box pointwise stabilizer G_4^pt (fixes cols16 and rep4 pointwise -> preserves cur_pool!)
        box5 = {}
        for m in cand5:
            box5.setdefault(canon_pointwise_box(fixed4, m), []).append(m)
        b_items = sorted(box5.items())
        b_certs = batch_extract_farkas([(fixed4 + [int(ms5[0])], rem_m2, P3_AP, cur_pool) for _, ms5 in b_items])
        box5_farkas_kills = {}
        surv_box5 = []
        for (_, ms5), c5 in zip(b_items, b_certs):
            r5 = int(ms5[0])
            if c5 is not None:
                box5_farkas_kills[str(r5)] = {"orb_size": len(ms5), "cert": c5}
            else:
                surv_box5.append(sorted(int(x) for x in ms5))
        surv_box5.sort(key=lambda ms: (-len(ms), ms[0]))
        rem5_pool = sorted(m for ms in surv_box5 for m in ms)
        peel5_steps = []
        tail_cert = None
        for ms5 in surv_box5:
            if len(rem5_pool) < 8:
                tail_cert = {"kind": "TRIVIAL", "reason": "POOL_LT_W7"}
                break
            fc_tail = extract_farkas_cert(fixed4, rem_m1, P3_AP, allowed_c7=rem5_pool)
            if fc_tail is not None:
                tail_cert = fc_tail
                break
            r5 = ms5[0]
            node5 = close_fixed5_node(fixed4 + [r5], rem5_pool, f"P3_ORB16_r4_{rep4}_r5_{r5}")
            peel5_steps.append({"rep5": r5, "orb_size": len(ms5), "rem5_pool_before": len(rem5_pool), "node": node5})
            ms5_set = set(ms5)
            rem5_pool = [x for x in rem5_pool if x not in ms5_set]
        if tail_cert is None:
            tail_cert = {"kind": "TRIVIAL", "reason": "POOL_LT_W7"} if len(rem5_pool) < 8 else extract_farkas_cert(fixed4, rem_m1, P3_AP, allowed_c7=rem5_pool)
            require(tail_cert is not None, f"Failed tail closure on rep4={rep4}")
        peeled_4col.append({
            "rep4": rep4,
            "orb_size": len(surv4[rep4]),
            "pool_in": len(cur_pool),
            "cand5_count": len(cand5),
            "box5_farkas_kills": box5_farkas_kills,
            "peel5_steps": peel5_steps,
            "rem5_pool_after": len(rem5_pool),
            "tail_cert": tail_cert,
        })
        del surv4[rep4]
        print(f"  [P3 ORB16] peeled 4-col rep4={rep4} steps={len(peel5_steps)} ({time.time()-t0:.1f}s)", flush=True)

    core_non5461 = sorted(m for r, ms in surv4.items() if r not in T5461_SET for m in ms)
    require(len(core_non5461) == 32, f"Expected 32 core32_p2 masks, got {len(core_non5461)}")

    clqs16, pauts16 = enum_t5461_clqs(cols16, "orb16")
    t5461_branches = []
    for k in (5, 6, 7, 8):
        rk = dict(rem_base)
        rk[7] -= k
        need_core = rk[7]  # 4, 3, 2, 1
        for b_idx, K in enumerate(clqs16[k]):
            fixed_k = cols16 + K
            cf_k = [sum(1 for col in fixed_k if (col & t) == t) for t in TRIPLES_L]
            bt_k = [TRIPLES_L[i] for i, v in enumerate(cf_k) if v >= 2]
            compat = [
                m for m in core_non5461
                if all((m & col).bit_count() in P3_AP["7_7"] for col in K)
                and not any((m & t) == t for t in bt_k)
            ]
            c_dir = extract_farkas_cert(fixed_k, rk, P3_AP, allowed_c7=compat)
            if c_dir is not None:
                t5461_branches.append({
                    "k_t5461": k,
                    "branch_idx": b_idx,
                    "K_t5461": K,
                    "mode": "DIRECT",
                    "compat_count": len(compat),
                    "cert": c_dir,
                })
                continue
            if need_core == 1:
                single_kills = [{"mask": m, "cert": certify_12col_leaf(fixed_k + [m])} for m in compat]
                t5461_branches.append({
                    "k_t5461": k,
                    "branch_idx": b_idx,
                    "K_t5461": K,
                    "mode": "SINGLE_SPLIT",
                    "compat_count": len(compat),
                    "single_kills": single_kills,
                })
                continue
            stab = get_orb16_k_stabilizer(cols16, pauts16, K)
            pairs = []
            for i in range(len(compat)):
                m1 = compat[i]
                for m2 in compat[i + 1 :]:
                    if (m1 & m2).bit_count() not in P3_AP["7_7"]:
                        continue
                    inter = m1 & m2
                    if any(((inter & t) == t and cf_k[ti] >= 1) for ti, t in enumerate(TRIPLES_L)):
                        continue
                    pairs.append((m1, m2))
            pair_orbs = {}
            for p in pairs:
                best = None
                for pi in stab:
                    q = tuple(sorted((apply_perm(p[0], pi), apply_perm(p[1], pi))))
                    if best is None or q < best:
                        best = q
                pair_orbs.setdefault(best, []).append(p)
            p_items = sorted(pair_orbs.items())
            if need_core == 2:
                pair_leaf_kills = {}
                for p_rep, p_members in p_items:
                    pair_leaf_kills[f"{p_rep[0]}_{p_rep[1]}"] = {
                        "pair": list(p_rep),
                        "orb_size": len(p_members),
                        "cert": certify_12col_leaf(fixed_k + list(p_rep)),
                    }
                t5461_branches.append({
                    "k_t5461": k,
                    "branch_idx": b_idx,
                    "K_t5461": K,
                    "mode": "PAIR_LEAF_SPLIT",
                    "compat_count": len(compat),
                    "total_pairs": len(pairs),
                    "pair_leaf_kills": pair_leaf_kills,
                })
            else:
                rk_m2 = dict(rk)
                rk_m2[7] -= 2
                p_certs = batch_extract_farkas([(fixed_k + list(p_rep), rk_m2, P3_AP, compat) for p_rep, _ in p_items])
                pair_kills, surv_pairs = {}, []
                for (p_rep, p_members), cp in zip(p_items, p_certs):
                    if cp is not None:
                        pair_kills[f"{p_rep[0]}_{p_rep[1]}"] = {"pair": list(p_rep), "orb_size": len(p_members), "cert": cp}
                    else:
                        surv_pairs.extend(p_members)
                adj_c = {m: set() for m in compat}
                for m1, m2 in surv_pairs:
                    adj_c[m1].add(m2)
                    adj_c[m2].add(m1)
                found_clqs = []

                def bt_clq(cur, cands):
                    if len(cur) == need_core:
                        found_clqs.append(list(cur))
                        return
                    need_more = need_core - len(cur)
                    for idx_c, m in enumerate(cands):
                        if len(cands) - idx_c < need_more:
                            break
                        if any((a & b & m).bit_count() >= 3 for a, b in itertools.combinations(cur, 2)):
                            continue
                        nxt_c = [x for x in cands[idx_c + 1 :] if x in adj_c[m]]
                        if len(nxt_c) >= need_more - 1:
                            bt_clq(cur + [m], nxt_c)

                bt_clq([], sorted(adj_c.keys()))
                clq_kills = [{"clique": clq, "cert": certify_12col_leaf(fixed_k + clq)} for clq in found_clqs]
                t5461_branches.append({
                    "k_t5461": k,
                    "branch_idx": b_idx,
                    "K_t5461": K,
                    "mode": "PAIR_AND_CLQ",
                    "compat_count": len(compat),
                    "total_pairs": len(pairs),
                    "pair_orb_kills": pair_kills,
                    "surv_pair_count": len(surv_pairs),
                    "clq_kills": clq_kills,
                })
    print(f"  [P3 ORB16] T5461 {len(t5461_branches)} branches closed ({time.time()-t0:.1f}s)", flush=True)
    return {
        "profile": P3_STR,
        "orb3_idx": 16,
        "cols3": cols16,
        "wave0_4col_kills": w0_killed,
        "sieve_5col_waves": sieve_waves,
        "peeled_4col_orbits": peeled_4col,
        "core_non5461_masks": core_non5461,
        "t5461_branches": t5461_branches,
    }


def main() -> None:
    t0 = time.time()
    out_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "..",
        "zar14x20_w134_n8eq3_p3_closure_certs_20261221.json.xz",
    )
    p3_orb3 = build_p3_orb3_closure(t0)
    p3_orb16 = build_p3_orb16_closure(t0)
    bundle = {
        "schema_version": "zar14x20_w134_n8eq3_p3_complete_closure_v1",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "author": "Alp Albayrak (ORCID 0009-0008-9737-4477)",
        "package_code": "FLEX-202612150740-FDEFA9",
        "profile": P3_STR,
        "status": "CLOSED",
        "upstream_final4_bundle": "zar14x20_w134_n8eq3_final4_certs_20261212.json.xz",
        "upstream_final4_sha256": "6ed3feca0e391dc069ac15e2b441196e5d733b758585c58f50c288aa0196c220",
        "upstream_p3_orb2_orb7_bundle": "zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215.json.xz",
        "upstream_p3_orb2_orb7_sha256": "918a7387bebfd6f71f3630e49bcd7eaf813b45b43ce23aadef49b8257cde254e",
        "ap_p3": P3_AP,
        "profiles": {
            P3_STR: {
                "status": "CLOSED",
                "closed_orbits_upstream_final4": 26,
                "closed_orbits_upstream_p3_orb2_orb7": [2, 7],
                "closed_orbits_this_bundle": [3, 16],
                "remaining_open_orb3_indices": [],
            }
        },
        "p3_orb3_closure": p3_orb3,
        "p3_orb16_closure": p3_orb16,
    }
    raw = json.dumps(bundle, separators=(",", ":")).encode("utf-8")
    require(36 not in raw, "ASCII-36 byte found in generated JSON")
    with lzma.open(out_path, "wb", preset=9) as f:
        f.write(raw)
    comp = open(out_path, "rb").read()
    sha = hashlib.sha256(comp).hexdigest()
    print(
        f"P3_COMPLETE_CLOSURE_DONE in {time.time()-t0:.2f}s | Raw={len(raw)} B | XZ={len(comp)} B | SHA256={sha}",
        flush=True,
    )


if __name__ == "__main__":
    main()
