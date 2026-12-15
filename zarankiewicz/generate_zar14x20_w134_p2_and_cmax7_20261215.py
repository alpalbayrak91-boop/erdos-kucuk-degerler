#!/usr/bin/env python3
"""Generate exact-integer Farkas certificate bundle for Zarankiewicz z(14, 20; 3, 3) at w = 134:
  1. Complete closure of P2 = 8:3,7:10,6:5,5:2 on its last remaining orbit ORB3[3]
     (building on FINAL4 Pure-RUP LRAT barriers orb3_typeA_pigeonhole_max4 and
      fano_orb3_3277_tight77_t5461_kmax8_pure_rup_lrat, and P1P2 closure of P2 ORB3[16]).
  2. Exact-integer Farkas 2-column (7,7) overlap narrowing across all 10 open c_max = 7
     (n_8 = 0) profiles + 3-column (7,7,7) orbit elimination on all 3 n_7 = 18 profiles
     (20/60 3-col orbits certified infeasible).
"""
import hashlib
import itertools
import json
import lzma
import os
import sys
import time
import multiprocessing as _mp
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

AP_TIGHT = {
    "5_5": [0, 1, 2, 3, 4],
    "5_6": [0, 1, 2, 3, 4],
    "5_7": [0, 1, 2, 3, 4],
    "5_8": [1, 2, 3, 4],
    "6_6": [0, 1, 2, 3, 4],
    "6_7": [1, 2, 3, 4],
    "6_8": [1, 2, 3, 4],
    "7_7": [2, 3, 4],
    "7_8": [2, 3, 4],
    "8_8": [3, 4],
}

OPEN10_CMAX7 = [
    ("7:18,6:1,2:1", {7: 18, 6: 1, 2: 1}),
    ("7:18,5:1,3:1", {7: 18, 5: 1, 3: 1}),
    ("7:18,4:2", {7: 18, 4: 2}),
    ("7:17,6:2,3:1", {7: 17, 6: 2, 3: 1}),
    ("7:17,6:1,5:1,4:1", {7: 17, 6: 1, 5: 1, 4: 1}),
    ("7:17,5:3", {7: 17, 5: 3}),
    ("7:16,6:3,4:1", {7: 16, 6: 3, 4: 1}),
    ("7:16,6:2,5:2", {7: 16, 6: 2, 5: 2}),
    ("7:15,6:4,5:1", {7: 15, 6: 4, 5: 1}),
    ("7:14,6:6", {7: 14, 6: 6}),
]

WORKERS = int(os.environ.get("ZAR_WORKERS", "2"))
_POOL = None


def get_pool():
    global _POOL
    if _POOL is None and WORKERS > 1:
        _POOL = _mp.get_context('spawn').Pool(WORKERS)
    return _POOL


def enum_3col_orbits(c1, c2, c3):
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


def cols_from_3col(s3):
    cols = [0, 0, 0]
    r = 0
    for b, cnt in enumerate(s3):
        for _ in range(cnt):
            for j in range(3):
                if (b >> (2 - j)) & 1:
                    cols[j] |= 1 << r
            r += 1
    return cols


def canon5_s3(cols):
    sigs = [sum(((cols[j] >> r) & 1) << (4 - j) for j in range(5)) for r in range(R_ROWS)]
    best = None
    for perm in itertools.permutations(range(3)):
        cnt = [0] * 32
        for s in sigs:
            b0 = (s >> (4 - perm[0])) & 1
            b1 = (s >> (4 - perm[1])) & 1
            b2 = (s >> (4 - perm[2])) & 1
            ns = (b0 << 4) | (b1 << 3) | (b2 << 2) | (s & 3)
            cnt[ns] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    return best


def canon6_32box(cols):
    sigs = [sum(((cols[j] >> r) & 1) << j for j in range(6)) for r in range(R_ROWS)]
    cnt = [0] * 64
    for s in sigs:
        cnt[s] += 1
    return tuple(cnt)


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
        if len(ms) == 0:
            return cf, None, f"POOL_LT_W{w}"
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

    inc_blocks_int = []
    inc_blocks = []
    w_counts = []
    ubs_list = []
    w_ubs_int = []
    for w in rem_w:
        ms_arr = by_w[w]
        blk_b = ((act_t[:, None] & ms_arr[None, :]) == act_t[:, None])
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

    rp0 = linprog(np.zeros(n_var, dtype=np.float64), A_ub=A_ub_x, b_ub=act_cap, A_eq=sp.csc_matrix(A_eq_x), b_eq=b_eq, bounds=bds0, method="highs")
    if rp0.status != 2:
        return None

    c_obj = np.zeros(n_var + 1, dtype=np.float64)
    c_obj[-1] = 1.0
    A_ub = sp.hstack([A_ub_x, sp.csc_matrix(-np.ones((n_ub, 1), dtype=np.float64))], format="csc")
    A_eq = sp.hstack([sp.csc_matrix(A_eq_x), sp.csc_matrix((len(rem_w), 1), dtype=np.float64)], format="csc")
    bds = bds0 + [(0.0, None)]

    res = linprog(c_obj, A_ub=A_ub, b_ub=act_cap, A_eq=A_eq, b_eq=b_eq, bounds=bds, method="highs")
    if res.status != 0 or res.fun <= 1e-9:
        return None

    y_ub_f = -res.ineqlin.marginals
    y_eq_f = -res.eqlin.marginals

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


def enum_t5461_clqs_orb3(fixed4, ap_eff):
    cf0 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
    t1 = [TRIPLES_L[i] for i, v in enumerate(cf0) if v == 1]
    t2 = [TRIPLES_L[i] for i, v in enumerate(cf0) if v >= 2]
    valid_t = [
        m for m in T5461_L
        if all((m & c).bit_count() in ap_eff["7_7" if c.bit_count() == 7 else "7_8"] for c in fixed4)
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

    def to_v7(m):
        return sum((((m >> (2 * p + 1)) & 1) << p) for p in range(7))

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
                mp = tuple(sorted(sum(((((v ^ fl) >> p) & 1) << pm[p]) for p in range(7)) for v in vs))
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
    return orbs


def p2_orb3_setup():
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols3 = cols_from_3col(orbs3[3])
    fixed4 = cols3 + [3277]
    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES_L]
    bt3 = [TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    c7_3 = [m for m in ALL_MASKS_L[7] if all((m & c).bit_count() in AP_TIGHT["7_8"] for c in cols3) and not any((m & t) == t for t in bt3)]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
    bt4 = [TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [m for m in c7_3 if (m & 3277).bit_count() in AP_TIGHT["7_7"] and not any((m & t) == t for t in bt4)]
    orbs5 = {}
    for m in cand5:
        orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
    s5 = {int(ms[0]): sorted(ms) for _, ms in orbs5.items()}
    return cols3, fixed4, cand5, s5


def build_p2_w12_and_t5461(t0):
    cols3, fixed4, cand5, s5 = p2_orb3_setup()
    rem_m1 = {7: 9, 6: 5, 5: 2}
    rem_m2 = {7: 8, 6: 5, 5: 2}
    rem_m3 = {7: 7, 6: 5, 5: 2}
    rem_c7done = {6: 5, 5: 2}

    w1_targets = [4887, 12375, 12629, 12630, 13070, 13077]
    w1_kills = {}
    for rep5 in w1_targets:
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES_L]
        bt5 = [TRIPLES_L[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [m for m in cand5 if (m & rep5).bit_count() in AP_TIGHT["7_7"] and not any((m & t) == t for t in bt5)]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        items6 = sorted(orbs6.items())
        certs6 = batch_extract_farkas([(fixed5 + [int(ms6[0])], rem_m3, AP_TIGHT, cand5) for _, ms6 in items6])
        sub6_kills = {}
        surv_m3 = []
        for (_, ms6), c6 in zip(items6, certs6):
            r6 = int(ms6[0])
            if c6 is not None:
                sub6_kills[str(r6)] = {"orb_size": len(ms6), "cert": c6}
            else:
                surv_m3.extend(int(x) for x in ms6)
        surv_m3.sort()
        fc = {"kind": "TRIVIAL", "reason": "POOL_LT_W7"} if len(surv_m3) < rem_m2[7] else extract_farkas_cert(fixed5, rem_m2, AP_TIGHT, allowed_c7=surv_m3)
        if fc is None:
            raise RuntimeError(f"Wave1 rep5={rep5} failed!")
        w1_kills[str(rep5)] = {"orb_size": len(s5[rep5]), "sub6_kills": sub6_kills, "surv_m3_count": len(surv_m3), "final_cert": fc}
        del s5[rep5]
    print(f"[p2_w12] Wave 1 done ({time.time()-t0:.1f}s)", flush=True)

    w2_kills = {}
    for rep5 in [4879, 13063]:
        cur_pool = sorted(m for ms in s5.values() for m in ms)
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES_L]
        bt5 = [TRIPLES_L[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [m for m in cur_pool if (m & rep5).bit_count() in AP_TIGHT["7_7"] and not any((m & t) == t for t in bt5)]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        items6 = sorted(orbs6.items())
        certs6 = batch_extract_farkas([(fixed5 + [int(ms6[0])], rem_m3, AP_TIGHT, cur_pool) for _, ms6 in items6])
        sub6_kills = {}
        surv_m3 = []
        for (_, ms6), c6 in zip(items6, certs6):
            r6 = int(ms6[0])
            if c6 is not None:
                sub6_kills[str(r6)] = {"orb_size": len(ms6), "cert": c6}
            else:
                surv_m3.extend(int(x) for x in ms6)
        surv_m3.sort()
        pool = list(surv_m3)
        iter_rounds = []
        fc_final = None
        for it in range(5):
            m_certs = batch_extract_farkas([(fixed5 + [m], rem_m3, AP_TIGHT, pool) for m in pool])
            r_kills = {}
            nxt = []
            for m, cm in zip(pool, m_certs):
                if cm is not None:
                    r_kills[str(m)] = cm
                else:
                    nxt.append(m)
            iter_rounds.append({"iter": it, "pool_in": len(pool), "pool_out": len(nxt), "kills": r_kills})
            if len(nxt) < rem_m2[7]:
                fc_final = {"kind": "TRIVIAL", "reason": "POOL_LT_W7"}
                break
            fc2 = extract_farkas_cert(fixed5, rem_m2, AP_TIGHT, allowed_c7=nxt)
            if fc2 is not None:
                fc_final = fc2
                break
            pool = nxt
        if fc_final is None:
            raise RuntimeError(f"Wave2 rep5={rep5} failed!")
        w2_kills[str(rep5)] = {"orb_size": len(s5[rep5]), "sub6_kills": sub6_kills, "iter_rounds": iter_rounds, "final_cert": fc_final}
        del s5[rep5]
        print(f"[p2_w12] Wave 2 rep5={rep5} done ({time.time()-t0:.1f}s)", flush=True)

    core3 = [3889, 12529, 13069]
    clqs3 = enum_t5461_clqs_orb3(fixed4, AP_TIGHT)
    t5461_branches = []
    for k in (6, 7, 8):
        rk = dict(rem_m1)
        rk[7] -= k
        need_core = rk[7]
        for b_idx, K in enumerate(clqs3[k]):
            c_dir = extract_farkas_cert(fixed4 + K, rk, AP_TIGHT, allowed_c7=core3)
            if c_dir is not None:
                t5461_branches.append({"k_t5461": k, "branch_idx": b_idx, "K_t5461": K, "mode": "DIRECT", "cert": c_dir})
            else:
                sub_kills = []
                for sub in itertools.combinations(core3, need_core):
                    c_sub = extract_farkas_cert(fixed4 + K + list(sub), rem_c7done, AP_TIGHT, allowed_c7=[])
                    if c_sub is None:
                        raise RuntimeError(f"T5461 k={k} b={b_idx} sub={sub} failed!")
                    sub_kills.append({"subset": list(sub), "cert": c_sub})
                t5461_branches.append({"k_t5461": k, "branch_idx": b_idx, "K_t5461": K, "mode": "SUBSET_SPLIT", "subset_kills": sub_kills})
    print(f"[p2_w12] T5461 {len(t5461_branches)} branches done ({time.time()-t0:.1f}s)", flush=True)
    return {"cols3": cols3, "wave1_6col_kills": w1_kills, "wave2_iter7_kills": w2_kills, "core_non5461_masks": core3, "t5461_branches": t5461_branches}


def build_p2_w3_single(rep5, t0):
    cols3, fixed4, cand5, s5 = p2_orb3_setup()
    for r in [4887, 12375, 12629, 12630, 13070, 13077, 4879, 13063]:
        del s5[r]
    cur_pool = sorted(m for ms in s5.values() for m in ms)
    rem_m3 = {7: 7, 6: 5, 5: 2}
    rem_m4 = {7: 6, 6: 5, 5: 2}
    rem_c7done = {6: 5, 5: 2}
    fixed5 = fixed4 + [rep5]
    cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES_L]
    bt5 = [TRIPLES_L[i] for i, v in enumerate(cf5) if v >= 2]
    t1_5 = [TRIPLES_L[i] for i, v in enumerate(cf5) if v == 1]
    cand6 = [m for m in cur_pool if (m & rep5).bit_count() in AP_TIGHT["7_7"] and not any((m & t) == t for t in bt5)]
    orbs6 = {}
    for m in cand6:
        orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
    items6 = sorted(orbs6.items())
    certs6 = batch_extract_farkas([(fixed5 + [int(ms6[0])], rem_m3, AP_TIGHT, cur_pool) for _, ms6 in items6])
    sub6_kills = {}
    surv_m3 = []
    for (_, ms6), c6 in zip(items6, certs6):
        r6 = int(ms6[0])
        if c6 is not None:
            sub6_kills[str(r6)] = {"orb_size": len(ms6), "cert": c6}
        else:
            surv_m3.extend(int(x) for x in ms6)
    surv_m3.sort()
    m_certs = batch_extract_farkas([(fixed5 + [m], rem_m3, AP_TIGHT, surv_m3) for m in surv_m3])
    r0_kills = {}
    pool56 = []
    for m, cm in zip(surv_m3, m_certs):
        if cm is not None:
            r0_kills[str(m)] = cm
        else:
            pool56.append(m)
    n = len(pool56)
    edges = []
    for i in range(n):
        for j in range(i + 1, n):
            m1, m2 = pool56[i], pool56[j]
            if (m1 & m2).bit_count() not in AP_TIGHT["7_7"]:
                continue
            inter = m1 & m2
            if any((inter & t) == t for t in t1_5):
                continue
            edges.append((i, j))
    print(f"[p2_w3_{rep5}] pool56={n}, edges={len(edges)}, starting pair extraction ({time.time()-t0:.1f}s)", flush=True)
    pair_certs = batch_extract_farkas([(fixed5 + [pool56[i], pool56[j]], rem_m4, AP_TIGHT, pool56) for i, j in edges])
    pair_kills = {}
    surv_edges = []
    for (i, j), cp in zip(edges, pair_certs):
        if cp is not None:
            pair_kills[f"{pool56[i]}_{pool56[j]}"] = cp
        else:
            surv_edges.append((i, j))
    adj = [0] * n
    for i, j in surv_edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    found8 = []

    def bt(cur_idx, cur_masks, cand_bits):
        if len(cur_idx) == 8:
            found8.append(list(cur_masks))
            return
        if len(cur_idx) + cand_bits.bit_count() < 8:
            return
        b = cand_bits
        while b:
            lsb = b & -b
            v = lsb.bit_length() - 1
            b ^= lsb
            mv = pool56[v]
            if all((a & c & mv).bit_count() < 3 for a, c in itertools.combinations(cur_masks, 2)):
                bt(cur_idx + [v], cur_masks + [mv], b & adj[v])

    bt([], [], (1 << n) - 1)
    clq_certs = batch_extract_farkas([(fixed5 + clq, rem_c7done, AP_TIGHT, []) for clq in found8])
    clq_kills = []
    for clq, cc in zip(found8, clq_certs):
        if cc is None:
            raise RuntimeError(f"Wave3 rep5={rep5} surviving 8-clique {clq}!")
        clq_kills.append({"clique": clq, "cert": cc})
    print(f"[p2_w3_{rep5}] DONE: pairs={len(pair_kills)}/{len(edges)}, clq8={len(clq_kills)} ({time.time()-t0:.1f}s)", flush=True)
    return {
        "orb_size": len(s5[rep5]),
        "sub6_kills": sub6_kills,
        "iter0_pool_in": len(surv_m3),
        "iter0_pool_out": len(pool56),
        "iter0_kills": r0_kills,
        "pool56_masks": pool56,
        "total_pairs": len(edges),
        "pair_kills": pair_kills,
        "surv_pair_count": len(surv_edges),
        "clq8_kills": clq_kills,
    }


def build_cmax7_frontier_certs(t0):
    orbs777 = enum_3col_orbits(7, 7, 7)
    valid_orbs777 = []
    for s3 in orbs777:
        cols = cols_from_3col(s3)
        if all((cols[i] & cols[j]).bit_count() in (2, 3, 4) for i in range(3) for j in range(i + 1, 3)):
            valid_orbs777.append((list(s3), cols))

    records = []
    for pstr, pc in OPEN10_CMAX7:
        rem2 = dict(pc)
        rem2[7] -= 2
        ov_jobs = []
        for ov in range(8):
            c1 = (1 << 7) - 1
            c2 = ((1 << ov) - 1) | (((1 << (7 - ov)) - 1) << 7)
            ov_jobs.append(([c1, c2], rem2, None, None))
        ov_certs = batch_extract_farkas(ov_jobs)
        ov_kills = {}
        surv_ovs = []
        for ov, (cols2, _, _, _), cert in zip(range(8), ov_jobs, ov_certs):
            if cert is not None:
                ov_kills[str(ov)] = {"cols2": cols2, "cert": cert}
            else:
                surv_ovs.append(ov)
        orb3_kills = {}
        orb3_surv = []
        if surv_ovs == [2, 3, 4]:
            rem3 = dict(pc)
            rem3[7] -= 3
            ap3 = {"7_7": [2, 3, 4]}
            jobs = [(cols, rem3, ap3, None) for _, cols in valid_orbs777]
            certs3 = batch_extract_farkas(jobs)
            for idx, ((s3, cols), c3) in enumerate(zip(valid_orbs777, certs3)):
                if c3 is not None:
                    orb3_kills[str(idx)] = {"s3": s3, "cols3": cols, "cert": c3}
                else:
                    orb3_surv.append(idx)
        records.append({
            "profile": pstr,
            "counts": {str(k): v for k, v in pc.items()},
            "ov77_kills": ov_kills,
            "ov77_surv": surv_ovs,
            "orb777_total": len(valid_orbs777) if surv_ovs == [2, 3, 4] else 0,
            "orb777_kills": orb3_kills,
            "orb777_surv": orb3_surv,
        })
        print(f"[c_max=7] {pstr:18s}: ov77_surv={surv_ovs}, orb777_killed={len(orb3_kills)} ({time.time()-t0:.1f}s)", flush=True)
    return records


def main():
    t0 = time.time()
    mode = os.environ.get("ZAR_MODE", "all")
    out_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "zar14x20_w134_p2_and_cmax7_certs_20261215.json.xz",
    )
    if mode == "p2_w1":
        cols3, fixed4, cand5, s5 = p2_orb3_setup()
        rem_m2 = {7: 8, 6: 5, 5: 2}; rem_m3 = {7: 7, 6: 5, 5: 2}
        w1_kills = {}
        for rep5 in [4887, 12375, 12629, 12630, 13070, 13077]:
            fixed5 = fixed4 + [rep5]
            cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES_L]
            bt5 = [TRIPLES_L[i] for i, v in enumerate(cf5) if v >= 2]
            cand6 = [m for m in cand5 if (m & rep5).bit_count() in AP_TIGHT["7_7"] and not any((m & t) == t for t in bt5)]
            orbs6 = {}
            for m in cand6: orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
            items6 = sorted(orbs6.items())
            certs6 = batch_extract_farkas([(fixed5 + [int(ms6[0])], rem_m3, AP_TIGHT, cand5) for _, ms6 in items6])
            sub6_kills, surv_m3 = {}, []
            for (_, ms6), c6 in zip(items6, certs6):
                r6 = int(ms6[0])
                if c6 is not None: sub6_kills[str(r6)] = {"orb_size": len(ms6), "cert": c6}
                else: surv_m3.extend(int(x) for x in ms6)
            surv_m3.sort()
            fc = {"kind": "TRIVIAL", "reason": "POOL_LT_W7"} if len(surv_m3) < rem_m2[7] else extract_farkas_cert(fixed5, rem_m2, AP_TIGHT, allowed_c7=surv_m3)
            if fc is None: raise RuntimeError(f"Wave1 rep5={rep5} failed!")
            w1_kills[str(rep5)] = {"orb_size": len(s5[rep5]), "sub6_kills": sub6_kills, "surv_m3_count": len(surv_m3), "final_cert": fc}
            print(f"[p2_w1] rep5={rep5} done ({time.time()-t0:.1f}s)", flush=True)
        open("part_p2_w1.json", "w").write(json.dumps({"cols3": cols3, "wave1_6col_kills": w1_kills}, separators=(",", ":")))
        return
    elif mode == "p2_w2_t5":
        cols3, fixed4, cand5, s5 = p2_orb3_setup()
        for r in [4887, 12375, 12629, 12630, 13070, 13077]: del s5[r]
        rem_m1 = {7: 9, 6: 5, 5: 2}; rem_m2 = {7: 8, 6: 5, 5: 2}; rem_m3 = {7: 7, 6: 5, 5: 2}; rem_c7done = {6: 5, 5: 2}
        w2_kills = {}
        for rep5 in [4879, 13063]:
            cur_pool = sorted(m for ms in s5.values() for m in ms)
            fixed5 = fixed4 + [rep5]
            cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES_L]
            bt5 = [TRIPLES_L[i] for i, v in enumerate(cf5) if v >= 2]
            cand6 = [m for m in cur_pool if (m & rep5).bit_count() in AP_TIGHT["7_7"] and not any((m & t) == t for t in bt5)]
            orbs6 = {}
            for m in cand6: orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
            items6 = sorted(orbs6.items())
            certs6 = batch_extract_farkas([(fixed5 + [int(ms6[0])], rem_m3, AP_TIGHT, cur_pool) for _, ms6 in items6])
            sub6_kills, surv_m3 = {}, []
            for (_, ms6), c6 in zip(items6, certs6):
                r6 = int(ms6[0])
                if c6 is not None: sub6_kills[str(r6)] = {"orb_size": len(ms6), "cert": c6}
                else: surv_m3.extend(int(x) for x in ms6)
            surv_m3.sort()
            pool = list(surv_m3); iter_rounds = []; fc_final = None
            for it in range(5):
                m_certs = batch_extract_farkas([(fixed5 + [m], rem_m3, AP_TIGHT, pool) for m in pool])
                r_kills, nxt = {}, []
                for m, cm in zip(pool, m_certs):
                    if cm is not None: r_kills[str(m)] = cm
                    else: nxt.append(m)
                iter_rounds.append({"iter": it, "pool_in": len(pool), "pool_out": len(nxt), "kills": r_kills})
                if len(nxt) < rem_m2[7]: fc_final = {"kind": "TRIVIAL", "reason": "POOL_LT_W7"}; break
                fc2 = extract_farkas_cert(fixed5, rem_m2, AP_TIGHT, allowed_c7=nxt)
                if fc2 is not None: fc_final = fc2; break
                pool = nxt
            if fc_final is None: raise RuntimeError(f"Wave2 rep5={rep5} failed!")
            w2_kills[str(rep5)] = {"orb_size": len(s5[rep5]), "sub6_kills": sub6_kills, "iter_rounds": iter_rounds, "final_cert": fc_final}
            del s5[rep5]
            print(f"[p2_w2_t5] rep5={rep5} done ({time.time()-t0:.1f}s)", flush=True)
        core3 = [3889, 12529, 13069]
        clqs3 = enum_t5461_clqs_orb3(fixed4, AP_TIGHT)
        t5461_branches = []
        for k in (6, 7, 8):
            rk = dict(rem_m1); rk[7] -= k; need_core = rk[7]
            for b_idx, K in enumerate(clqs3[k]):
                c_dir = extract_farkas_cert(fixed4 + K, rk, AP_TIGHT, allowed_c7=core3)
                if c_dir is not None:
                    t5461_branches.append({"k_t5461": k, "branch_idx": b_idx, "K_t5461": K, "mode": "DIRECT", "cert": c_dir})
                else:
                    sub_kills = []
                    for sub in itertools.combinations(core3, need_core):
                        c_sub = extract_farkas_cert(fixed4 + K + list(sub), rem_c7done, AP_TIGHT, allowed_c7=[])
                        if c_sub is None: raise RuntimeError(f"T5461 k={k} b={b_idx} sub={sub} failed!")
                        sub_kills.append({"subset": list(sub), "cert": c_sub})
                    t5461_branches.append({"k_t5461": k, "branch_idx": b_idx, "K_t5461": K, "mode": "SUBSET_SPLIT", "subset_kills": sub_kills})
        print(f"[p2_w2_t5] T5461 {len(t5461_branches)} branches done ({time.time()-t0:.1f}s)", flush=True)
        open("part_p2_w2_t5.json", "w").write(json.dumps({"wave2_iter7_kills": w2_kills, "core_non5461_masks": core3, "t5461_branches": t5461_branches}, separators=(",", ":")))
        return
    elif mode == "p2_w3_4439":
        d = build_p2_w3_single(4439, t0)
        open("part_p2_w3_4439.json", "w").write(json.dumps(d, separators=(",", ":")))
        return
    elif mode == "p2_w3_1367":
        d = build_p2_w3_single(1367, t0)
        open("part_p2_w3_1367.json", "w").write(json.dumps(d, separators=(",", ":")))
        return
    elif mode == "cmax7":
        d = build_cmax7_frontier_certs(t0)
        open("part_cmax7.json", "w").write(json.dumps(d, separators=(",", ":")))
        return
    elif mode == "merge":
        w1 = json.loads(open("part_p2_w1.json").read())
        w2 = json.loads(open("part_p2_w2_t5.json").read())
        w12 = {**w1, **w2}
        w3_4439 = json.loads(open("part_p2_w3_4439.json").read())
        w3_1367 = json.loads(open("part_p2_w3_1367.json").read())
        cmax7_recs = json.loads(open("part_cmax7.json").read())
    else:
        w12 = build_p2_w12_and_t5461(t0)
        w3_4439 = build_p2_w3_single(4439, t0)
        w3_1367 = build_p2_w3_single(1367, t0)
        cmax7_recs = build_cmax7_frontier_certs(t0)

    p2_orb3 = {
        "profile": "8:3,7:10,6:5,5:2",
        "orb3_idx": 3,
        "cols3": w12["cols3"],
        "fixed_4th_col": 3277,
        "lrat_barriers_used": [
            "orb3_typeA_pigeonhole_max4",
            "fano_orb3_3277_tight77_t5461_kmax8_pure_rup_lrat",
        ],
        "wave1_6col_kills": w12["wave1_6col_kills"],
        "wave2_iter7_kills": w12["wave2_iter7_kills"],
        "wave3_pair_clq8_kills": {"4439": w3_4439, "1367": w3_1367},
        "core_non5461_masks": w12["core_non5461_masks"],
        "t5461_branches": w12["t5461_branches"],
    }

    bundle = {
        "schema_version": "zar14x20_w134_p2_closure_and_cmax7_exact_farkas_v1",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "author": "Alp Albayrak (ORCID 0009-0008-9737-4477)",
        "upstream_final4_bundle": "zar14x20_w134_n8eq3_final4_certs_20261212.json.xz",
        "upstream_final4_sha256": "6ed3feca0e391dc069ac15e2b441196e5d733b758585c58f50c288aa0196c220",
        "upstream_p1p2_bundle": "zar14x20_w134_n8eq3_p1p2_certs_20261214.json.xz",
        "upstream_p1p2_sha256": "ff1b4f8d50ae8fe2b56c3885addf68c71c0b7c5f51a34ecdaa31d82ae2ab76ff",
        "ap_tight": AP_TIGHT,
        "p2_orb3_closure": p2_orb3,
        "cmax7_frontier_reduction": cmax7_recs,
        "summary": {
            "profile_fully_closed_this_wave": "8:3,7:10,6:5,5:2",
            "orbit_closed_this_wave": ["8:3,7:10,6:5,5:2", 3],
            "total_profiles_before": 1820,
            "total_profiles_after": 1821,
            "total_kst_profiles": 1857,
            "open_n8eq3_profiles_before": 3,
            "open_n8eq3_profiles_after": 2,
            "open_n8eq3_orbits_before": 10,
            "open_n8eq3_orbits_after": 9,
            "open_cmax7_profiles": 10,
            "cmax7_n7eq18_orb777_killed": 20,
            "cmax7_n7eq18_orb777_total": 60,
        },
    }

    raw = json.dumps(bundle, separators=(",", ":")).encode("utf-8")
    with lzma.open(out_path, "wb", preset=9) as f:
        f.write(raw)
    comp = open(out_path, "rb").read()
    sha = hashlib.sha256(comp).hexdigest()
    print(f"DONE in {time.time()-t0:.2f}s! Raw={len(raw)} B, XZ={len(comp)} B, SHA256={sha}", flush=True)


if __name__ == "__main__":
    main()
