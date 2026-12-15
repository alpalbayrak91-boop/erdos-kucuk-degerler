#!/usr/bin/env python3
"""Generate exact-integer Farkas certificate bundle closing:
  P2 = 8:3,7:10,6:5,5:2 on its FINAL remaining orbit ORB3[3]
  (completing 100% closure of P2, and 100% closure of n_8 >= 3, n_7 >= 10).

Builds on the Pure-RUP LRAT / pigeonhole barriers already verified in
zar14x20_w134_n8eq3_final4_certs_20261212.json.xz:
  - orb3_typeA_pigeonhole_max4 (n_A <= 4 < 10 => WLOG 4th col = 3277)
  - fano_orb3_3277_tight77_t5461_kmax8_pure_rup_lrat (|T5461| <= 8)
and on the ORB3[16] closure of P2 already verified in
zar14x20_w134_n8eq3_p1p2_certs_20261214.json.xz.
"""
import hashlib
import itertools
import json
import lzma
import os
import sys
import time
from multiprocessing import Pool as _MPPool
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

WORKERS = int(os.environ.get("ZAR_WORKERS", "2"))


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
            cnt[(b0 << 4) | (b1 << 3) | (b2 << 2) | (s & 3)] += 1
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


def canon7_pair(fixed5, m1, m2):
    s_a, s_b = [], []
    for r in range(R_ROWS):
        base = sum(((fixed5[j] >> r) & 1) << j for j in range(5))
        b1, b2 = (m1 >> r) & 1, (m2 >> r) & 1
        s_a.append((base << 2) | (b1 << 1) | b2)
        s_b.append((base << 2) | (b2 << 1) | b1)
    s_a.sort()
    s_b.sort()
    return tuple(s_a) if s_a <= s_b else tuple(s_b)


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
        for c in fixed_cols:
            wc = int(c).bit_count()
            k1, k2 = (w, wc) if w <= wc else (wc, w)
            x = ms & c
            pop = np.unpackbits(x.view(np.uint8).reshape(-1, 4), axis=1).sum(axis=1)
            keep &= np.isin(pop, ap_eff[f"{k1}_{k2}"])
        ok = [int(m) for m in ms[keep]]
        if len(ok) < rem_dict[w]:
            return cf, None, f"POOL_LT_W{w}"
        by_w[w] = ok
    return cf, by_w, None


def verify_farkas_exact(fixed_cols, rem_dict, ap_eff, cert, allowed_c7=None):
    cf, by_w, trivial = valid_masks_for_lp(fixed_cols, rem_dict, ap_eff, allowed_c7=allowed_c7)
    if cert["kind"] == "TRIVIAL":
        if trivial != cert["reason"]:
            raise RuntimeError(f"Trivial mismatch: got {trivial}, cert {cert['reason']}")
        return True
    if trivial is not None:
        raise RuntimeError(f"Unexpected trivial {trivial} when cert is FARKAS")
    y_ub = {}
    for tidx, val in cert["y_ub"]:
        if not isinstance(tidx, int) or not isinstance(val, int) or val <= 0:
            raise RuntimeError("Invalid y_ub entry")
        if cf[tidx] >= 2:
            raise RuntimeError("y_ub on inactive triple")
        y_ub[tidx] = val
    y_eq = {int(k): int(v) for k, v in cert["y_eq"].items()}
    rhs = sum((2 - cf[tidx]) * val for tidx, val in y_ub.items())
    for w, cnt in rem_dict.items():
        if cnt > 0:
            rhs += cnt * y_eq[w]
    for w, ms in by_w.items():
        ub = 1 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        yw = y_eq[w]
        for m in ms:
            rc = yw
            for tidx, val in y_ub.items():
                if (m & TRIPLES_L[tidx]) == TRIPLES_L[tidx]:
                    rc += val
            if rc < 0:
                rhs += ub * (-rc)
    if rhs >= 0:
        raise RuntimeError(f"Exact Farkas verification failed: rhs={rhs} >= 0")
    return True


def extract_farkas_cert(fixed_cols, rem_dict, ap_eff, allowed_c7=None):
    cf, by_w, trivial = valid_masks_for_lp(fixed_cols, rem_dict, ap_eff, allowed_c7=allowed_c7)
    if trivial is not None:
        return {"kind": "TRIVIAL", "reason": trivial}

    act_t_idx = [i for i, v in enumerate(cf) if v <= 1]
    act_t = TRIPLES[act_t_idx]
    act_cap = np.array([2 - cf[i] for i in act_t_idx], dtype=np.float64)
    rem_w = sorted(by_w.keys())

    inc_blocks = []
    w_counts = []
    ubs_list = []
    for w in rem_w:
        ms_arr = np.array(by_w[w], dtype=np.int32)
        inc_blocks.append(((act_t[:, None] & ms_arr[None, :]) == act_t[:, None]).astype(np.float64))
        w_counts.append(len(by_w[w]))
        ub = 1.0 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2.0
        ubs_list.extend([ub] * len(by_w[w]))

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
    rp0 = linprog(np.zeros(n_var, dtype=np.float64), A_ub=A_ub_x, b_ub=act_cap,
                  A_eq=sp.csc_matrix(A_eq_x), b_eq=b_eq, bounds=bds0, method="highs")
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

    for scale in (1000, 10000, 100000, 1000000, 10000000, 10**9, 10**12):
        y_ub_sparse = []
        for k_idx, val in enumerate(y_ub_f):
            iv = int(round(scale * float(val)))
            if iv > 0:
                y_ub_sparse.append([int(act_t_idx[k_idx]), iv])
        y_eq_dict = {str(rem_w[i]): int(round(scale * float(y_eq_f[i]))) for i in range(len(rem_w))}
        cert = {"kind": "FARKAS", "y_ub": y_ub_sparse, "y_eq": y_eq_dict}
        try:
            verify_farkas_exact(fixed_cols, rem_dict, ap_eff, cert, allowed_c7=allowed_c7)
            return cert
        except RuntimeError:
            continue
    return None


def _worker_farkas(args):
    fixed_cols, rem_dict, ap_eff, allowed_c7 = args
    return extract_farkas_cert(fixed_cols, rem_dict, ap_eff, allowed_c7=allowed_c7)


def batch_extract_farkas(jobs):
    if len(jobs) <= 1 or WORKERS <= 1:
        return [_worker_farkas(j) for j in jobs]
    with _MPPool(WORKERS) as pool:
        return pool.map(_worker_farkas, jobs)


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


def build_p2_orb3_cert():
    t0 = time.time()
    pstr = "8:3,7:10,6:5,5:2"
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols3 = cols_from_3col(orbs3[3])
    fixed4 = cols3 + [3277]

    rem_m1 = {7: 9, 6: 5, 5: 2}
    rem_m2 = {7: 8, 6: 5, 5: 2}
    rem_m3 = {7: 7, 6: 5, 5: 2}
    rem_m4 = {7: 6, 6: 5, 5: 2}
    rem_done = {6: 5, 5: 2}

    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES_L]
    bt3 = [TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    c7_3 = [
        m for m in ALL_MASKS_L[7]
        if all((m & c).bit_count() in AP_TIGHT["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
    bt4 = [TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [
        m for m in c7_3
        if (m & 3277).bit_count() in AP_TIGHT["7_7"]
        and not any((m & t) == t for t in bt4)
    ]
    orbs5 = {}
    for m in cand5:
        orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
    s5 = {int(ms[0]): [int(x) for x in ms] for _, ms in sorted(orbs5.items())}
    cur_p5 = sorted(m for ms in s5.values() for m in ms)

    w1_6col_kills = {}
    for rep5 in [4887, 12375, 12629, 12630, 13070, 13077]:
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES_L]
        bt5 = [TRIPLES_L[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [
            m for m in cur_p5
            if (m & rep5).bit_count() in AP_TIGHT["7_7"]
            and not any((m & t) == t for t in bt5)
        ]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        items6 = sorted(orbs6.items())
        certs6 = batch_extract_farkas([(fixed5 + [int(ms6[0])], rem_m3, AP_TIGHT, cur_p5) for _, ms6 in items6])
        sub6_kills = {}
        surv_m3 = []
        for (_, ms6), c6 in zip(items6, certs6):
            r6 = int(ms6[0])
            if c6 is not None:
                sub6_kills[str(r6)] = {"orb_size": len(ms6), "cert": c6}
            else:
                surv_m3.extend(int(x) for x in ms6)
        surv_m3.sort()
        if len(surv_m3) < rem_m2[7]:
            fc = {"kind": "TRIVIAL", "reason": "POOL_LT_W7"}
        else:
            fc = extract_farkas_cert(fixed5, rem_m2, AP_TIGHT, allowed_c7=surv_m3)
            if fc is None:
                raise RuntimeError(f"Wave 1 failed to kill rep5={rep5}")
        w1_6col_kills[str(rep5)] = {
            "orb_size": len(s5[rep5]),
            "sub6_kills": sub6_kills,
            "surv_m3_count": len(surv_m3),
            "final_cert": fc,
        }

    for r_str in w1_6col_kills:
        del s5[int(r_str)]
    cur_p5 = sorted(m for ms in s5.values() for m in ms)

    w2_iter7_kills = {}
    for rep5 in [4879, 13063]:
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES_L]
        bt5 = [TRIPLES_L[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [
            m for m in cur_p5
            if (m & rep5).bit_count() in AP_TIGHT["7_7"]
            and not any((m & t) == t for t in bt5)
        ]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        items6 = sorted(orbs6.items())
        certs6 = batch_extract_farkas([(fixed5 + [int(ms6[0])], rem_m3, AP_TIGHT, cur_p5) for _, ms6 in items6])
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
            p_orbs = {}
            for m in pool:
                p_orbs.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
            p_items = sorted(p_orbs.items())
            p_certs = batch_extract_farkas([(fixed5 + [int(ms_p[0])], rem_m3, AP_TIGHT, pool) for _, ms_p in p_items])
            r_kills = {}
            nxt = []
            for (_, ms_p), cm in zip(p_items, p_certs):
                rp = int(ms_p[0])
                if cm is not None:
                    r_kills[str(rp)] = {"orb_size": len(ms_p), "cert": cm}
                else:
                    nxt.extend(int(x) for x in ms_p)
            nxt.sort()
            iter_rounds.append({"iter": it, "pool_in": len(pool), "pool_out": len(nxt), "orb_kills": r_kills})
            if len(nxt) < rem_m2[7]:
                fc_final = {"kind": "TRIVIAL", "reason": "POOL_LT_W7"}
                break
            fc2 = extract_farkas_cert(fixed5, rem_m2, AP_TIGHT, allowed_c7=nxt)
            if fc2 is not None:
                fc_final = fc2
                break
            pool = nxt
        if fc_final is None:
            raise RuntimeError(f"Wave 2 failed to kill rep5={rep5}")
        w2_iter7_kills[str(rep5)] = {
            "orb_size": len(s5[rep5]),
            "sub6_kills": sub6_kills,
            "iter_rounds": iter_rounds,
            "final_cert": fc_final,
        }
        del s5[rep5]
        cur_p5 = sorted(m for ms in s5.values() for m in ms)

    w3_pair_clq_kills = {}
    for rep5 in [1367, 4439]:
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES_L]
        bt5 = [TRIPLES_L[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [
            m for m in cur_p5
            if (m & rep5).bit_count() in AP_TIGHT["7_7"]
            and not any((m & t) == t for t in bt5)
        ]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        items6 = sorted(orbs6.items())
        certs6 = batch_extract_farkas([(fixed5 + [int(ms6[0])], rem_m3, AP_TIGHT, cur_p5) for _, ms6 in items6])
        sub6_kills = {}
        surv6 = []
        for (_, ms6), c6 in zip(items6, certs6):
            r6 = int(ms6[0])
            if c6 is not None:
                sub6_kills[str(r6)] = {"orb_size": len(ms6), "cert": c6}
            else:
                surv6.extend(int(x) for x in ms6)
        surv6.sort()

        p_orbs = {}
        for m in surv6:
            p_orbs.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        p_items = sorted(p_orbs.items())
        p_certs = batch_extract_farkas([(fixed5 + [int(ms_p[0])], rem_m3, AP_TIGHT, surv6) for _, ms_p in p_items])
        iter0_kills = {}
        pool = []
        for (_, ms_p), cm in zip(p_items, p_certs):
            rp = int(ms_p[0])
            if cm is not None:
                iter0_kills[str(rp)] = {"orb_size": len(ms_p), "cert": cm}
            else:
                pool.extend(int(x) for x in ms_p)
        pool.sort()

        pairs = []
        for i in range(len(pool)):
            m1 = pool[i]
            for j in range(i + 1, len(pool)):
                m2 = pool[j]
                if (m1 & m2).bit_count() not in AP_TIGHT["7_7"]:
                    continue
                inter = m1 & m2
                if any((inter & TRIPLES_L[ti]) == TRIPLES_L[ti] for ti in range(len(TRIPLES_L)) if cf5[ti] >= 1):
                    continue
                pairs.append((m1, m2))
        pair_orbs = {}
        for m1, m2 in pairs:
            pair_orbs.setdefault(canon7_pair(fixed5, m1, m2), []).append((m1, m2))
        po_items = sorted(pair_orbs.items())
        po_certs = batch_extract_farkas([(fixed5 + list(pl[0]), rem_m4, AP_TIGHT, pool) for _, pl in po_items])
        pair_orb_kills = {}
        surv_pairs = []
        for (_, pl), cp in zip(po_items, po_certs):
            p_rep = pl[0]
            if cp is not None:
                pair_orb_kills[f"{p_rep[0]}_{p_rep[1]}"] = {
                    "pair": [int(p_rep[0]), int(p_rep[1])],
                    "orb_size": len(pl),
                    "cert": cp,
                }
            else:
                surv_pairs.extend(pl)

        adj = {m: set() for m in pool}
        for m1, m2 in surv_pairs:
            adj[m1].add(m2)
            adj[m2].add(m1)
        active = set(pool)
        while True:
            drop = {m for m in active if len(adj[m] & active) < 7}
            if not drop:
                break
            active -= drop
        verts = sorted(active)
        clqs8 = []

        def bt(cur, cands):
            if len(cur) == 8:
                clqs8.append(tuple(cur))
                return
            need = 8 - len(cur)
            for idx_c, m in enumerate(cands):
                if len(cands) - idx_c < need:
                    break
                ok = True
                for a, b in itertools.combinations(cur, 2):
                    if (a & b & m).bit_count() >= 3:
                        ok = False
                        break
                if not ok:
                    continue
                nxt = [x for x in cands[idx_c + 1:] if x in adj[m]]
                if len(nxt) >= need - 1:
                    bt(cur + [m], nxt)

        bt([], verts)
        clq_certs = batch_extract_farkas([(fixed5 + list(clq), rem_done, AP_TIGHT, []) for clq in clqs8])
        clq_kills = []
        for clq, cc in zip(clqs8, clq_certs):
            if cc is None:
                raise RuntimeError(f"Surviving 8-clique on rep5={rep5}: {clq}")
            clq_kills.append({"clique": [int(x) for x in clq], "cert": cc})

        w3_pair_clq_kills[str(rep5)] = {
            "orb_size": len(s5[rep5]),
            "sub6_kills": sub6_kills,
            "surv6_count": len(surv6),
            "iter0_orb_kills": iter0_kills,
            "pool_count": len(pool),
            "total_compat_pairs": len(pairs),
            "pair_orb_kills": pair_orb_kills,
            "surv_pair_count": len(surv_pairs),
            "seven_core_count": len(verts),
            "clq8_kills": clq_kills,
        }
        del s5[rep5]
        cur_p5 = sorted(m for ms in s5.values() for m in ms)

    core3 = sorted(m for r, ms in s5.items() if r not in T5461_SET for m in ms)
    if core3 != [3889, 12529, 13069]:
        raise RuntimeError(f"Expected core3=[3889, 12529, 13069], got {core3}")

    clqs3 = enum_t5461_clqs_orb3(fixed4, AP_TIGHT)
    t5461_branches = []
    for k in (6, 7, 8):
        rk = dict(rem_m1)
        rk[7] -= k
        need_c = rk[7]
        for b_idx, K in enumerate(clqs3[k]):
            c_dir = extract_farkas_cert(fixed4 + K, rk, AP_TIGHT, allowed_c7=core3)
            if c_dir is not None:
                t5461_branches.append({
                    "k_t5461": k,
                    "branch_idx": b_idx,
                    "K_t5461": [int(x) for x in K],
                    "mode": "direct_mbf",
                    "cert": c_dir,
                })
            else:
                sub_kills = []
                for comb in itertools.combinations(core3, need_c):
                    c_sub = extract_farkas_cert(fixed4 + K + list(comb), rem_done, AP_TIGHT, allowed_c7=[])
                    if c_sub is None:
                        raise RuntimeError(f"T5461 k={k} b={b_idx} comb={comb} NOT killed!")
                    sub_kills.append({"core_subset": [int(x) for x in comb], "cert": c_sub})
                t5461_branches.append({
                    "k_t5461": k,
                    "branch_idx": b_idx,
                    "K_t5461": [int(x) for x in K],
                    "mode": "core3_subset_mbf",
                    "sub_kills": sub_kills,
                })

    return {
        "profile": pstr,
        "orb3_idx": 3,
        "cols3": cols3,
        "fixed_4th_col": 3277,
        "wave1_6col_kills": w1_6col_kills,
        "wave2_iter7_kills": w2_iter7_kills,
        "wave3_pair_clq_kills": w3_pair_clq_kills,
        "core_non5461_masks": core3,
        "lrat_barriers_used": [
            "orb3_typeA_pigeonhole_max4",
            "fano_orb3_3277_tight77_t5461_kmax8_pure_rup_lrat",
        ],
        "t5461_branches": t5461_branches,
    }


def main():
    t0 = time.time()
    out_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "zar14x20_w134_n8eq3_p2_orb3_certs_20261215.json.xz",
    )
    p2_orb3 = build_p2_orb3_cert()
    bundle = {
        "schema_version": "zar14x20_w134_n8eq3_p2_orb3_exact_farkas_v1",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "author": "Alp Albayrak (ORCID 0009-0008-9737-4477)",
        "package_code": "FLEX-202612120344-AAB9A6",
        "task_id": "ZAR14X20-N8EQ3-CEPHESI-01",
        "upstream_final4_bundle": "zarankiewicz/zar14x20_w134_n8eq3_final4_certs_20261212.json.xz",
        "upstream_final4_sha256": "6ed3feca0e391dc069ac15e2b441196e5d733b758585c58f50c288aa0196c220",
        "upstream_p1p2_bundle": "zarankiewicz/zar14x20_w134_n8eq3_p1p2_certs_20261214.json.xz",
        "upstream_p1p2_sha256": "ff1b4f8d50ae8fe2b56c3885addf68c71c0b7c5f51a34ecdaa31d82ae2ab76ff",
        "ap_tight": AP_TIGHT,
        "closure": p2_orb3,
        "summary": {
            "profile_fully_closed_this_wave": "8:3,7:10,6:5,5:2",
            "orbit_closed_this_wave": ["8:3,7:10,6:5,5:2", 3],
            "chain_b_closed_before": 1820,
            "chain_b_closed_after": 1821,
            "unified_closed_before": 1835,
            "unified_closed_after": 1836,
            "total_kst_profiles": 1857,
            "open_n8eq3_profiles_before": 3,
            "open_n8eq3_profiles_after": 2,
            "open_n8eq3_orbits_before": 10,
            "open_n8eq3_orbits_after": 9,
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
