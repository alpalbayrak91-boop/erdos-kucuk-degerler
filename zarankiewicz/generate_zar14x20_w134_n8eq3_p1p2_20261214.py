#!/usr/bin/env python3
"""Generate exact-integer Farkas certificate bundle closing:
  1. P1 = 8:3,7:11,6:3,5:3 completely (both ORB3[16] and ORB3[3])
  2. P2 = 8:3,7:10,6:5,5:2 on ORB3[16]

Builds on the Pure-RUP LRAT barriers already verified in
zar14x20_w134_n8eq3_final4_certs_20261212.json.xz:
  - fano_orb16_tight77_t5461_kmax8_pure_rup_lrat
  - fano_orb16_core32_p2_max4_pure_rup_lrat
  - fano_orb3_3277_tight77_t5461_kmax8_pure_rup_lrat
  - orb3_typeA_pigeonhole_max4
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

PROFILES_SPEC = {
    "8:3,7:11,6:3,5:3": {8: 3, 7: 11, 6: 3, 5: 3},
    "8:3,7:10,6:5,5:2": {8: 3, 7: 10, 6: 5, 5: 2},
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


def canon4_w8887(cols):
    sigs = [sum(((cols[j] >> r) & 1) << (3 - j) for j in range(4)) for r in range(R_ROWS)]
    best = None
    for perm in itertools.permutations(range(3)):
        cnt = [0] * 16
        for s in sigs:
            b0 = (s >> (3 - perm[0])) & 1
            b1 = (s >> (3 - perm[1])) & 1
            b2 = (s >> (3 - perm[2])) & 1
            b3 = s & 1
            cnt[(b0 << 3) | (b1 << 2) | (b2 << 1) | b3] += 1
        t = tuple(cnt)
        if best is None or t > best:
            best = t
    return best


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
    rp0 = linprog(np.zeros(n_var, dtype=np.float64), A_ub=A_ub_x, b_ub=act_cap, A_eq=sp.csc_matrix(A_eq_x), b_eq=b_eq, bounds=bds0, method="highs")
    if rp0.status != 2:
        return None

    c_obj = np.zeros(n_var + 1, dtype=np.float64)
    c_obj[-1] = 1.0
    A_ub = sp.hstack([A_ub_x, sp.csc_matrix(-np.ones((n_ub, 1), dtype=np.float64))], format="csc")
    A_eq = sp.hstack([sp.csc_matrix(A_eq_x), sp.csc_matrix((len(rem_w), 1), dtype=np.float64)], format="csc")
    bds = bds0 + [(0.0, None)]

    res = linprog(c_obj, A_ub=A_ub, b_ub=act_cap, A_eq=A_eq, b_eq=b_eq, bounds=bds, method="highs")
    if res.status != 0:
        raise RuntimeError(f"Phase-I LP unexpected status {res.status}: {res.message}")
    if res.fun <= 1e-9:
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


def apply_perm(mask, pi):
    out = 0
    for r in range(R_ROWS):
        if (mask >> r) & 1:
            out |= 1 << pi[r]
    return out


def enum_t5461_clqs(fixed_cols, ap_eff, mode):
    cf0 = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES_L]
    t1 = [TRIPLES_L[i] for i, v in enumerate(cf0) if v == 1]
    t2 = [TRIPLES_L[i] for i, v in enumerate(cf0) if v >= 2]
    valid_t = [
        m for m in T5461_L
        if all((m & c).bit_count() in ap_eff["7_7" if c.bit_count() == 7 else "7_8"] for c in fixed_cols)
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
                    mp = tuple(sorted(sum((((v >> p) & 1) << perm[p]) for p in range(7)) for v in sh))
                    if best is None or mp < best:
                        best = mp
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
    return orbs, pauts


def get_orb16_k_stabilizer(cols16, pauts16, K):
    def to_v7(m):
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
            ok = True
            for v in vs:
                mv = sum(((((v ^ fl) >> p) & 1) << perm[p]) for p in range(7))
                if mv not in vset:
                    ok = False
                    break
            if ok:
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


def build_orb16_cert(pstr, pc, cols16, pauts16, clqs16):
    t0 = time.time()
    rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
    rem_m1 = dict(rem_base); rem_m1[7] -= 1
    rem_m2 = dict(rem_m1); rem_m2[7] -= 1

    cf3 = [sum(1 for c in cols16 if (c & t) == t) for t in TRIPLES_L]
    bt3 = [TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    c7_0 = [
        m for m in ALL_MASKS_L[7]
        if all((m & c).bit_count() in AP_TIGHT["7_8"] for c in cols16)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4 = {}
    for m in c7_0:
        orbs4.setdefault(canon4_w8887(cols16 + [m]), []).append(m)

    items4 = sorted(orbs4.items())
    certs4 = batch_extract_farkas([(cols16 + [int(ms[0])], rem_m1, AP_TIGHT, c7_0) for _, ms in items4])
    w0_killed = {}
    surv4 = {}
    for (_, ms), cert in zip(items4, certs4):
        rep = int(ms[0])
        if cert is not None:
            w0_killed[str(rep)] = {"orb_size": len(ms), "cert": cert}
        else:
            surv4[rep] = [int(x) for x in ms]
    print(f"  [{pstr} ORB3[16]] Wave0 killed {len(w0_killed)}, surv4={len(surv4)} ({time.time()-t0:.2f}s)", flush=True)

    sieve_waves = []
    for w_idx in range(1, 5):
        cur_pool = sorted(m for ms in surv4.values() for m in ms)
        wave_kills = {}
        for rep4 in sorted(surv4.keys()):
            if rep4 in T5461_SET or rep4 in (4303, 12367, 1807, 3847):
                continue
            fixed4 = cols16 + [rep4]
            cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
            bt4 = [TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
            cand5 = [
                m for m in cur_pool
                if (m & rep4).bit_count() in AP_TIGHT["7_7"]
                and not any((m & t) == t for t in bt4)
            ]
            orbs5 = {}
            for m in cand5:
                orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
            items5 = sorted(orbs5.items())
            certs5 = batch_extract_farkas([(fixed4 + [int(ms5[0])], rem_m2, AP_TIGHT, cur_pool) for _, ms5 in items5])
            k5_certs = {}
            surv5 = []
            for (_, ms5), c5 in zip(items5, certs5):
                r5 = int(ms5[0])
                if c5 is not None:
                    k5_certs[str(r5)] = {"orb_size": len(ms5), "cert": c5}
                else:
                    surv5.extend(int(x) for x in ms5)
            surv5.sort()
            if len(surv5) < rem_m1[7]:
                wave_kills[str(rep4)] = {
                    "orb_size": len(surv4[rep4]),
                    "sub_kills": k5_certs,
                    "surv5_count": len(surv5),
                    "final_cert": {"kind": "TRIVIAL", "reason": "POOL_LT_W7"},
                }
            else:
                fc = extract_farkas_cert(fixed4, rem_m1, AP_TIGHT, allowed_c7=surv5)
                if fc is not None:
                    wave_kills[str(rep4)] = {
                        "orb_size": len(surv4[rep4]),
                        "sub_kills": k5_certs,
                        "surv5_count": len(surv5),
                        "final_cert": fc,
                    }
        if not wave_kills:
            break
        for r_str in wave_kills:
            del surv4[int(r_str)]
        sieve_waves.append({"wave": w_idx, "killed": wave_kills})
        print(f"  [{pstr} ORB3[16]] 5-col Wave{w_idx}: killed {len(wave_kills)}, left={len(surv4)} ({time.time()-t0:.2f}s)", flush=True)

    core_non5461 = sorted(m for r, ms in surv4.items() if r not in T5461_SET for m in ms)
    if len(core_non5461) != 32:
        raise RuntimeError(f"Expected core32_p2 (32 masks), got {len(core_non5461)}")

    need_c7 = pc[7]
    k_min = need_c7 - 4
    t5461_branches = []
    for k in range(k_min, 9):
        rk = dict(rem_base); rk[7] -= k
        need_core = rk[7]
        for b_idx, K in enumerate(clqs16[k]):
            fixed_k = cols16 + K
            cf_k = [sum(1 for col in fixed_k if (col & t) == t) for t in TRIPLES_L]
            bt_k = [TRIPLES_L[i] for i, v in enumerate(cf_k) if v >= 2]
            compat = [
                m for m in core_non5461
                if all((m & col).bit_count() in AP_TIGHT["7_7"] for col in K)
                and not any((m & t) == t for t in bt_k)
            ]
            stab = get_orb16_k_stabilizer(cols16, pauts16, K)
            pairs = []
            for i in range(len(compat)):
                m1 = compat[i]
                for j in range(i + 1, len(compat)):
                    m2 = compat[j]
                    if (m1 & m2).bit_count() not in AP_TIGHT["7_7"]:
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
            rk_m2 = dict(rk); rk_m2[7] -= 2
            p_items = sorted(pair_orbs.items())
            p_certs = batch_extract_farkas([(fixed_k + list(p_rep), rk_m2, AP_TIGHT, compat) for p_rep, _ in p_items])
            pair_kills = {}
            surv_pairs = []
            for (p_rep, p_members), cert_p in zip(p_items, p_certs):
                if cert_p is not None:
                    pair_kills[f"{p_rep[0]}_{p_rep[1]}"] = {
                        "pair": list(p_rep),
                        "orb_size": len(p_members),
                        "cert": cert_p,
                    }
                else:
                    surv_pairs.extend(p_members)
            clq_kills = []
            if surv_pairs:
                adj_c = {m: set() for m in compat}
                for m1, m2 in surv_pairs:
                    adj_c[m1].add(m2); adj_c[m2].add(m1)
                found_clqs = []

                def bt_clq(cur, cands):
                    if len(cur) == need_core:
                        found_clqs.append(tuple(cur)); return
                    need_more = need_core - len(cur)
                    for idx_c, m in enumerate(cands):
                        if len(cands) - idx_c < need_more:
                            break
                        nxt_c = [x for x in cands[idx_c + 1:] if x in adj_c[m]]
                        if len(nxt_c) >= need_more - 1:
                            bt_clq(cur + [m], nxt_c)

                bt_clq([], sorted(adj_c.keys()))
                rk_done = dict(rk); rk_done[7] = 0
                for clq in found_clqs:
                    c_clq = extract_farkas_cert(fixed_k + list(clq), rk_done, AP_TIGHT, allowed_c7=[])
                    if c_clq is None:
                        raise RuntimeError(f"SURVIVING {need_core}-CLIQUE on {pstr} k={k} b={b_idx}: {clq}")
                    clq_kills.append({"clique": list(clq), "cert": c_clq})
            t5461_branches.append({
                "k_t5461": k,
                "branch_idx": b_idx,
                "K_t5461": K,
                "compat_count": len(compat),
                "total_pairs": len(pairs),
                "pair_orb_kills": pair_kills,
                "surv_pair_count": len(surv_pairs),
                "clq_kills": clq_kills,
            })

    return {
        "profile": pstr,
        "orb3_idx": 16,
        "cols3": cols16,
        "wave0_4col_kills": w0_killed,
        "sieve_5col_waves": sieve_waves,
        "core_non5461_masks": core_non5461,
        "lrat_barriers_used": [
            "fano_orb16_tight77_t5461_kmax8_pure_rup_lrat",
            "fano_orb16_core32_p2_max4_pure_rup_lrat",
        ],
        "t5461_branches": t5461_branches,
    }


def build_p1_orb3_cert(pstr, pc, cols3, clqs3):
    t0 = time.time()
    rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
    rem_m1 = dict(rem_base); rem_m1[7] -= 1
    rem_m2 = dict(rem_m1); rem_m2[7] -= 1
    rem_m3 = dict(rem_m2); rem_m3[7] -= 1

    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES_L]
    bt3 = [TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    c7_3 = [
        m for m in ALL_MASKS_L[7]
        if all((m & c).bit_count() in AP_TIGHT["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    fixed4 = cols3 + [3277]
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

    w0_killed = {}
    s5 = {}
    for _, ms in sorted(orbs5.items()):
        rep = int(ms[0])
        c5 = extract_farkas_cert(fixed4 + [rep], rem_m2, AP_TIGHT, allowed_c7=c7_3)
        if c5 is not None:
            w0_killed[str(rep)] = {"orb_size": len(ms), "cert": c5}
        else:
            s5[rep] = [int(x) for x in ms]

    cur_p5 = sorted(m for ms in s5.values() for m in ms)
    w1_6col_kills = {}
    w2_iter7_kills = {}
    non_t5 = [r for r in sorted(s5.keys()) if r not in T5461_SET and r != 13069]
    for rep5 in non_t5:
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
            w1_6col_kills[str(rep5)] = {
                "orb_size": len(s5[rep5]),
                "sub6_kills": sub6_kills,
                "surv_m3_count": len(surv_m3),
                "final_cert": {"kind": "TRIVIAL", "reason": "POOL_LT_W7"},
            }
            continue
        fc = extract_farkas_cert(fixed5, rem_m2, AP_TIGHT, allowed_c7=surv_m3)
        if fc is not None:
            w1_6col_kills[str(rep5)] = {
                "orb_size": len(s5[rep5]),
                "sub6_kills": sub6_kills,
                "surv_m3_count": len(surv_m3),
                "final_cert": fc,
            }
            continue

        pool = list(surv_m3)
        iter_rounds = []
        killed = False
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
                w2_iter7_kills[str(rep5)] = {
                    "orb_size": len(s5[rep5]),
                    "sub6_kills": sub6_kills,
                    "iter_rounds": iter_rounds,
                    "final_cert": {"kind": "TRIVIAL", "reason": "POOL_LT_W7"},
                }
                killed = True
                break
            fc2 = extract_farkas_cert(fixed5, rem_m2, AP_TIGHT, allowed_c7=nxt)
            if fc2 is not None:
                w2_iter7_kills[str(rep5)] = {
                    "orb_size": len(s5[rep5]),
                    "sub6_kills": sub6_kills,
                    "iter_rounds": iter_rounds,
                    "final_cert": fc2,
                }
                killed = True
                break
            if len(nxt) == len(pool):
                break
            pool = nxt
        if not killed:
            raise RuntimeError(f"Unexpected survival of rep5={rep5} on P1 ORB3[3]")

    for r_str in list(w1_6col_kills.keys()) + list(w2_iter7_kills.keys()):
        del s5[int(r_str)]

    core3 = sorted(m for r, ms in s5.items() if r not in T5461_SET for m in ms)
    if len(core3) != 3:
        raise RuntimeError(f"Expected core3 (3 masks), got {len(core3)}")

    t5461_branches = []
    for k in (7, 8):
        rk = dict(rem_m1); rk[7] -= k
        for b_idx, K in enumerate(clqs3[k]):
            cert_k = extract_farkas_cert(fixed4 + K, rk, AP_TIGHT, allowed_c7=core3)
            if cert_k is None:
                raise RuntimeError(f"P1 ORB3[3] k={k} b={b_idx} NOT killed by direct MBF!")
            t5461_branches.append({
                "k_t5461": k,
                "branch_idx": b_idx,
                "K_t5461": K,
                "cert": cert_k,
            })

    return {
        "profile": pstr,
        "orb3_idx": 3,
        "cols3": cols3,
        "fixed_4th_col": 3277,
        "wave0_5col_kills": w0_killed,
        "wave1_6col_kills": w1_6col_kills,
        "wave2_iter7_kills": w2_iter7_kills,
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
        "zar14x20_w134_n8eq3_p1p2_certs_20261214.json.xz",
    )
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols16 = cols_from_3col(orbs3[16])
    cols3 = cols_from_3col(orbs3[3])

    clqs16, pauts16 = enum_t5461_clqs(cols16, AP_TIGHT, "orb16")
    clqs3, _ = enum_t5461_clqs(cols3 + [3277], AP_TIGHT, "orb3")

    p1_orb16 = build_orb16_cert("8:3,7:11,6:3,5:3", PROFILES_SPEC["8:3,7:11,6:3,5:3"], cols16, pauts16, clqs16)
    p1_orb3 = build_p1_orb3_cert("8:3,7:11,6:3,5:3", PROFILES_SPEC["8:3,7:11,6:3,5:3"], cols3, clqs3)
    p2_orb16 = build_orb16_cert("8:3,7:10,6:5,5:2", PROFILES_SPEC["8:3,7:10,6:5,5:2"], cols16, pauts16, clqs16)

    bundle = {
        "schema_version": "zar14x20_w134_n8eq3_p1p2_exact_farkas_v1",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "author": "Alp Albayrak (ORCID 0009-0008-9737-4477)",
        "upstream_bundle": "zar14x20_w134_n8eq3_final4_certs_20261212.json.xz",
        "upstream_bundle_sha256": "6ed3feca0e391dc069ac15e2b441196e5d733b758585c58f50c288aa0196c220",
        "ap_tight": AP_TIGHT,
        "closures": {
            "P1_ORB16": p1_orb16,
            "P1_ORB3": p1_orb3,
            "P2_ORB16": p2_orb16,
        },
        "summary": {
            "profiles_fully_closed_this_wave": ["8:3,7:11,6:3,5:3"],
            "orbits_closed_this_wave": [
                ["8:3,7:11,6:3,5:3", 16],
                ["8:3,7:11,6:3,5:3", 3],
                ["8:3,7:10,6:5,5:2", 16],
            ],
            "total_profiles_before": 1819,
            "total_profiles_after": 1820,
            "total_kst_profiles": 1857,
            "open_n8eq3_profiles_before": 4,
            "open_n8eq3_profiles_after": 3,
            "open_n8eq3_orbits_before": 13,
            "open_n8eq3_orbits_after": 10,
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
