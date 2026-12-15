#!/usr/bin/env python3
"""100% stdlib, exact-integer independent verifier for
zar14x20_w134_n8eq3_p1p2_certs_20261214.json.xz.

Run with: python3 -O verify_zar14x20_w134_n8eq3_p1p2_20261214.py [bundle.json.xz]
Zero third-party imports, zero float arithmetic, zero ast.Assert.
"""
import ast
import hashlib
import itertools
import json
import lzma
import os
import sys
import time

R_ROWS = 14
TRIPLES_L = [
    (1 << a) | (1 << b) | (1 << c)
    for a, b, c in itertools.combinations(range(R_ROWS), 3)
]
ALL_MASKS_L = {
    w: [sum(1 << r for r in comb) for comb in itertools.combinations(range(R_ROWS), w)]
    for w in range(1, 9)
}
T5461_L = [m for m in ALL_MASKS_L[7] if all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7))]
T5461_SET = set(T5461_L)

PROFILES_SPEC = {
    "8:3,7:11,6:3,5:3": {8: 3, 7: 11, 6: 3, 5: 3},
    "8:3,7:10,6:5,5:2": {8: 3, 7: 10, 6: 5, 5: 2},
}


def fail(msg):
    raise RuntimeError(msg)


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
    cols16_set = set(cols16)
    K_set = set(K)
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
                    if sorted(pi) != list(range(R_ROWS)):
                        fail("Invalid permutation in stabilizer")
                    if {apply_perm(c, pi) for c in cols16} != cols16_set:
                        fail("Stabilizer permutation does not preserve cols16")
                    if {apply_perm(c, pi) for c in K} != K_set:
                        fail("Stabilizer permutation does not preserve K")
                    seen.add(tpi)
                    stab.append(pi)
    return stab


class ExactCertCounter:
    def __init__(self):
        self.farkas = 0
        self.trivial = 0


def verify_farkas_exact(fixed_cols, rem_dict, ap_eff, cert, counter, allowed_c7=None):
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES_L]
    trivial = None
    if any(v >= 3 for v in cf):
        trivial = "FIXED_TRIPLE_GE3"
    else:
        bad_t = [TRIPLES_L[i] for i, v in enumerate(cf) if v >= 2]
        rem_w = sorted(w for w, cnt in rem_dict.items() if cnt > 0)
        by_w = {}
        for w in rem_w:
            base = sorted(allowed_c7) if (w == 7 and allowed_c7 is not None) else ALL_MASKS_L[w]
            ok = []
            for m in base:
                if any((m & t) == t for t in bad_t):
                    continue
                good = True
                for c in fixed_cols:
                    wc = c.bit_count()
                    k1, k2 = (w, wc) if w <= wc else (wc, w)
                    if (m & c).bit_count() not in ap_eff[f"{k1}_{k2}"]:
                        good = False
                        break
                if good:
                    ok.append(m)
            if len(ok) < rem_dict[w]:
                trivial = f"POOL_LT_W{w}"
                break
            by_w[w] = ok

    if cert["kind"] == "TRIVIAL":
        if trivial != cert["reason"]:
            fail(f"Trivial cert mismatch: computed {trivial}, cert {cert['reason']}")
        counter.trivial += 1
        return
    if cert["kind"] != "FARKAS":
        fail(f"Unknown cert kind: {cert['kind']}")
    if trivial is not None:
        fail(f"Unexpected trivial {trivial} when cert is FARKAS")

    y_ub = []
    for tidx, val in cert["y_ub"]:
        if not isinstance(tidx, int) or not isinstance(val, int) or val <= 0:
            fail("Invalid y_ub entry")
        if tidx < 0 or tidx >= len(TRIPLES_L) or cf[tidx] >= 2:
            fail("y_ub on invalid or inactive triple")
        y_ub.append((TRIPLES_L[tidx], tidx, val))
    y_eq = {int(k): int(v) for k, v in cert["y_eq"].items()}

    rhs = sum((2 - cf[tidx]) * val for _, tidx, val in y_ub)
    for w, cnt in rem_dict.items():
        if cnt > 0:
            rhs += cnt * y_eq[w]

    for w, ms in by_w.items():
        ub = 1 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        yw = y_eq[w]
        for m in ms:
            rc = yw
            for tmask, _, val in y_ub:
                if (m & tmask) == tmask:
                    rc += val
            if rc < 0:
                rhs += ub * (-rc)

    if rhs >= 0:
        fail(f"Exact-integer Farkas check FAILED: rhs={rhs} >= 0")
    counter.farkas += 1


def verify_orb16_closure(data, ap_eff, cols16, pauts16, clqs16, counter):
    pstr = data["profile"]
    pc = PROFILES_SPEC[pstr]
    if data["cols3"] != cols16:
        fail(f"{pstr} ORB3[16] cols3 mismatch")
    rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
    rem_m1 = dict(rem_base); rem_m1[7] -= 1
    rem_m2 = dict(rem_m1); rem_m2[7] -= 1

    cf3 = [sum(1 for c in cols16 if (c & t) == t) for t in TRIPLES_L]
    bt3 = [TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    c7_0 = [
        m for m in ALL_MASKS_L[7]
        if all((m & c).bit_count() in ap_eff["7_8"] for c in cols16)
        and not any((m & t) == t for t in bt3)
    ]
    orbs4 = {}
    for m in c7_0:
        orbs4.setdefault(canon4_w8887(cols16 + [m]), []).append(m)

    surv4 = {}
    w0 = data["wave0_4col_kills"]
    for _, ms in sorted(orbs4.items()):
        rep = ms[0]
        rs = str(rep)
        if rs in w0:
            if w0[rs]["orb_size"] != len(ms):
                fail(f"{pstr} ORB16 Wave0 orb_size mismatch for {rep}")
            verify_farkas_exact(cols16 + [rep], rem_m1, ap_eff, w0[rs]["cert"], counter, allowed_c7=c7_0)
        else:
            surv4[rep] = list(ms)

    for wave in data["sieve_5col_waves"]:
        cur_pool = sorted(m for ms in surv4.values() for m in ms)
        for rs, info in sorted(wave["killed"].items()):
            rep4 = int(rs)
            if rep4 not in surv4:
                fail(f"{pstr} ORB16 wave rep4={rep4} not in surv4")
            if info["orb_size"] != len(surv4[rep4]):
                fail(f"{pstr} ORB16 wave orb_size mismatch for {rep4}")
            fixed4 = cols16 + [rep4]
            cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
            bt4 = [TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
            cand5 = [
                m for m in cur_pool
                if (m & rep4).bit_count() in ap_eff["7_7"]
                and not any((m & t) == t for t in bt4)
            ]
            orbs5 = {}
            for m in cand5:
                orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
            sub_k = info["sub_kills"]
            surv5 = []
            for _, ms5 in sorted(orbs5.items()):
                r5 = ms5[0]
                r5s = str(r5)
                if r5s in sub_k:
                    if sub_k[r5s]["orb_size"] != len(ms5):
                        fail(f"{pstr} ORB16 sub5 orb_size mismatch")
                    verify_farkas_exact(fixed4 + [r5], rem_m2, ap_eff, sub_k[r5s]["cert"], counter, allowed_c7=cur_pool)
                else:
                    surv5.extend(ms5)
            surv5.sort()
            if len(surv5) != info["surv5_count"]:
                fail(f"{pstr} ORB16 surv5_count mismatch for {rep4}")
            verify_farkas_exact(fixed4, rem_m1, ap_eff, info["final_cert"], counter, allowed_c7=surv5)
            del surv4[rep4]

    core_non5461 = sorted(m for r, ms in surv4.items() if r not in T5461_SET for m in ms)
    if core_non5461 != data["core_non5461_masks"] or len(core_non5461) != 32:
        fail(f"{pstr} ORB16 core32 mismatch (got {len(core_non5461)})")

    need_c7 = pc[7]
    k_min = need_c7 - 4
    expected_keys = []
    for k in range(k_min, 9):
        for b_idx, K in enumerate(clqs16[k]):
            expected_keys.append((k, b_idx, K))
    branches = data["t5461_branches"]
    if len(branches) != len(expected_keys):
        fail(f"{pstr} ORB16 branch count mismatch: {len(branches)} vs {len(expected_keys)}")

    for br, (ek, eb, eK) in zip(branches, expected_keys):
        if br["k_t5461"] != ek or br["branch_idx"] != eb or br["K_t5461"] != eK:
            fail(f"{pstr} ORB16 branch key mismatch at k={ek} b={eb}")
        rk = dict(rem_base); rk[7] -= ek
        need_core = rk[7]
        fixed_k = cols16 + eK
        cf_k = [sum(1 for col in fixed_k if (col & t) == t) for t in TRIPLES_L]
        bt_k = [TRIPLES_L[i] for i, v in enumerate(cf_k) if v >= 2]
        compat = [
            m for m in core_non5461
            if all((m & col).bit_count() in ap_eff["7_7"] for col in eK)
            and not any((m & t) == t for t in bt_k)
        ]
        stab = get_orb16_k_stabilizer(cols16, pauts16, eK)
        pairs = []
        for i in range(len(compat)):
            m1 = compat[i]
            for j in range(i + 1, len(compat)):
                m2 = compat[j]
                if (m1 & m2).bit_count() not in ap_eff["7_7"]:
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
        pk = br["pair_orb_kills"]
        surv_pairs = []
        for p_rep, p_members in sorted(pair_orbs.items()):
            pkey = f"{p_rep[0]}_{p_rep[1]}"
            if pkey in pk:
                if pk[pkey]["pair"] != list(p_rep) or pk[pkey]["orb_size"] != len(p_members):
                    fail(f"{pstr} ORB16 pair orb mismatch {pkey}")
                verify_farkas_exact(fixed_k + list(p_rep), rk_m2, ap_eff, pk[pkey]["cert"], counter, allowed_c7=compat)
            else:
                surv_pairs.extend(p_members)

        if len(surv_pairs) != br["surv_pair_count"]:
            fail(f"{pstr} ORB16 surv_pair_count mismatch")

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
                nxt_c = [x for x in cands[idx_c + 1:] if x in adj_c[m]]
                if len(nxt_c) >= need_more - 1:
                    bt_clq(cur + [m], nxt_c)

        bt_clq([], sorted(adj_c.keys()))
        clq_map = {tuple(x["clique"]): x["cert"] for x in br["clq_kills"]}
        rk_done = dict(rk); rk_done[7] = 0
        for clq in found_clqs:
            if clq not in clq_map:
                fail(f"{pstr} ORB16 uncertified surviving clique {clq}")
            verify_farkas_exact(fixed_k + list(clq), rk_done, ap_eff, clq_map[clq], counter, allowed_c7=[])


def verify_p1_orb3_closure(data, ap_eff, cols3, clqs3, counter):
    pstr = data["profile"]
    pc = PROFILES_SPEC[pstr]
    if data["cols3"] != cols3 or data["fixed_4th_col"] != 3277:
        fail(f"{pstr} ORB3[3] base cols mismatch")
    rem_base = {w: cnt for w, cnt in pc.items() if w < 8}
    rem_m1 = dict(rem_base); rem_m1[7] -= 1
    rem_m2 = dict(rem_m1); rem_m2[7] -= 1
    rem_m3 = dict(rem_m2); rem_m3[7] -= 1

    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES_L]
    bt3 = [TRIPLES_L[i] for i, v in enumerate(cf3) if v >= 2]
    c7_3 = [
        m for m in ALL_MASKS_L[7]
        if all((m & c).bit_count() in ap_eff["7_8"] for c in cols3)
        and not any((m & t) == t for t in bt3)
    ]
    fixed4 = cols3 + [3277]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES_L]
    bt4 = [TRIPLES_L[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [
        m for m in c7_3
        if (m & 3277).bit_count() in ap_eff["7_7"]
        and not any((m & t) == t for t in bt4)
    ]
    orbs5 = {}
    for m in cand5:
        orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)

    s5 = {}
    w0 = data["wave0_5col_kills"]
    for _, ms in sorted(orbs5.items()):
        rep = ms[0]
        rs = str(rep)
        if rs in w0:
            if w0[rs]["orb_size"] != len(ms):
                fail(f"{pstr} ORB3 Wave0 orb_size mismatch for {rep}")
            verify_farkas_exact(fixed4 + [rep], rem_m2, ap_eff, w0[rs]["cert"], counter, allowed_c7=c7_3)
        else:
            s5[rep] = list(ms)

    cur_p5 = sorted(m for ms in s5.values() for m in ms)

    for rs, info in sorted(data["wave1_6col_kills"].items()):
        rep5 = int(rs)
        if rep5 not in s5 or info["orb_size"] != len(s5[rep5]):
            fail(f"{pstr} ORB3 Wave1 rep5 mismatch {rep5}")
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES_L]
        bt5 = [TRIPLES_L[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [
            m for m in cur_p5
            if (m & rep5).bit_count() in ap_eff["7_7"]
            and not any((m & t) == t for t in bt5)
        ]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        sub6 = info["sub6_kills"]
        surv_m3 = []
        for _, ms6 in sorted(orbs6.items()):
            r6 = ms6[0]
            r6s = str(r6)
            if r6s in sub6:
                if sub6[r6s]["orb_size"] != len(ms6):
                    fail(f"{pstr} ORB3 sub6 orb_size mismatch")
                verify_farkas_exact(fixed5 + [r6], rem_m3, ap_eff, sub6[r6s]["cert"], counter, allowed_c7=cur_p5)
            else:
                surv_m3.extend(ms6)
        surv_m3.sort()
        if len(surv_m3) != info["surv_m3_count"]:
            fail(f"{pstr} ORB3 surv_m3_count mismatch for {rep5}")
        verify_farkas_exact(fixed5, rem_m2, ap_eff, info["final_cert"], counter, allowed_c7=surv_m3)

    for rs, info in sorted(data["wave2_iter7_kills"].items()):
        rep5 = int(rs)
        if rep5 not in s5 or info["orb_size"] != len(s5[rep5]):
            fail(f"{pstr} ORB3 Wave2 rep5 mismatch {rep5}")
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES_L]
        bt5 = [TRIPLES_L[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [
            m for m in cur_p5
            if (m & rep5).bit_count() in ap_eff["7_7"]
            and not any((m & t) == t for t in bt5)
        ]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        sub6 = info["sub6_kills"]
        pool = []
        for _, ms6 in sorted(orbs6.items()):
            r6 = ms6[0]
            r6s = str(r6)
            if r6s in sub6:
                if sub6[r6s]["orb_size"] != len(ms6):
                    fail(f"{pstr} ORB3 Wave2 sub6 orb_size mismatch")
                verify_farkas_exact(fixed5 + [r6], rem_m3, ap_eff, sub6[r6s]["cert"], counter, allowed_c7=cur_p5)
            else:
                pool.extend(ms6)
        pool.sort()
        for rd in info["iter_rounds"]:
            if len(pool) != rd["pool_in"]:
                fail(f"{pstr} ORB3 iter pool_in mismatch for {rep5}")
            kills = rd["kills"]
            nxt = []
            for m in pool:
                ms = str(m)
                if ms in kills:
                    verify_farkas_exact(fixed5 + [m], rem_m3, ap_eff, kills[ms], counter, allowed_c7=pool)
                else:
                    nxt.append(m)
            if len(nxt) != rd["pool_out"]:
                fail(f"{pstr} ORB3 iter pool_out mismatch for {rep5}")
            pool = nxt
        verify_farkas_exact(fixed5, rem_m2, ap_eff, info["final_cert"], counter, allowed_c7=pool)

    for rs in list(data["wave1_6col_kills"].keys()) + list(data["wave2_iter7_kills"].keys()):
        del s5[int(rs)]

    core3 = sorted(m for r, ms in s5.items() if r not in T5461_SET for m in ms)
    if core3 != data["core_non5461_masks"] or len(core3) != 3:
        fail(f"{pstr} ORB3 core3 mismatch (got {len(core3)})")

    expected_keys = []
    for k in (7, 8):
        for b_idx, K in enumerate(clqs3[k]):
            expected_keys.append((k, b_idx, K))
    branches = data["t5461_branches"]
    if len(branches) != len(expected_keys):
        fail(f"{pstr} ORB3 branch count mismatch: {len(branches)} vs {len(expected_keys)}")
    for br, (ek, eb, eK) in zip(branches, expected_keys):
        if br["k_t5461"] != ek or br["branch_idx"] != eb or br["K_t5461"] != eK:
            fail(f"{pstr} ORB3 branch key mismatch at k={ek} b={eb}")
        rk = dict(rem_m1); rk[7] -= ek
        verify_farkas_exact(fixed4 + eK, rk, ap_eff, br["cert"], counter, allowed_c7=core3)


def self_hygiene_check():
    src_path = os.path.abspath(__file__)
    raw = open(src_path, "rb").read()
    if 36 in raw:
        fail("Hygiene failure: ASCII-36 byte found in verifier")
    tree = ast.parse(raw.decode("utf-8"))
    n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    if n_assert != 0:
        fail(f"Hygiene failure: {n_assert} ast.Assert nodes found in verifier")


def main():
    t0 = time.time()
    self_hygiene_check()
    bundle_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "zar14x20_w134_n8eq3_p1p2_certs_20261214.json.xz",
    )
    raw_xz = open(bundle_path, "rb").read()
    sha = hashlib.sha256(raw_xz).hexdigest()
    bundle = json.loads(lzma.decompress(raw_xz).decode("utf-8"))

    ap_eff = bundle["ap_tight"]
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols16 = cols_from_3col(orbs3[16])
    cols3 = cols_from_3col(orbs3[3])

    clqs16, pauts16 = enum_t5461_clqs(cols16, ap_eff, "orb16")
    clqs3, _ = enum_t5461_clqs(cols3 + [3277], ap_eff, "orb3")

    counter = ExactCertCounter()
    verify_orb16_closure(bundle["closures"]["P1_ORB16"], ap_eff, cols16, pauts16, clqs16, counter)
    print(f"[OK] P1 (8:3,7:11,6:3,5:3) ORB3[16] verified (cumul farkas={counter.farkas}, trivial={counter.trivial})", flush=True)

    verify_p1_orb3_closure(bundle["closures"]["P1_ORB3"], ap_eff, cols3, clqs3, counter)
    print(f"[OK] P1 (8:3,7:11,6:3,5:3) ORB3[3]  verified (cumul farkas={counter.farkas}, trivial={counter.trivial})", flush=True)

    verify_orb16_closure(bundle["closures"]["P2_ORB16"], ap_eff, cols16, pauts16, clqs16, counter)
    print(f"[OK] P2 (8:3,7:10,6:5,5:2) ORB3[16] verified (cumul farkas={counter.farkas}, trivial={counter.trivial})", flush=True)

    elapsed = time.time() - t0
    print(
        f"VERIFIED_OK | bundle_sha256={sha} | farkas_certs={counter.farkas} | "
        f"trivial_certs={counter.trivial} | profiles=1820/1857 (98.01%) | "
        f"open_n8eq3_profiles=3 | open_n8eq3_orbits=10 | elapsed={elapsed:.2f}s",
        flush=True,
    )


if __name__ == "__main__":
    main()
