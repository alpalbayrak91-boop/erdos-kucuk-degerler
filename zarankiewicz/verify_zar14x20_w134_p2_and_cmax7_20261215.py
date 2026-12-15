#!/usr/bin/env python3
"""Independent zero-dependency (100% Python 3 stdlib, zero float, zero ast.Assert,
zero ASCII-36) exact-integer verifier for:
  zar14x20_w134_p2_and_cmax7_certs_20261215.json.xz

Verifies from scratch:
  1. Complete closure of P2 = 8:3,7:10,6:5,5:2 on ORB3[3] + 3277:
     - Wave 1 (6-col MBF): 6/11 non-T5461 5-col orbits (207 masks eliminated)
     - Wave 2 (6-col MBF + iterated 7-col self-tightening): 2/11 orbits (4879, 13063)
     - Wave 3 (6-col MBF + 1-step self-tightening -> pool56 + pair-edge MBF +
       exhaustive K_{3,3}-free 8-clique refutation): 2/11 orbits (4439, 1367)
     - Core verification: remaining non-T5461 pool = core3 = [3889, 12529, 13069]
     - Final Stage: T5461 k-clique split (k in {6, 7, 8}, 42 orbit branches) via
       direct Farkas or exhaustive core3 r-subset Farkas
  2. Exact-integer Farkas 2-column (7,7) overlap narrowing across all 10 open
     c_max = 7 (n_8 = 0) profiles + 3-column (7,7,7) orbit elimination on all
     3 n_7 = 18 profiles (20/60 3-col orbits certified infeasible).
"""
import hashlib
import itertools
import json
import lzma
import os
import sys
import time

R_ROWS = 14
TRIPLES = [
    (1 << a) | (1 << b) | (1 << c)
    for a, b, c in itertools.combinations(range(R_ROWS), 3)
]
ALL_MASKS = {
    w: [sum(1 << r for r in comb) for comb in itertools.combinations(range(R_ROWS), w)]
    for w in range(1, 9)
}
T5461_L = [m for m in ALL_MASKS[7] if all(((m >> (2 * t)) & 3) in (1, 2) for t in range(7))]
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


def fail(msg):
    raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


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


def enum_t5461_clqs_orb3(fixed4, ap_eff):
    cf0 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
    t1 = [TRIPLES[i] for i, v in enumerate(cf0) if v == 1]
    t2 = [TRIPLES[i] for i, v in enumerate(cf0) if v >= 2]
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


def check_farkas_exact(fixed_cols, rem_dict, ap_eff, cert, stats, allowed_c7=None):
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in TRIPLES]
    if max(cf) >= 3:
        trivial = "FIXED_TRIPLE_GE3"
        by_w = None
    else:
        bad_t = [TRIPLES[i] for i, v in enumerate(cf) if v >= 2]
        by_w = {}
        trivial = None
        for w in sorted(w for w, cnt in rem_dict.items() if cnt > 0):
            pool = allowed_c7 if (w == 7 and allowed_c7 is not None) else ALL_MASKS[w]
            ok = []
            for m in pool:
                if any((m & t) == t for t in bad_t):
                    continue
                if ap_eff is not None:
                    good = True
                    for c in fixed_cols:
                        wc = c.bit_count()
                        k1, k2 = (w, wc) if w <= wc else (wc, w)
                        key = f"{k1}_{k2}"
                        if key in ap_eff and (m & c).bit_count() not in ap_eff[key]:
                            good = False
                            break
                    if not good:
                        continue
                ok.append(m)
            if len(ok) < rem_dict[w]:
                trivial = f"POOL_LT_W{w}"
                break
            by_w[w] = ok

    kind = cert.get("kind")
    if kind == "TRIVIAL":
        if trivial != cert.get("reason"):
            fail(f"Trivial mismatch: got {trivial}, expected {cert.get('reason')}")
        stats["trivial"] += 1
        return
    if kind != "FARKAS":
        fail(f"Unknown cert kind: {kind}")
    if trivial is not None:
        fail(f"Cert is FARKAS but instance is trivially {trivial}")

    y_ub = []
    seen_t = set()
    for tidx, val in cert["y_ub"]:
        if type(tidx) is not int or type(val) is not int or val <= 0:
            fail("Invalid y_ub integer entry")
        if tidx < 0 or tidx >= len(TRIPLES) or tidx in seen_t:
            fail("Invalid or duplicate triple index in y_ub")
        if cf[tidx] >= 2:
            fail(f"y_ub references inactive triple {tidx} (cf={cf[tidx]})")
        seen_t.add(tidx)
        y_ub.append((TRIPLES[tidx], cf[tidx], val))

    y_eq = {}
    for k_str, v in cert["y_eq"].items():
        if type(v) is not int:
            fail("Non-integer y_eq entry")
        y_eq[int(k_str)] = v

    rhs = 0
    for _, cfi, val in y_ub:
        rhs += (2 - cfi) * val
    for w, cnt in rem_dict.items():
        if cnt > 0:
            if w not in y_eq:
                fail(f"Missing y_eq for weight {w}")
            rhs += cnt * y_eq[w]

    for w, ms in by_w.items():
        ub = 1 if (ap_eff is not None and f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        yw = y_eq[w]
        for m in ms:
            rc = yw
            for tmask, _, val in y_ub:
                if (m & tmask) == tmask:
                    rc += val
            if rc < 0:
                rhs += ub * (-rc)

    if rhs >= 0:
        fail(f"Farkas certificate failed: rhs = {rhs} >= 0")
    stats["farkas"] += 1


def verify_p2_orb3(sec, stats):
    if sec["profile"] != "8:3,7:10,6:5,5:2" or sec["orb3_idx"] != 3 or sec["fixed_4th_col"] != 3277:
        fail("Unexpected P2 ORB3[3] header")
    orbs3 = enum_3col_orbits(8, 8, 8)
    cols3 = cols_from_3col(orbs3[3])
    if sec["cols3"] != cols3:
        fail("cols3 mismatch")
    fixed4 = cols3 + [3277]
    rem_m1 = {7: 9, 6: 5, 5: 2}
    rem_m2 = {7: 8, 6: 5, 5: 2}
    rem_m3 = {7: 7, 6: 5, 5: 2}
    rem_m4 = {7: 6, 6: 5, 5: 2}
    rem_c7done = {6: 5, 5: 2}

    cf3 = [sum(1 for c in cols3 if (c & t) == t) for t in TRIPLES]
    bt3 = [TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
    c7_3 = [m for m in ALL_MASKS[7] if all((m & c).bit_count() in AP_TIGHT["7_8"] for c in cols3) and not any((m & t) == t for t in bt3)]
    cf4 = [sum(1 for c in fixed4 if (c & t) == t) for t in TRIPLES]
    bt4 = [TRIPLES[i] for i, v in enumerate(cf4) if v >= 2]
    cand5 = [m for m in c7_3 if (m & 3277).bit_count() in AP_TIGHT["7_7"] and not any((m & t) == t for t in bt4)]
    orbs5 = {}
    for m in cand5:
        orbs5.setdefault(canon5_s3(fixed4 + [m]), []).append(m)
    s5 = {ms[0]: sorted(ms) for _, ms in orbs5.items()}

    # Wave 1
    for rep_str, rec in sec["wave1_6col_kills"].items():
        rep5 = int(rep_str)
        if rep5 not in s5 or len(s5[rep5]) != rec["orb_size"]:
            fail(f"Wave1 invalid rep5 {rep5}")
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES]
        bt5 = [TRIPLES[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [m for m in cand5 if (m & rep5).bit_count() in AP_TIGHT["7_7"] and not any((m & t) == t for t in bt5)]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        surv_m3 = []
        for _, ms6 in sorted(orbs6.items()):
            r6 = ms6[0]
            if str(r6) in rec["sub6_kills"]:
                sk = rec["sub6_kills"][str(r6)]
                if sk["orb_size"] != len(ms6):
                    fail(f"Wave1 sub6 orb_size mismatch rep5={rep5} r6={r6}")
                check_farkas_exact(fixed5 + [r6], rem_m3, AP_TIGHT, sk["cert"], stats, allowed_c7=cand5)
            else:
                surv_m3.extend(ms6)
        surv_m3.sort()
        if len(surv_m3) != rec["surv_m3_count"]:
            fail(f"Wave1 surv_m3_count mismatch rep5={rep5}")
        check_farkas_exact(fixed5, rem_m2, AP_TIGHT, rec["final_cert"], stats, allowed_c7=surv_m3)
        del s5[rep5]

    # Wave 2
    for rep_str, rec in sec["wave2_iter7_kills"].items():
        rep5 = int(rep_str)
        if rep5 not in s5 or len(s5[rep5]) != rec["orb_size"]:
            fail(f"Wave2 invalid rep5 {rep5}")
        cur_pool = sorted(m for ms in s5.values() for m in ms)
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES]
        bt5 = [TRIPLES[i] for i, v in enumerate(cf5) if v >= 2]
        cand6 = [m for m in cur_pool if (m & rep5).bit_count() in AP_TIGHT["7_7"] and not any((m & t) == t for t in bt5)]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        surv_m3 = []
        for _, ms6 in sorted(orbs6.items()):
            r6 = ms6[0]
            if str(r6) in rec["sub6_kills"]:
                sk = rec["sub6_kills"][str(r6)]
                if sk["orb_size"] != len(ms6):
                    fail(f"Wave2 sub6 orb_size mismatch rep5={rep5} r6={r6}")
                check_farkas_exact(fixed5 + [r6], rem_m3, AP_TIGHT, sk["cert"], stats, allowed_c7=cur_pool)
            else:
                surv_m3.extend(ms6)
        pool = sorted(surv_m3)
        for rd in rec["iter_rounds"]:
            if len(pool) != rd["pool_in"]:
                fail(f"Wave2 iter pool_in mismatch rep5={rep5}")
            nxt = []
            for m in pool:
                if str(m) in rd["kills"]:
                    check_farkas_exact(fixed5 + [m], rem_m3, AP_TIGHT, rd["kills"][str(m)], stats, allowed_c7=pool)
                else:
                    nxt.append(m)
            if len(nxt) != rd["pool_out"]:
                fail(f"Wave2 iter pool_out mismatch rep5={rep5}")
            pool = nxt
        check_farkas_exact(fixed5, rem_m2, AP_TIGHT, rec["final_cert"], stats, allowed_c7=pool)
        del s5[rep5]

    # Wave 3
    cur_pool_w3 = sorted(m for ms in s5.values() for m in ms)
    for rep_str, rec in sec["wave3_pair_clq8_kills"].items():
        rep5 = int(rep_str)
        if rep5 not in s5 or len(s5[rep5]) != rec["orb_size"]:
            fail(f"Wave3 invalid rep5 {rep5}")
        fixed5 = fixed4 + [rep5]
        cf5 = [sum(1 for c in fixed5 if (c & t) == t) for t in TRIPLES]
        bt5 = [TRIPLES[i] for i, v in enumerate(cf5) if v >= 2]
        t1_5 = [TRIPLES[i] for i, v in enumerate(cf5) if v == 1]
        cand6 = [m for m in cur_pool_w3 if (m & rep5).bit_count() in AP_TIGHT["7_7"] and not any((m & t) == t for t in bt5)]
        orbs6 = {}
        for m in cand6:
            orbs6.setdefault(canon6_32box(fixed5 + [m]), []).append(m)
        surv_m3 = []
        for _, ms6 in sorted(orbs6.items()):
            r6 = ms6[0]
            if str(r6) in rec["sub6_kills"]:
                sk = rec["sub6_kills"][str(r6)]
                if sk["orb_size"] != len(ms6):
                    fail(f"Wave3 sub6 orb_size mismatch rep5={rep5} r6={r6}")
                check_farkas_exact(fixed5 + [r6], rem_m3, AP_TIGHT, sk["cert"], stats, allowed_c7=cur_pool_w3)
            else:
                surv_m3.extend(ms6)
        surv_m3.sort()
        if len(surv_m3) != rec["iter0_pool_in"]:
            fail(f"Wave3 iter0_pool_in mismatch rep5={rep5}")
        pool56 = []
        for m in surv_m3:
            if str(m) in rec["iter0_kills"]:
                check_farkas_exact(fixed5 + [m], rem_m3, AP_TIGHT, rec["iter0_kills"][str(m)], stats, allowed_c7=surv_m3)
            else:
                pool56.append(m)
        if pool56 != rec["pool56_masks"]:
            fail(f"Wave3 pool56 mismatch rep5={rep5}")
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
        if len(edges) != rec["total_pairs"]:
            fail(f"Wave3 total_pairs mismatch rep5={rep5}")
        surv_edges = []
        for i, j in edges:
            key = f"{pool56[i]}_{pool56[j]}"
            if key in rec["pair_kills"]:
                check_farkas_exact(fixed5 + [pool56[i], pool56[j]], rem_m4, AP_TIGHT, rec["pair_kills"][key], stats, allowed_c7=pool56)
            else:
                surv_edges.append((i, j))
        if len(surv_edges) != rec["surv_pair_count"]:
            fail(f"Wave3 surv_pair_count mismatch rep5={rep5}")
        adj = [0] * n
        for i, j in surv_edges:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        found8 = []

        def bt(cur_idx, cur_masks, cand_bits):
            if len(cur_idx) == 8:
                found8.append(tuple(cur_masks))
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
        cert_clqs = {tuple(x["clique"]): x["cert"] for x in rec["clq8_kills"]}
        if set(found8) != set(cert_clqs.keys()):
            fail(f"Wave3 8-clique set mismatch rep5={rep5}: found={len(found8)}, cert={len(cert_clqs)}")
        for clq in found8:
            check_farkas_exact(fixed5 + list(clq), rem_c7done, AP_TIGHT, cert_clqs[clq], stats, allowed_c7=[])
        del s5[rep5]

    core3 = sorted(m for r, ms in s5.items() if r not in T5461_SET for m in ms)
    if core3 != sec["core_non5461_masks"] or len(core3) != 3:
        fail(f"core3 mismatch: {core3}")

    # Final T5461 branches
    clqs3 = enum_t5461_clqs_orb3(fixed4, AP_TIGHT)
    by_kb = {(b["k_t5461"], b["branch_idx"]): b for b in sec["t5461_branches"]}
    expected_total = sum(len(clqs3[k]) for k in (6, 7, 8))
    if len(by_kb) != expected_total:
        fail(f"T5461 branch count mismatch: {len(by_kb)} != {expected_total}")
    for k in (6, 7, 8):
        rk = dict(rem_m1)
        rk[7] -= k
        need_core = rk[7]
        for b_idx, K in enumerate(clqs3[k]):
            b = by_kb[(k, b_idx)]
            if b["K_t5461"] != K:
                fail(f"T5461 K mismatch k={k} b={b_idx}")
            if b["mode"] == "DIRECT":
                check_farkas_exact(fixed4 + K, rk, AP_TIGHT, b["cert"], stats, allowed_c7=core3)
            elif b["mode"] == "SUBSET_SPLIT":
                expected_subs = [tuple(sub) for sub in itertools.combinations(core3, need_core)]
                cert_subs = {tuple(sk["subset"]): sk["cert"] for sk in b["subset_kills"]}
                if set(expected_subs) != set(cert_subs.keys()):
                    fail(f"T5461 subset set mismatch k={k} b={b_idx}")
                for sub in expected_subs:
                    check_farkas_exact(fixed4 + K + list(sub), rem_c7done, AP_TIGHT, cert_subs[sub], stats, allowed_c7=[])
            else:
                fail(f"Unknown T5461 branch mode: {b['mode']}")


def verify_cmax7_frontier(records, stats):
    if len(records) != len(OPEN10_CMAX7):
        fail(f"Expected {len(OPEN10_CMAX7)} c_max=7 records, got {len(records)}")
    orbs777 = enum_3col_orbits(7, 7, 7)
    valid_orbs777 = []
    for s3 in orbs777:
        cols = cols_from_3col(s3)
        if all((cols[i] & cols[j]).bit_count() in (2, 3, 4) for i in range(3) for j in range(i + 1, 3)):
            valid_orbs777.append((list(s3), cols))

    total_orb3_killed = 0
    for rec, (pstr, pc) in zip(records, OPEN10_CMAX7):
        if rec["profile"] != pstr:
            fail(f"c_max=7 profile mismatch: {rec['profile']} != {pstr}")
        rem2 = dict(pc)
        rem2[7] -= 2
        surv_ovs = []
        for ov in range(8):
            c1 = (1 << 7) - 1
            c2 = ((1 << ov) - 1) | (((1 << (7 - ov)) - 1) << 7)
            if str(ov) in rec["ov77_kills"]:
                okrec = rec["ov77_kills"][str(ov)]
                if okrec["cols2"] != [c1, c2]:
                    fail(f"c_max=7 cols2 mismatch on {pstr} ov={ov}")
                check_farkas_exact([c1, c2], rem2, None, okrec["cert"], stats)
            else:
                surv_ovs.append(ov)
        if surv_ovs != rec["ov77_surv"]:
            fail(f"c_max=7 ov77_surv mismatch on {pstr}")
        if surv_ovs == [2, 3, 4]:
            rem3 = dict(pc)
            rem3[7] -= 3
            ap3 = {"7_7": [2, 3, 4]}
            surv3 = []
            for idx, (s3, cols) in enumerate(valid_orbs777):
                if str(idx) in rec["orb777_kills"]:
                    orec = rec["orb777_kills"][str(idx)]
                    if orec["s3"] != s3 or orec["cols3"] != cols:
                        fail(f"c_max=7 orb777 mismatch on {pstr} idx={idx}")
                    check_farkas_exact(cols, rem3, ap3, orec["cert"], stats)
                    total_orb3_killed += 1
                else:
                    surv3.append(idx)
            if surv3 != rec["orb777_surv"]:
                fail(f"c_max=7 orb777_surv mismatch on {pstr}")
    if total_orb3_killed != 20:
        fail(f"Expected 20 c_max=7 orb777 kills, got {total_orb3_killed}")


def main():
    t0 = time.time()
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "zar14x20_w134_p2_and_cmax7_certs_20261215.json.xz",
    )
    comp = open(cert_path, "rb").read()
    sha = hashlib.sha256(comp).hexdigest()
    bundle = json.loads(lzma.decompress(comp).decode("utf-8"))

    stats_p2 = {"farkas": 0, "trivial": 0}
    verify_p2_orb3(bundle["p2_orb3_closure"], stats_p2)

    stats_c7 = {"farkas": 0, "trivial": 0}
    verify_cmax7_frontier(bundle["cmax7_frontier_reduction"], stats_c7)

    tot_f = stats_p2["farkas"] + stats_c7["farkas"]
    tot_t = stats_p2["trivial"] + stats_c7["trivial"]
    print(
        f"VERIFIED_OK in {time.time()-t0:.2f}s | XZ={len(comp)} B | SHA256={sha} | "
        f"P2_ORB3=(farkas={stats_p2['farkas']}, trivial={stats_p2['trivial']}) | "
        f"CMAX7=(farkas={stats_c7['farkas']}, trivial={stats_c7['trivial']}) | "
        f"TOTAL=(farkas={tot_f}, trivial={tot_t})"
    )


if __name__ == "__main__":
    main()
