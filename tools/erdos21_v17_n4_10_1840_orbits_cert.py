#!/usr/bin/env python3
"""
Erdos Problem #21 (|F| = 12, k = 5) — (17, 1, 6, 10) Canonical 1840-Orbit RefTree Certifier
===============================================================================================
Enumerates all 1,840 canonical S_6 x (B_1 x S_10) V3-submatrix orbits for (|V|, n2, n3, n4) = (17, 1, 6, 10),
constructs exact first-order Pairwise Clique-Cover RefTree certificates for all 1,840/1,840 orbits,
verifies exact Lean `checkOrbitEntry10` semantics on every orbit, and emits 10 balanced Pure-Init Lean 4
soundness files (`Erdos21V17N4Ten1840OrbitsPart01..10Soundness.lean`).
"""
import argparse
import hashlib
import itertools
import json
import pathlib
import time
def run_v3_orbits_17_1_6_10():
    t0 = time.time()
    v_count, n2, n3, n4 = 17, 1, 6, 10
    f_dual = 2 * n2
    f_free = 12 - f_dual
    e2_cap = n2 + 3 * n3 + 6 * n4 - 66
    dual_mask = sum(1 << (11 - e) for e in range(f_dual))
    pair_masks = [(1 << (11 - 2 * i)) | (1 << (11 - (2 * i + 1))) for i in range(n2)]

    all_masks = [
        m
        for m in range(4095, -1, -1)
        if m.bit_count() == 3 and all((m & pm) != pm for pm in pair_masks)
    ]
    max_k3 = [min(n3, 2 if e < f_dual else 4) for e in range(12)]
    min_k3 = [max(0, (4 if e < f_dual else 5) - n4) for e in range(12)]
    mantel_lut = (0, 0, 0, 1, 2, 4)

    nodes = 0
    raw_mat = 0
    surv = []

    for t_max in range(min(3, n2) + 1):
        if 3 - t_max > f_free:
            continue
        masks_raw = sorted((m for m in all_masks if (m & dual_mask).bit_count() <= t_max), reverse=True)
        r0 = 0
        for i in range(t_max):
            r0 |= 1 << (11 - 2 * i)
        for j in range(3 - t_max):
            r0 |= 1 << (11 - (f_dual + j))
        if not masks_raw or masks_raw[0] != r0:
            continue

        col_k3 = [0] * 12
        col_m3 = [0] * 12
        ok0 = True
        for e in range(12):
            if (r0 >> (11 - e)) & 1:
                col_k3[e] = 1
                col_m3[e] = 1
                if 1 > max_k3[e]:
                    ok0 = False
        if not ok0:
            continue

        b0_list = []
        if 3 - t_max > 1:
            b0_list.append(tuple(11 - (f_dual + j) for j in range(3 - t_max)))
        rem_f = f_free - (3 - t_max)
        if rem_f > 1:
            b0_list.append(tuple(11 - (f_dual + (3 - t_max) + j) for j in range(rem_f)))
        b0 = tuple(b0_list)

        masks = [(m, tuple(e for e in range(12) if (m >> (11 - e)) & 1)) for m in masks_raw]
        m_len = len(masks)
        rows = [0] * n3
        rows[0] = r0

        def dfs(d, start_idx, bl, cur_ex):
            nonlocal nodes, raw_mat
            nodes += 1
            if d == n3:
                raw_mat += 1
                sum_b = 0
                m_dem = 0
                k4 = [0] * 12
                for e in range(12):
                    if col_k3[e] < min_k3[e]:
                        return
                    ke = (4 if e < f_dual else 5) - col_k3[e]
                    k4[e] = ke
                    sum_b += ke * (ke - 1) // 2
                    m_dem += mantel_lut[ke]
                v4p = n4 * (n4 - 1) // 2
                if sum_b < v4p or 2 * (sum_b - v4p) < m_dem:
                    return
                for i in range(n2):
                    if k4[2 * i] + k4[2 * i + 1] > n4:
                        return
                for a in range(12):
                    k2_a = 1 if a < f_dual else 0
                    budget = k4[a] - k2_a - 1
                    ma = col_m3[a]
                    ex3 = 0
                    for b in range(12):
                        if b == a or (a < f_dual and b < f_dual and a // 2 == b // 2):
                            continue
                        iv3 = (ma & col_m3[b]).bit_count()
                        if iv3 > 1:
                            ex3 += iv3 - 1
                    if ex3 > budget:
                        return
                surv.append(tuple(col_m3))
                return

            rem = n3 - d
            deficit = sum(min_k3[e] - col_k3[e] for e in range(12) if col_k3[e] < min_k3[e])
            if deficit > 3 * rem:
                return
            rem1_cap = 3 * (rem - 1)
            bit_d = 1 << d

            for idx in range(start_idx, m_len):
                m, hits = masks[idx]
                blk_ok = True
                for grp in bl:
                    prev = (m >> grp[0]) & 1
                    for bit in grp[1:]:
                        cur = (m >> bit) & 1
                        if prev < cur:
                            blk_ok = False
                            break
                        prev = cur
                    if not blk_ok:
                        break
                if not blk_ok:
                    continue

                ds_ok = True
                for i in range(n2):
                    if col_m3[2 * i] == col_m3[2 * i + 1]:
                        if ((m >> (11 - 2 * i)) & 1) < ((m >> (11 - (2 * i + 1))) & 1):
                            ds_ok = False
                            break
                if not ds_ok:
                    continue

                h0, h1, h2 = hits
                if col_k3[h0] >= max_k3[h0] or col_k3[h1] >= max_k3[h1] or col_k3[h2] >= max_k3[h2]:
                    continue
                red = (col_k3[h0] < min_k3[h0]) + (col_k3[h1] < min_k3[h1]) + (col_k3[h2] < min_k3[h2])
                if deficit - red > rem1_cap:
                    continue

                p_ok = True
                for u in range(d):
                    inter = rows[u] & m
                    if (inter & dual_mask) and inter.bit_count() >= 2:
                        p_ok = False
                        break
                if not p_ok:
                    continue

                if d >= 3:
                    q_ok = True
                    for u in range(d):
                        um = rows[u] | m
                        for v in range(u + 1, d):
                            uvm = um | rows[v]
                            if uvm.bit_count() < 9:
                                continue
                            for w in range(v + 1, d):
                                if (uvm | rows[w]) == 4095:
                                    q_ok = False
                                    break
                            if not q_ok:
                                break
                        if not q_ok:
                            break
                    if not q_ok:
                        continue

                add_ex = bool(col_m3[h0] & col_m3[h1]) + bool(col_m3[h0] & col_m3[h2]) + bool(col_m3[h1] & col_m3[h2])
                if cur_ex + add_ex > e2_cap:
                    continue

                rows[d] = m
                for e in hits:
                    col_k3[e] += 1
                    col_m3[e] |= bit_d

                next_bl = []
                for grp in bl:
                    ones = tuple(bit for bit in grp if (m >> bit) & 1)
                    zeros = tuple(bit for bit in grp if not ((m >> bit) & 1))
                    if len(ones) > 1:
                        next_bl.append(ones)
                    if len(zeros) > 1:
                        next_bl.append(zeros)
                dfs(d + 1, idx, tuple(next_bl), cur_ex + add_ex)

                for e in hits:
                    col_k3[e] -= 1
                    col_m3[e] ^= bit_d

        dfs(1, 0, b0, 0)

    canon_set = set()
    max_v = 1 << n3
    for cm in surv:
        k3_col = [c.bit_count() for c in cm]
        rmask = [sum(((cm[e] >> r) & 1) << e for e in range(12)) for r in range(n3)]
        d_mask_lo = (1 << f_dual) - 1
        sig = []
        for r in range(n3):
            rm = rmask[r]
            d_ks = sorted(k3_col[e] for e in range(f_dual) if (rm >> e) & 1)
            f_ks = sorted(k3_col[e] for e in range(f_dual, 12) if (rm >> e) & 1)
            co_s = sorted(
                (((rm & rmask[r2]) & d_mask_lo).bit_count(), ((rm & rmask[r2]) >> f_dual).bit_count())
                for r2 in range(n3)
                if r2 != r
            )
            sig.append((len(d_ks), tuple(d_ks), tuple(f_ks), tuple(co_s)))
        order = sorted(range(n3), key=lambda x: sig[x], reverse=True)
        groups = []
        for r in order:
            if not groups or sig[groups[-1][0]] != sig[r]:
                groups.append([r])
            else:
                groups[-1].append(r)
        best_c = None
        for prod_perms in itertools.product(*(itertools.permutations(g) for g in groups)):
            inv_p = [0] * n3
            pos = 0
            for pg in prod_perms:
                for orig_r in pg:
                    inv_p[orig_r] = pos
                    pos += 1
            lut = [sum(((v >> r) & 1) << inv_p[r] for r in range(n3)) for v in range(max_v)]
            a0, b0_ = lut[cm[0]], lut[cm[1]]
            if a0 < b0_:
                a0, b0_ = b0_, a0
            cand = (a0, b0_, *sorted((lut[cm[e]] for e in range(2, 12)), reverse=True))
            if best_c is None or cand < best_c:
                best_c = cand
        canon_set.add(best_c)

    orbits = sorted(canon_set)
    print(f"Enumerated {len(orbits)} orbits in {time.time()-t0:.2f}s (dfs_nodes={nodes}, raw={raw_mat}, surv={len(surv)})")
    return orbits

pop12 = tuple(i.bit_count() for i in range(4096))
w4_all = [
    ((1 << a) | (1 << b) | (1 << c) | (1 << d), a, b, c, d)
    for a, b, c, d in itertools.combinations(range(12), 4)
]

def build_reftree_17_1_6_10(cm3):
    f_dual = 2
    dual_mask = 3
    k3 = [pop12[c] for c in cm3]
    k2 = [1 if e < f_dual else 0 for e in range(12)]
    need_v4 = [5 - k2[e] - k3[e] for e in range(12)]
    cv3 = [[pop12[cm3[a] & cm3[b]] for b in range(12)] for a in range(12)]
    ex_v3 = [
        sum(
            max(0, cv3[a][b] - 1)
            for b in range(12)
            if b != a and not (a < f_dual and b < f_dual and a // 2 == b // 2)
        )
        for a in range(12)
    ]
    rem_ex0 = [need_v4[a] - k2[a] - 1 - ex_v3[a] for a in range(12)]
    max_iv4 = [[12] * 12 for _ in range(12)]
    req_pairs = []
    for e1 in range(12):
        for e2 in range(e1 + 1, 12):
            if e1 < f_dual and e1 // 2 == e2 // 2:
                max_iv4[e1][e2] = max_iv4[e2][e1] = 0
                continue
            c3 = cv3[e1][e2]
            min_iv = 1 if c3 == 0 else 0
            if (e1 < f_dual or e2 < f_dual) and c3 >= 1:
                mx = 0
            else:
                mx = min(need_v4[e1], need_v4[e2], min_iv + min(rem_ex0[e1], rem_ex0[e2], 4 - max(1, c3)))
            max_iv4[e1][e2] = max_iv4[e2][e1] = mx
            if min_iv == 1:
                req_pairs.append((e1, e2))

    v2_rmask = [3]
    v3_rmask = [sum(((cm3[e] >> r) & 1) << e for e in range(12)) for r in range(6)]
    fixed = v2_rmask + v3_rmask
    pair_f = [fixed[i] | fixed[j] for i in range(len(fixed)) for j in range(i + 1, len(fixed))]
    trip_f = [
        fixed[i] | fixed[j] | fixed[k]
        for i in range(len(fixed))
        for j in range(i + 1, len(fixed))
        for k in range(j + 1, len(fixed))
    ]

    valid_m = []
    valid_tup = []
    for mask, a, b, c, d in w4_all:
        if not (need_v4[a] and need_v4[b] and need_v4[c] and need_v4[d]):
            continue
        if not (max_iv4[a][b] and max_iv4[a][c] and max_iv4[a][d] and max_iv4[b][c] and max_iv4[b][d] and max_iv4[c][d]):
            continue
        if any(pop12[mask | pf] > 9 for pf in pair_f):
            continue
        if any((mask | tf) == 4095 for tf in trip_f):
            continue
        valid_m.append(mask)
        valid_tup.append((a, b, c, d))

    k_len = len(valid_m)
    col_bits = [0] * 12
    for i, (a, b, c, d) in enumerate(valid_tup):
        bit = 1 << i
        col_bits[a] |= bit; col_bits[b] |= bit; col_bits[c] |= bit; col_bits[d] |= bit
    for e in range(12):
        if col_bits[e].bit_count() < need_v4[e]:
            return ('deadCol', e)
    req_bits = [col_bits[e1] & col_bits[e2] for (e1, e2) in req_pairs]
    for r_idx, rb in enumerate(req_bits):
        if rb == 0:
            return ('deadReq', req_pairs[r_idx][0], req_pairs[r_idx][1])

    all_k = (1 << k_len) - 1
    pair_forbid = [[0] * 12 for _ in range(12)]
    for a in range(12):
        for b in range(a + 1, 12):
            if max_iv4[a][b] <= 1:
                pair_forbid[a][b] = col_bits[a] & col_bits[b]
    comp_pfs = [4095 ^ pf for pf in pair_f if pop12[4095 ^ pf] <= 8]

    compat = [0] * k_len
    for i, (a, b, c, d) in enumerate(valid_tup):
        mi = valid_m[i]
        cand_j = (col_bits[a] | col_bits[b] | col_bits[c] | col_bits[d]) ^ (1 << i)
        cand_j &= ~(pair_forbid[a][b] | pair_forbid[a][c] | pair_forbid[a][d] | pair_forbid[b][c] | pair_forbid[b][d] | pair_forbid[c][d])
        cand_j &= all_k ^ ((1 << (i + 1)) - 1)
        ci = compat[i]
        while cand_j:
            lsb = cand_j & -cand_j
            cand_j ^= lsb
            j = lsb.bit_length() - 1
            mj = valid_m[j]
            inter = mi & mj
            if (inter & dual_mask) and pop12[inter] > 2:
                continue
            uij = mi | mj
            if any(pop12[uij | fr] > 9 for fr in fixed):
                continue
            if any((uij & cp) == cp for cp in comp_pfs):
                continue
            ci |= lsb
            compat[j] |= 1 << i
        compat[i] = ci

    rem_col = list(need_v4)

    def build_tree(dep, cand, uncov):
        best_cnt = 10**9
        best_av = 0
        for e in range(12):
            rc = rem_col[e]
            if rc > 0:
                av = cand & col_bits[e]
                cnt = av.bit_count()
                if cnt < rc:
                    return ('deadCol', e)
                slack = cnt - rc + 1
                if slack < best_cnt:
                    best_cnt = slack
                    best_av = av
                    if best_cnt == 1:
                        break
        if best_cnt > 1:
            for r_idx in uncov:
                av = cand & req_bits[r_idx]
                cnt = av.bit_count()
                if cnt == 0:
                    return ('deadReq', req_pairs[r_idx][0], req_pairs[r_idx][1])
                if cnt < best_cnt:
                    best_cnt = cnt
                    best_av = av
                    if best_cnt == 1:
                        break
        lsb = best_av & -best_av
        idx = lsb.bit_length() - 1
        a, b, c, d = valid_tup[idx]
        rem_col[a] -= 1; rem_col[b] -= 1; rem_col[c] -= 1; rem_col[d] -= 1
        zmask = 0
        if rem_col[a] == 0: zmask |= col_bits[a]
        if rem_col[b] == 0: zmask |= col_bits[b]
        if rem_col[c] == 0: zmask |= col_bits[c]
        if rem_col[d] == 0: zmask |= col_bits[d]
        next_uncov = [r for r in uncov if not ((req_bits[r] >> idx) & 1)]
        if dep + 1 == 10:
            raise RuntimeError("Found solution!")
        t_picked = build_tree(dep + 1, (cand ^ lsb) & compat[idx] & (~zmask), next_uncov)
        rem_col[a] += 1; rem_col[b] += 1; rem_col[c] += 1; rem_col[d] += 1
        t_skipped = build_tree(dep, cand ^ lsb, uncov)
        return ('branch', a, b, c, d, t_picked, t_skipped)

    return build_tree(0, all_k, list(range(len(req_bits))))

def bit6(c, u):
    return ((c >> u) & 1) == 1

def pop6(c):
    return c.bit_count()

def inter_pop6(c1, c2):
    return (c1 & c2).bit_count()

def is_dual_sibling_10(a, b):
    return (a == 0 and b == 1) or (a == 1 and b == 0)

def is_req_pair_10(cm3, a, b):
    return (a < b) and (b < 12) and (not is_dual_sibling_10(a, b)) and inter_pop6(cm3[a], cm3[b]) == 0

def mk_quad(a, b, c, d):
    return (1 << a) | (1 << b) | (1 << c) | (1 << d)

def check_orbit_entry_10(cm3, tree_str):
    assert len(cm3) == 12
    assert all(c <= 63 for c in cm3)
    assert sum(pop6(c) for c in cm3) == 18
    assert inter_pop6(cm3[0], cm3[1]) == 0

    need_v4 = [5 - (1 if e < 2 else 0) - pop6(cm3[e]) for e in range(12)]
    fixed7 = [3] + [sum((1 << j) if bit6(cm3[j], r) else 0 for j in range(12)) for r in range(6)]
    assert all(fixed7[r + 1].bit_count() == 3 for r in range(6))
    assert all((1 if e < 2 else 0) + pop6(cm3[e]) <= 5 for e in range(12))

    ex_v3 = [
        sum(
            0 if (b == a or is_dual_sibling_10(a, b)) else max(0, inter_pop6(cm3[a], cm3[b]) - 1)
            for b in range(12)
        )
        for a in range(12)
    ]
    rem_ex0 = [(need_v4[a] - (1 if a < 2 else 0) - 1) - ex_v3[a] for a in range(12)]
    assert all(r >= 0 for r in rem_ex0)

    def max_iv4_fn(a, b):
        if a == b or is_dual_sibling_10(a, b):
            return 0
        c3 = inter_pop6(cm3[a], cm3[b])
        min_iv = 1 if c3 == 0 else 0
        if (a < 2 or b < 2) and c3 >= 1:
            return 0
        return min(need_v4[a], need_v4[b], min_iv + min(rem_ex0[a], rem_ex0[b], 4 - max(1, c3)))

    pos_mask = [sum((1 << b) if max_iv4_fn(a, b) >= 1 else 0 for b in range(12)) for a in range(12)]
    allow2_mask = [sum((1 << b) if max_iv4_fn(a, b) >= 2 else 0 for b in range(12)) for a in range(12)]

    pair_all = list({fixed7[i] | fixed7[j] for i in range(7) for j in range(i + 1, 7)})
    pair_f_ge6 = [pf for pf in pair_all if pf.bit_count() >= 6]
    pair_f_ge5 = [pf for pf in pair_all if pf.bit_count() >= 5]
    trip_all = list({fixed7[i] | fixed7[j] | fixed7[k] for i in range(7) for j in range(i + 1, 7) for k in range(j + 1, 7)})
    trip_f_ge8 = [tf for tf in trip_all if tf.bit_count() >= 8]

    def compat_r12(m1, m2):
        inter = m1 & m2
        if inter == 0:
            return False
        pi = inter.bit_count()
        if pi > 3:
            return False
        if (inter & 3) != 0 and pi > 2:
            return False
        if pi >= 2:
            for a in range(12):
                if (inter >> a) & 1:
                    if (inter & allow2_mask[a]).bit_count() != pi - 1:
                        return False
        uij = m1 | m2
        if any((uij | fr).bit_count() > 9 for fr in fixed7):
            return False
        if any((uij | pf) == 4095 for pf in pair_f_ge5):
            return False
        return True

    def valid_cand(picked, skipped, m):
        if m in skipped:
            return False
        if any((p & m) == 0 for p in picked):
            return False
        if any((m | pf).bit_count() > 9 for pf in pair_f_ge6):
            return False
        if any((m | tf) == 4095 for tf in trip_f_ge8):
            return False
        if any(not compat_r12(p, m) for p in picked):
            return False
        return True

    tokens = tree_str.replace("(", " ( ").replace(")", " ) ").split()
    pos = 0
    def parse():
        nonlocal pos
        tok = tokens[pos]
        if tok == "(":
            pos += 1
            res = parse()
            assert tokens[pos] == ")"
            pos += 1
            return res
        elif tok == ".deadCol":
            pos += 1
            e = int(tokens[pos]); pos += 1
            return ("deadCol", e)
        elif tok == ".deadReq":
            pos += 1
            a = int(tokens[pos]); pos += 1
            b = int(tokens[pos]); pos += 1
            return ("deadReq", a, b)
        elif tok == ".branch":
            pos += 1
            a = int(tokens[pos]); pos += 1
            b = int(tokens[pos]); pos += 1
            c = int(tokens[pos]); pos += 1
            d = int(tokens[pos]); pos += 1
            t1 = parse()
            t2 = parse()
            return ("branch", a, b, c, d, t1, t2)
        else:
            raise ValueError(tok)
    tree = parse()

    def check_tree(tr, rem_depth, rem_cols, z_mask, picked, skipped):
        kind = tr[0]
        if kind == "deadReq":
            _, a, b = tr
            if not (is_req_pair_10(cm3, a, b) and not any(((p >> a) & 1) and ((p >> b) & 1) for p in picked)):
                return False
            if ((z_mask >> a) & 1) or ((z_mask >> b) & 1) or not ((pos_mask[a] >> b) & 1):
                return True
            pab = pos_mask[a] & pos_mask[b]
            cands = [c for c in range(12) if c != a and c != b and not ((z_mask >> c) & 1) and ((pab >> c) & 1)]
            for i, c in enumerate(cands):
                for d in cands[i + 1:]:
                    if ((pos_mask[c] >> d) & 1) and valid_cand(picked, skipped, mk_quad(a, b, c, d)):
                        return False
            return True
        elif kind == "deadCol":
            _, e = tr
            rc = rem_cols[e]
            if not (e < 12 and rc >= 1):
                return False
            if (z_mask >> e) & 1:
                return True
            pe = pos_mask[e]
            cands = [c for c in range(12) if c != e and not ((z_mask >> c) & 1) and ((pe >> c) & 1)]
            cnt = 0
            for i, a in enumerate(cands):
                for j in range(i + 1, len(cands)):
                    b = cands[j]
                    if (pos_mask[a] >> b) & 1:
                        for k in range(j + 1, len(cands)):
                            c = cands[k]
                            if ((pos_mask[a] >> c) & 1) and ((pos_mask[b] >> c) & 1):
                                if valid_cand(picked, skipped, mk_quad(e, a, b, c)):
                                    cnt += 1
            return cnt < rc
        else:
            _, a, b, c, d, t1, t2 = tr
            if rem_depth == 0:
                return False
            if not (a < b < c < d < 12):
                return False
            if ((z_mask >> a) & 1) or ((z_mask >> b) & 1) or ((z_mask >> c) & 1) or ((z_mask >> d) & 1):
                return False
            if not (((pos_mask[a] >> b) & 1) and ((pos_mask[a] >> c) & 1) and ((pos_mask[a] >> d) & 1) and
                    ((pos_mask[b] >> c) & 1) and ((pos_mask[b] >> d) & 1) and ((pos_mask[c] >> d) & 1)):
                return False
            if not (rem_cols[a] >= 1 and rem_cols[b] >= 1 and rem_cols[c] >= 1 and rem_cols[d] >= 1):
                return False
            m = mk_quad(a, b, c, d)
            if not valid_cand(picked, skipped, m):
                return False
            rem_cols2 = [rem_cols[e] - (1 if (m >> e) & 1 else 0) for e in range(12)]
            z_mask2 = z_mask
            for e in range(12):
                if rem_cols2[e] == 0:
                    z_mask2 |= (1 << e)
            return check_tree(t1, rem_depth - 1, rem_cols2, z_mask2, [m] + picked, [m] + skipped) and \
                   check_tree(t2, rem_depth, rem_cols, z_mask, picked, [m] + skipped)

    z_mask0 = sum((1 << e) if need_v4[e] == 0 else 0 for e in range(12))
    return check_tree(tree, 10, need_v4, z_mask0, [], [])

HEADER = """/-
Erdos Problem #21 (|F| = 12, k = 5) — Canonical 1840-Orbit Pairwise Clique-Cover Refutation of |V| = 17, (1, 6, 10)
Part {part_idx:02d} of 10 (Orbits {start_idx}..{end_idx}, Pure-Init Lean 4, zero sorry, zero decide, zero custom axioms)
-/
set_option autoImplicit false

namespace Erdos21V17N4Ten1840OrbitsPart{part_idx:02d}

structure Row12 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool

def zeroR12 : Row12 :=
  ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩

def getR12 (r : Row12) : Nat → Bool
  | 0 => r.b0 | 1 => r.b1 | 2 => r.b2 | 3 => r.b3
  | 4 => r.b4 | 5 => r.b5 | 6 => r.b6 | 7 => r.b7
  | 8 => r.b8 | 9 => r.b9 | 10 => r.b10 | 11 => r.b11
  | _ => false

def setR12 (r : Row12) : Nat → Row12
  | 0 => { r with b0 := true } | 1 => { r with b1 := true }
  | 2 => { r with b2 := true } | 3 => { r with b3 := true }
  | 4 => { r with b4 := true } | 5 => { r with b5 := true }
  | 6 => { r with b6 := true } | 7 => { r with b7 := true }
  | 8 => { r with b8 := true } | 9 => { r with b9 := true }
  | 10 => { r with b10 := true } | 11 => { r with b11 := true }
  | _ => r

def mkQuadR12 (a b c d : Nat) : Row12 :=
  setR12 (setR12 (setR12 (setR12 zeroR12 a) b) c) d

def andR12 (x y : Row12) : Row12 :=
  ⟨x.b0 && y.b0, x.b1 && y.b1, x.b2 && y.b2, x.b3 && y.b3,
   x.b4 && y.b4, x.b5 && y.b5, x.b6 && y.b6, x.b7 && y.b7,
   x.b8 && y.b8, x.b9 && y.b9, x.b10 && y.b10, x.b11 && y.b11⟩

def orR12 (x y : Row12) : Row12 :=
  ⟨x.b0 || y.b0, x.b1 || y.b1, x.b2 || y.b2, x.b3 || y.b3,
   x.b4 || y.b4, x.b5 || y.b5, x.b6 || y.b6, x.b7 || y.b7,
   x.b8 || y.b8, x.b9 || y.b9, x.b10 || y.b10, x.b11 || y.b11⟩

def isZeroR12 (x : Row12) : Bool :=
  !(x.b0 || x.b1 || x.b2 || x.b3 || x.b4 || x.b5 || x.b6 || x.b7 || x.b8 || x.b9 || x.b10 || x.b11)

def isAllOnesR12 (x : Row12) : Bool :=
  x.b0 && x.b1 && x.b2 && x.b3 && x.b4 && x.b5 && x.b6 && x.b7 && x.b8 && x.b9 && x.b10 && x.b11

def eqR12 (x y : Row12) : Bool :=
  Bool.beq x.b0 y.b0 && Bool.beq x.b1 y.b1 && Bool.beq x.b2 y.b2 && Bool.beq x.b3 y.b3 &&
  Bool.beq x.b4 y.b4 && Bool.beq x.b5 y.b5 && Bool.beq x.b6 y.b6 && Bool.beq x.b7 y.b7 &&
  Bool.beq x.b8 y.b8 && Bool.beq x.b9 y.b9 && Bool.beq x.b10 y.b10 && Bool.beq x.b11 y.b11

def hasDualBitR12_10 (x : Row12) : Bool := x.b0 || x.b1

def popR12 (x : Row12) : Nat :=
  (if x.b0 then 1 else 0) + (if x.b1 then 1 else 0) + (if x.b2 then 1 else 0) + (if x.b3 then 1 else 0) +
  (if x.b4 then 1 else 0) + (if x.b5 then 1 else 0) + (if x.b6 then 1 else 0) + (if x.b7 then 1 else 0) +
  (if x.b8 then 1 else 0) + (if x.b9 then 1 else 0) + (if x.b10 then 1 else 0) + (if x.b11 then 1 else 0)

def bit6 (c : Nat) : Nat → Bool
  | 0 => Nat.beq (c % 2) 1
  | 1 => Nat.beq ((c / 2) % 2) 1
  | 2 => Nat.beq ((c / 4) % 2) 1
  | 3 => Nat.beq ((c / 8) % 2) 1
  | 4 => Nat.beq ((c / 16) % 2) 1
  | 5 => Nat.beq ((c / 32) % 2) 1
  | _ => false

def pop6 (c : Nat) : Nat :=
  (if bit6 c 0 then 1 else 0) + (if bit6 c 1 then 1 else 0) + (if bit6 c 2 then 1 else 0) +
  (if bit6 c 3 then 1 else 0) + (if bit6 c 4 then 1 else 0) + (if bit6 c 5 then 1 else 0)

def interPop6 (c1 c2 : Nat) : Nat :=
  (if bit6 c1 0 && bit6 c2 0 then 1 else 0) +
  (if bit6 c1 1 && bit6 c2 1 then 1 else 0) +
  (if bit6 c1 2 && bit6 c2 2 then 1 else 0) +
  (if bit6 c1 3 && bit6 c2 3 then 1 else 0) +
  (if bit6 c1 4 && bit6 c2 4 then 1 else 0) +
  (if bit6 c1 5 && bit6 c2 5 then 1 else 0)

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthNat xs k

def nthR12 : List Row12 → Nat → Row12
  | [], _ => zeroR12
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthR12 xs k

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def allList {α : Type} : List α → (α → Bool) → Bool
  | [], _ => true
  | x :: xs, p => if p x then allList xs p else false

def anyList {α : Type} : List α → (α → Bool) → Bool
  | [], _ => false
  | x :: xs, p => if p x then true else anyList xs p

def filterList {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: filterList p xs else filterList p xs

def memR12 (x : Row12) : List Row12 → Bool
  | [] => false
  | y :: ys => if eqR12 x y then true else memR12 x ys

def dedupR12 : List Row12 → List Row12
  | [] => []
  | x :: xs =>
      let rest := dedupR12 xs
      if memR12 x rest then rest else x :: rest

def minNat (a b : Nat) : Nat := if Nat.ble a b then a else b
def maxNat (a b : Nat) : Nat := if Nat.ble a b then b else a

def range6 : List Nat := [0, 1, 2, 3, 4, 5]
def range7 : List Nat := [0, 1, 2, 3, 4, 5, 6]
def range12 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

def pairsUpTo : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (xs.map (fun y => (x, y))) ++ pairsUpTo xs

def triplesUpTo : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | x :: xs => ((pairsUpTo xs).map (fun p => (x, p.1, p.2))) ++ triplesUpTo xs

def isDualSibling10 (a b : Nat) : Bool :=
  (Nat.beq a 0 && Nat.beq b 1) || (Nat.beq a 1 && Nat.beq b 0)

def buildRowR12Aux (u : Nat) : List Nat → Nat → Row12 → Row12
  | [], _, acc => acc
  | c :: cs, j, acc => buildRowR12Aux u cs (j + 1) (if bit6 c u then setR12 acc j else acc)

def buildRowR12 (cm3 : List Nat) (u : Nat) : Row12 :=
  buildRowR12Aux u cm3 0 zeroR12

def buildMaskFromPred (p : Nat → Bool) : Row12 :=
  ⟨p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7, p 8, p 9, p 10, p 11⟩

inductive RefTree where
  | deadCol (e : Nat) : RefTree
  | deadReq (a b : Nat) : RefTree
  | branch (a b c d : Nat) (ifPicked : RefTree) (ifSkipped : RefTree) : RefTree

def isReqPair10 (cm3 : List Nat) (a b : Nat) : Bool :=
  Nat.ble (a + 1) b && Nat.ble (b + 1) 12 &&
  Bool.not (isDualSibling10 a b) &&
  Nat.beq (interPop6 (nthNat cm3 a) (nthNat cm3 b)) 0

def compatR12 (allow2Mask fixed7 pairFGe5 : List Row12) (m1 m2 : Row12) : Bool :=
  let inter := andR12 m1 m2
  if isZeroR12 inter then false
  else
    let pi := popR12 inter
    if Bool.not (Nat.ble pi 3) then false
    else if hasDualBitR12_10 inter && Bool.not (Nat.ble pi 2) then false
    else
      let shareOk :=
        if Nat.ble 2 pi then
          allList range12 (fun a =>
            if getR12 inter a then
              Nat.beq (popR12 (andR12 inter (nthR12 allow2Mask a))) (pi - 1)
            else true)
        else true
      if Bool.not shareOk then false
      else
        let uij := orR12 m1 m2
        allList fixed7 (fun fr => Nat.ble (popR12 (orR12 uij fr)) 9) &&
        allList pairFGe5 (fun pf => Bool.not (isAllOnesR12 (orR12 uij pf)))

def validCandR12 (allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped : List Row12)
    (m : Row12) : Bool :=
  Bool.not (memR12 m skipped) &&
  allList picked (fun p => Bool.not (isZeroR12 (andR12 p m))) &&
  allList pairFGe6 (fun pf => Nat.ble (popR12 (orR12 m pf)) 9) &&
  allList tripFGe8 (fun tf => Bool.not (isAllOnesR12 (orR12 m tf))) &&
  allList picked (fun p => compatR12 allow2Mask fixed7 pairFGe5 p m)

def noValidPairCD (posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped : List Row12)
    (a b : Nat) : List Nat → Bool
  | [] => true
  | c :: cs =>
      let pc := nthR12 posMask c
      let okC := allList cs (fun d =>
        if getR12 pc d then
          Bool.not (validCandR12 allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped
            (mkQuadR12 a b c d))
        else true)
      okC && noValidPairCD posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped a b cs

def countValidTriplesE_C (allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped : List Row12)
    (e a b : Nat) (pab : Row12) : List Nat → Nat
  | [] => 0
  | c :: cs =>
      let here :=
        if getR12 pab c &&
           validCandR12 allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped (mkQuadR12 e a b c)
        then 1 else 0
      here + countValidTriplesE_C allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped e a b pab cs

def countValidTriplesE_B (posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped : List Row12)
    (e a : Nat) (pa : Row12) : List Nat → Nat
  | [] => 0
  | b :: bs =>
      let sub :=
        if getR12 pa b then
          countValidTriplesE_C allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped e a b
            (andR12 pa (nthR12 posMask b)) bs
        else 0
      sub + countValidTriplesE_B posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped e a pa bs

def countValidTriplesE (posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped : List Row12)
    (e : Nat) : List Nat → Nat
  | [] => 0
  | a :: as_ =>
      countValidTriplesE_B posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped
        e a (nthR12 posMask a) as_ +
      countValidTriplesE posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped e as_

def decRemColsR12Aux (m : Row12) : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, e => (if getR12 m e then r - 1 else r) :: decRemColsR12Aux m rs (e + 1)

def updateZMaskGo : List Nat → Nat → Row12 → Row12
  | [], _, acc => acc
  | r :: rs, e, acc => updateZMaskGo rs (e + 1) (if Nat.beq r 0 then setR12 acc e else acc)

def checkRefTreeR12 (cm3 : List Nat)
    (posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 : List Row12) :
    RefTree → Nat → List Nat → Row12 → List Row12 → List Row12 → Bool
  | .deadReq a b => fun _ _ zMask picked skipped =>
      if Bool.not (isReqPair10 cm3 a b &&
                   Bool.not (anyList picked (fun p => getR12 p a && getR12 p b))) then false
      else if getR12 zMask a || getR12 zMask b || Bool.not (getR12 (nthR12 posMask a) b) then
        true
      else
        let pab := andR12 (nthR12 posMask a) (nthR12 posMask b)
        let candsCD := filterList (fun c =>
          Bool.not (Nat.beq c a || Nat.beq c b || getR12 zMask c) && getR12 pab c) range12
        noValidPairCD posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped a b candsCD
  | .deadCol e => fun _ remCols zMask picked skipped =>
      let rc := nthNat remCols e
      if Bool.not (Nat.ble (e + 1) 12 && Nat.ble 1 rc) then false
      else if getR12 zMask e then true
      else
        let pe := nthR12 posMask e
        let candsABC := filterList (fun c =>
          Bool.not (Nat.beq c e || getR12 zMask c) && getR12 pe c) range12
        Nat.ble (countValidTriplesE posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8
          picked skipped e candsABC + 1) rc
  | .branch a b c d ifPicked ifSkipped => fun remDepth remCols zMask picked skipped =>
      match remDepth with
      | 0 => false
      | d' + 1 =>
          if Bool.not (Nat.ble (a + 1) b && Nat.ble (b + 1) c && Nat.ble (c + 1) d && Nat.ble (d + 1) 12) then
            false
          else
            let pa := nthR12 posMask a
            let pb := nthR12 posMask b
            let pc := nthR12 posMask c
            if Bool.not (
              Bool.not (getR12 zMask a || getR12 zMask b || getR12 zMask c || getR12 zMask d) &&
              getR12 pa b && getR12 pa c && getR12 pa d &&
              getR12 pb c && getR12 pb d && getR12 pc d &&
              Nat.ble 1 (nthNat remCols a) && Nat.ble 1 (nthNat remCols b) &&
              Nat.ble 1 (nthNat remCols c) && Nat.ble 1 (nthNat remCols d)) then false
            else
              let m := mkQuadR12 a b c d
              if Bool.not (validCandR12 allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8 picked skipped m) then
                false
              else
                let remCols' := decRemColsR12Aux m remCols 0
                let zMask' := updateZMaskGo remCols' 0 zMask
                let skipped' := m :: skipped
                checkRefTreeR12 cm3 posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8
                  ifPicked d' remCols' zMask' (m :: picked) skipped' &&
                checkRefTreeR12 cm3 posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8
                  ifSkipped (d' + 1) remCols zMask picked skipped'

def checkOrbitEntry10 (entry : List Nat × RefTree) : Bool :=
  let cm3 := entry.1
  let tree := entry.2
  if Bool.not (
    Nat.beq cm3.length 12 &&
    allList cm3 (fun c => Nat.ble c 63) &&
    Nat.beq (sumNat (cm3.map pop6)) 18 &&
    Nat.beq (interPop6 (nthNat cm3 0) (nthNat cm3 1)) 0) then false
  else
    let needV4 := range12.map (fun e =>
      5 - (if Nat.ble (e + 1) 2 then 1 else 0) - pop6 (nthNat cm3 e))
    let fixed7 := [setR12 (setR12 zeroR12 0) 1] ++
      range6.map (fun r => buildRowR12 cm3 r)
    if Bool.not (
      allList range6 (fun r => Nat.beq (popR12 (nthR12 fixed7 (r + 1))) 3) &&
      allList range12 (fun e =>
        Nat.ble ((if Nat.ble (e + 1) 2 then 1 else 0) + pop6 (nthNat cm3 e)) 5)) then false
    else
      let exV3 := range12.map (fun a =>
        let ca := nthNat cm3 a
        sumNat (range12.map (fun b =>
          if Nat.beq b a || isDualSibling10 a b then 0
          else interPop6 ca (nthNat cm3 b) - 1)))
      let remEx0 := range12.map (fun a =>
        (nthNat needV4 a - (if Nat.ble (a + 1) 2 then 1 else 0) - 1) - nthNat exV3 a)
      let maxIv4Fn (a b : Nat) : Nat :=
        if Nat.beq a b || isDualSibling10 a b then 0
        else
          let c3 := interPop6 (nthNat cm3 a) (nthNat cm3 b)
          let minIv := if Nat.beq c3 0 then 1 else 0
          if (Nat.ble (a + 1) 2 || Nat.ble (b + 1) 2) && Nat.ble 1 c3 then 0
          else
            minNat (nthNat needV4 a)
              (minNat (nthNat needV4 b)
                (minIv + minNat (nthNat remEx0 a) (minNat (nthNat remEx0 b) (4 - maxNat 1 c3))))
      let posMask := range12.map (fun a => buildMaskFromPred (fun b => Nat.ble 1 (maxIv4Fn a b)))
      let allow2Mask := range12.map (fun a => buildMaskFromPred (fun b => Nat.ble 2 (maxIv4Fn a b)))
      let pairAll := dedupR12 ((pairsUpTo range7).map (fun p =>
        orR12 (nthR12 fixed7 p.1) (nthR12 fixed7 p.2)))
      let pairFGe6 := filterList (fun pf => Nat.ble 6 (popR12 pf)) pairAll
      let pairFGe5 := filterList (fun pf => Nat.ble 5 (popR12 pf)) pairAll
      let tripAll := dedupR12 ((triplesUpTo range7).map (fun t =>
        orR12 (orR12 (nthR12 fixed7 t.1) (nthR12 fixed7 t.2.1)) (nthR12 fixed7 t.2.2)))
      let tripFGe8 := filterList (fun tf => Nat.ble 8 (popR12 tf)) tripAll
      let zMask0 := buildMaskFromPred (fun e => Nat.beq (nthNat needV4 e) 0)
      checkRefTreeR12 cm3 posMask allow2Mask fixed7 pairFGe6 pairFGe5 tripFGe8
        tree 10 needV4 zMask0 [] []

"""


def count_nodes(t, acc):
    if t[0] == "deadCol":
        acc["deadcol"] += 1
    elif t[0] == "deadReq":
        acc["deadreq"] += 1
    else:
        acc["branch"] += 1
        count_nodes(t[5], acc)
        count_nodes(t[6], acc)


def fmt_tree(t):
    if t[0] == "deadCol":
        return f".deadCol {t[1]}"
    if t[0] == "deadReq":
        return f".deadReq {t[1]} {t[2]}"
    return f".branch {t[1]} {t[2]} {t[3]} {t[4]} ({fmt_tree(t[5])}) ({fmt_tree(t[6])})"


def build_and_verify_all():
    orbits = run_v3_orbits_17_1_6_10()
    entries = []
    acc = {"branch": 0, "deadcol": 0, "deadreq": 0}
    for cm3 in orbits:
        tr = build_reftree_17_1_6_10(cm3)
        count_nodes(tr, acc)
        s = fmt_tree(tr)
        if not check_orbit_entry_10(list(cm3), s):
            raise AssertionError(f"Lean semantic check failed for orbit {cm3}")
        entries.append((list(cm3), s))
    return entries, acc


def emit_lean_parts(entries, out_dir: pathlib.Path, max_part_chars: int = 80000):
    out_dir.mkdir(parents=True, exist_ok=True)
    parts = []
    cur = []
    cur_len = 0
    for idx, (cm3, tr) in enumerate(entries):
        item_len = len(str(cm3)) + len(tr) + 12
        if cur and cur_len + item_len > max_part_chars and len(parts) < 9:
            parts.append(cur)
            cur = []
            cur_len = 0
        cur.append((idx, cm3, tr))
        cur_len += item_len
    if cur:
        parts.append(cur)

    written = []
    for p_i, p_items in enumerate(parts, 1):
        s_idx = p_items[0][0]
        e_idx = p_items[-1][0]
        lines = [
            HEADER.replace("{part_idx:02d}", f"{p_i:02d}")
            .replace("{start_idx}", str(s_idx))
            .replace("{end_idx}", str(e_idx))
        ]
        lines.append(f"def orbitsPart{p_i:02d} : List (List Nat × RefTree) :=")
        lines.append("  [")
        for k, (_, cm3, tr) in enumerate(p_items):
            comma = "," if k + 1 < len(p_items) else ""
            lines.append(f"    ({cm3}, {tr}){comma}")
        lines.append("  ]\n")
        lines.append(f"theorem orbitsPart{p_i:02d}_len : orbitsPart{p_i:02d}.length = {len(p_items)} := rfl\n")
        lines.append(f"theorem orbitsPart{p_i:02d}_refuted : allList orbitsPart{p_i:02d} checkOrbitEntry10 = true := rfl\n")
        lines.append(f"#print axioms orbitsPart{p_i:02d}_len")
        lines.append(f"#print axioms orbitsPart{p_i:02d}_refuted\n")
        lines.append(f"end Erdos21V17N4Ten1840OrbitsPart{p_i:02d}\n")
        fname = out_dir / f"Erdos21V17N4Ten1840OrbitsPart{p_i:02d}Soundness.lean"
        content = "\n".join(lines)
        fname.write_text(content, encoding="utf-8")
        sha = hashlib.sha256(content.encode("utf-8")).hexdigest()
        written.append((fname, len(p_items), len(content), sha))
    return written


def main():
    parser = argparse.ArgumentParser(description="Erdos #21 (17, 1, 6, 10) 1840-orbit RefTree certifier")
    parser.add_argument("--emit-lean-dir", type=pathlib.Path, default=None, help="Directory to write 10 Lean part files")
    parser.add_argument("--json-out", type=pathlib.Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()

    entries, acc = build_and_verify_all()
    print(f"Verified {len(entries)}/1840 canonical V3 orbits (branch={acc['branch']}, deadcol={acc['deadcol']}, deadreq={acc['deadreq']})")
    if args.json_out is not None:
        args.json_out.write_text(json.dumps(entries), encoding="utf-8")
        print(f"Saved JSON: {args.json_out}")
    if args.emit_lean_dir is not None:
        written = emit_lean_parts(entries, args.emit_lean_dir)
        for fname, cnt, nbytes, sha in written:
            print(f"  {fname.name}: {cnt} orbits, {nbytes} bytes, sha256={sha}")


if __name__ == "__main__":
    main()
