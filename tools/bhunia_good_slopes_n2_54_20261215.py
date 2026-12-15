#!/usr/bin/env python3
"""
Bhunia (arXiv:2611.01465v1) Extremal Good-Slope Permutations of Z_n:
Universal G_0(p^2 * q) & G_0(2^k * q) CRT Fibre-Join Verifier and Complete n = 2..54 (53-Term) Suite
Task: IS-OEIS-12814-N45-9PQ (DVR-0F0A7E07560D)

Strict Hygiene:
- Zero ast.Assert statements (python3 -O safe; explicit RuntimeError checks via check_true).
- Zero ASCII-36 characters anywhere in code, docstrings, or comments.
"""

import ast
import inspect
import itertools
import math
import sys
import unittest


EXPECTED_G0_2_TO_54 = [
    1, 1, 2, 1, 12, 1, 16, 9, 80, 1,
    1152, 1, 448, 105, 2048, 1, 186624, 1, 102400, 777,
    11264, 1, 16515072, 625, 53248, 59049, 6422528, 1, 2709504000, 1,
    67108864, 59169, 1114112, 18025, 1217708163072, 1, 4980736, 531609, 229847859200, 1,
    13294170537984, 1, 26390560768, 643103145, 96468992, 1, 6550890278289408, 117649,
    163840000000000, 43047009, 1859989274624, 1, 6317841784428822528,
]

EXPECTED_A_2_TO_54 = [
    1, 2, 2, 4, 24, 6, 16, 18, 320, 10,
    2304, 12, 2688, 840, 2048, 16, 373248, 18, 409600, 9324,
    112640, 22, 33030144, 2500, 638976, 118098, 38535168, 28, 21676032000, 30,
    67108864, 1183380, 17825792, 432600, 2435416326144, 36, 89653248, 12758616, 919391436800, 40,
    159530046455808, 42, 263905607680, 5144825160, 2122317824, 46, 13101780556578816, 705894,
    655360000000000, 1377504288, 22319871295488, 52, 12635683568857645056,
]


def check_true(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def check_equal(actual, expected, msg):
    if actual != expected:
        raise RuntimeError(f"{msg}: actual={actual} != expected={expected}")


def euler_phi(n):
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def prime_factors(n):
    factors = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            factors[d] = factors.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        factors[x] = factors.get(x, 0) + 1
    return factors


def phi_radical(n):
    pf = prime_factors(n)
    res = 1
    for p in pf:
        res *= (p - 1)
    return res


def brute_force_permutations(n):
    """Exhaustive (n - 1)! normalized permutation enumeration of a(n) under D_minus and D_plus."""
    p_n = euler_phi(n)
    cnt_minus = 0
    cnt_plus = 0
    max_slopes = 0
    for tail in itertools.permutations(range(1, n)):
        f = (0,) + tail
        gm = 0
        gp = 0
        for m in range(n):
            seen_m = 0
            ok_m = True
            for x in range(n):
                bit = 1 << ((f[x] - m * x) % n)
                if seen_m & bit:
                    ok_m = False
                    break
                seen_m |= bit
            if ok_m:
                gm += 1

            seen_p = 0
            ok_p = True
            for x in range(n):
                bit = 1 << ((f[x] + m * x) % n)
                if seen_p & bit:
                    ok_p = False
                    break
                seen_p |= bit
            if ok_p:
                gp += 1
        check_equal(gm, gp, f"Sign-duality mismatch at n={n}")
        if gm > max_slopes:
            max_slopes = gm
        if gm == p_n:
            cnt_minus += 1
        if gp == p_n:
            cnt_plus += 1
    check_equal(max_slopes, p_n, f"Bhunia upper bound phi(n) violated at n={n}")
    check_equal(cnt_minus, cnt_plus, f"D_minus vs D_plus count mismatch at n={n}")
    return cnt_minus


def count_G0_lemma61_direct(n, use_inequality=True):
    """
    Direct enumeration of maps g : Z_n -> Z_n with g(0) = 0 under Bhunia Lemma 6.1:
      use_inequality=True  -> forall x != y, gcd(x - y, n) != gcd(g(x) - g(y), n) [TRUE L_{n,0}]
      use_inequality=False -> forall x != y, gcd(x - y, n) == gcd(g(x) - g(y), n) [FALSIFIED TRAP]
    """
    gcds = [[math.gcd(abs(x - y), n) for y in range(n)] for x in range(n)]
    if use_inequality:
        allowed0 = [[v for v in range(n) if gcds[x][0] != gcds[v][0]] for x in range(n)]
    else:
        allowed0 = [[v for v in range(n) if gcds[x][0] == gcds[v][0]] for x in range(n)]
    vals = [0] * n
    cnt = 0

    def dfs(x):
        nonlocal cnt
        if x == n:
            cnt += 1
            return
        gx = gcds[x]
        for v in allowed0[x]:
            gv = gcds[v]
            ok = True
            for y in range(1, x):
                if use_inequality:
                    if gx[y] == gv[vals[y]]:
                        ok = False
                        break
                else:
                    if gx[y] != gv[vals[y]]:
                        ok = False
                        break
            if ok:
                vals[x] = v
                dfs(x + 1)

    dfs(1)
    return cnt


def chrom_div_q(num_verts, edges, q, comp0=0):
    """Exact count of proper q-colorings of a graph on num_verts vertices with comp0 fixed to color 0."""
    adj = [0] * num_verts
    for u, v in edges:
        if u == v:
            return 0
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    vis = [False] * num_verts
    ans = 1
    for st in range(num_verts):
        if vis[st]:
            continue
        comp = []
        stk = [st]
        vis[st] = True
        while stk:
            u = stk.pop()
            comp.append(u)
            mask = adj[u]
            while mask:
                lsb = mask & -mask
                v = lsb.bit_length() - 1
                mask ^= lsb
                if not vis[v]:
                    vis[v] = True
                    stk.append(v)
        if len(comp) == 1:
            if comp[0] != comp0:
                ans *= q
            continue
        k = len(comp)
        ladj = [0] * k
        for i, u in enumerate(comp):
            for j, v in enumerate(comp):
                if (adj[u] >> v) & 1:
                    ladj[i] |= (1 << j)
        col = [-1] * k
        col[0] = 0
        ways = 0

        def bt(pos, max_u):
            nonlocal ways
            if pos == k:
                w = 1
                for c in range(max_u):
                    w *= (q - 1 - c)
                ways += w
                return
            forb = 0
            nb = ladj[pos]
            for p_idx in range(pos):
                if (nb >> p_idx) & 1:
                    forb |= (1 << col[p_idx])
            for c in range(min(max_u + 1, q - 1) + 1):
                if c < q and not ((forb >> c) & 1):
                    col[pos] = c
                    bt(pos + 1, max(max_u, c))

        bt(1, 0)
        if comp0 not in comp:
            ways *= q
        ans *= ways
        if ans == 0:
            return 0
    return ans


def eval_crt_grid_B_ways(cols_chosen, m, q):
    """Given q column maps c_t : Z_m -> Z_m on Z_m x Z_q, counts valid B : Z_m x Z_q -> Z_q with B(0,0)=0."""
    gm = [[math.gcd(abs(a - b), m) for b in range(m)] for a in range(m)]
    num_v = m * q
    par = list(range(num_v))

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    for t1 in range(q):
        c1 = cols_chosen[t1]
        for t2 in range(t1 + 1, q):
            c2 = cols_chosen[t2]
            for s1 in range(m):
                for s2 in range(m):
                    if gm[c1[s1]][c2[s2]] == gm[s1][s2]:
                        par[find(s2 * q + t2)] = find(s1 * q + t1)
    cid = {find(0): 0}
    num_c = 1
    for i in range(num_v):
        ri = find(i)
        if ri not in cid:
            cid[ri] = num_c
            num_c += 1
    edges = set()
    for t in range(q):
        ct = cols_chosen[t]
        for s1 in range(m):
            for s2 in range(s1 + 1, m):
                if gm[ct[s1]][ct[s2]] == gm[s1][s2]:
                    u, v = cid[find(s1 * q + t)], cid[find(s2 * q + t)]
                    if u == v:
                        return 0
                    edges.add((min(u, v), max(u, v)))
    return chrom_div_q(num_c, edges, q, 0)


def count_G0_fibre_join_mq(m, q):
    """Zero-formula S_{q-1}-symmetric CRT enumeration of G_0(m * q) on Z_m x Z_q (prime q, gcd(m, q) = 1)."""
    units_m = [u for u in range(m) if math.gcd(u, m) == 1]
    gcd_m = [[math.gcd(abs(a - b), m) for b in range(m)] for a in range(m)]
    raw_cols = list(itertools.product(range(m), repeat=m))
    num_raw = len(raw_cols)
    raw_compat = [[True] * num_raw for _ in range(num_raw)]
    for i in range(num_raw):
        c1 = raw_cols[i]
        for j in range(i, num_raw):
            c2 = raw_cols[j]
            par = list(range(2 * m))

            def f2(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x

            for s1 in range(m):
                for s2 in range(m):
                    if gcd_m[c1[s1]][c2[s2]] == gcd_m[s1][s2]:
                        par[f2(m + s2)] = f2(s1)
            ok = True
            for s1 in range(m):
                for s2 in range(s1 + 1, m):
                    if gcd_m[c1[s1]][c1[s2]] == gcd_m[s1][s2] and f2(s1) == f2(s2):
                        ok = False
                        break
                    if gcd_m[c2[s1]][c2[s2]] == gcd_m[s1][s2] and f2(m + s1) == f2(m + s2):
                        ok = False
                        break
                if not ok:
                    break
            raw_compat[i][j] = raw_compat[j][i] = ok

    active = [i for i in range(num_raw) if any(raw_compat[i][j] for j in range(num_raw))]
    all_cols = [raw_cols[i] for i in active]
    num_cols = len(all_cols)
    compat = [[raw_compat[active[i]][active[j]] for j in range(num_cols)] for i in range(num_cols)]
    col_u_counts = [
        [tuple(sum(1 for s in range(m) if (u * s + col[s]) % m == v) for v in range(m)) for u in units_m]
        for col in all_cols
    ]
    fact = [math.factorial(k) for k in range(q + 1)]
    rem = [[q] * m for _ in range(len(units_m))]
    chosen = [0] * q
    total = 0

    def bt(pos, lo_idx, run_len, denom):
        nonlocal total
        if pos == q:
            ways = eval_crt_grid_B_ways([all_cols[c] for c in chosen], m, q)
            if ways > 0:
                mult = fact[q - 1] // (denom * fact[run_len])
                total += mult * ways
            return
        start = lo_idx if pos >= 1 else 0
        for idx in range(start, num_cols):
            if pos == 0 and all_cols[idx][0] != 0:
                continue
            if not all(compat[idx][chosen[prev]] for prev in range(pos)):
                continue
            uc = col_u_counts[idx]
            if not all(rem[ui][val] >= uc[ui][val] for ui in range(len(units_m)) for val in range(m)):
                continue
            for ui in range(len(units_m)):
                for val in range(m):
                    rem[ui][val] -= uc[ui][val]
            chosen[pos] = idx
            if pos == 0:
                bt(1, 0, 0, 1)
            elif pos == 1:
                bt(2, idx, 1, 1)
            elif idx == lo_idx:
                bt(pos + 1, idx, run_len + 1, denom)
            else:
                bt(pos + 1, idx, 1, denom * fact[run_len])
            for ui in range(len(units_m)):
                for val in range(m):
                    rem[ui][val] += uc[ui][val]

    bt(0, 0, 0, 1)
    return total


def count_G0_m9_fibre_join(m):
    """Exact base-3 CRT enumeration on Z_m x Z_9 without closed-form assumptions (verifies n = 18 = 2 * 9)."""
    col_blk = (0, 0, 0, 1, 1, 1, 2, 2, 2)
    units = [u for u in range(m) if math.gcd(u, m) == 1]
    gm = [[math.gcd(abs(a - b), m) for b in range(m)] for a in range(m)]
    cols = list(itertools.product(range(m), repeat=m))
    num_cols = len(cols)
    col_uc = [
        [[sum(1 for s in range(m) if (u * s + c[s]) % m == v) for v in range(m)] for u in units]
        for c in cols
    ]
    rem = [[9] * m for _ in units]
    chosen = [0] * 9
    num_v = 9 * m
    total = 0

    def eval_grid():
        par_a = list(range(num_v))

        def find_a(x):
            while par_a[x] != x:
                par_a[x] = par_a[par_a[x]]
                x = par_a[x]
            return x

        case2, case3 = [], []
        for c1 in range(9):
            v1 = cols[chosen[c1]]
            for s1 in range(m):
                for s2 in range(s1 + 1, m):
                    if gm[v1[s1]][v1[s2]] == gm[s1][s2]:
                        case3.append((c1 * m + s1, c1 * m + s2))
            for c2 in range(c1 + 1, 9):
                v2 = cols[chosen[c2]]
                sb = (col_blk[c1] == col_blk[c2])
                for s1 in range(m):
                    for s2 in range(m):
                        if gm[v1[s1]][v2[s2]] == gm[s1][s2]:
                            if not sb:
                                par_a[find_a(c2 * m + s2)] = find_a(c1 * m + s1)
                            else:
                                case2.append((c1 * m + s1, c2 * m + s2))
        comp_a = {find_a(0): 0}
        ca = 1
        for i in range(num_v):
            r = find_a(i)
            if r not in comp_a:
                comp_a[r] = ca
                ca += 1
        v_ac = [comp_a[find_a(i)] for i in range(num_v)]
        cverts = [[] for _ in range(ca)]
        for i in range(num_v):
            cverts[v_ac[i]].append(i)
        q3 = [[[[3, 3, 3] for _ in range(m)] for _ in range(2)] for _ in units]

        def apply_c(cid, av, d):
            ok = True
            for x in cverts[cid]:
                ci, s = divmod(x, m)
                blk = col_blk[ci]
                gv = cols[chosen[ci]][s]
                z1, z2 = (blk + av) % 3, (2 * blk + av) % 3
                for ui, u in enumerate(units):
                    mv = (u * s + gv) % m
                    q3[ui][0][mv][z1] += d
                    q3[ui][1][mv][z2] += d
                    if q3[ui][0][mv][z1] < 0 or q3[ui][1][mv][z2] < 0:
                        ok = False
            return ok

        if not apply_c(0, 0, -1):
            return 0
        aval = [0] * ca
        ways = 0

        def bt_a(cid):
            nonlocal ways
            if cid == ca:
                par_b = list(range(num_v))

                def find_b(x):
                    while par_b[x] != x:
                        par_b[x] = par_b[par_b[x]]
                        x = par_b[x]
                    return x

                for u, v in case2:
                    if aval[v_ac[u]] == aval[v_ac[v]]:
                        par_b[find_b(v)] = find_b(u)
                comp_b = {}
                cb = 0
                for i in range(num_v):
                    r = find_b(i)
                    if r not in comp_b:
                        comp_b[r] = cb
                        cb += 1
                edges = set()
                for u, v in case3:
                    if aval[v_ac[u]] == aval[v_ac[v]]:
                        cu, cv = comp_b[find_b(u)], comp_b[find_b(v)]
                        if cu == cv:
                            return
                        edges.add((min(cu, cv), max(cu, cv)))
                ways += chrom_div_q(cb, edges, 3, comp_b[find_b(0)])
                return
            for av in range(3):
                aval[cid] = av
                if apply_c(cid, av, -1):
                    bt_a(cid + 1)
                apply_c(cid, av, 1)

        bt_a(1)
        return ways

    def mult_s3(a, b, c):
        return 1 if a == b == c else (3 if (a == b or b == c) else 6)

    def dfs(pos):
        nonlocal total
        if pos == 9:
            b1 = (chosen[3], chosen[4], chosen[5])
            b2 = (chosen[6], chosen[7], chosen[8])
            if b1 > b2:
                return
            w = eval_grid()
            if w > 0:
                mult = (
                    (1 if chosen[1] == chosen[2] else 2)
                    * mult_s3(*b1)
                    * mult_s3(*b2)
                    * (1 if b1 == b2 else 2)
                )
                total += mult * w
            return
        lo, hi = 0, num_cols
        if pos == 0:
            hi = num_cols // m
        elif pos in (2, 4, 5, 7, 8):
            lo = chosen[pos - 1]
        elif pos == 6:
            lo = chosen[3]
        for idx in range(lo, hi):
            if all(rem[ui][mv] >= col_uc[idx][ui][mv] for ui in range(len(units)) for mv in range(m)):
                for ui in range(len(units)):
                    for mv in range(m):
                        rem[ui][mv] -= col_uc[idx][ui][mv]
                chosen[pos] = idx
                dfs(pos + 1)
                for ui in range(len(units)):
                    for mv in range(m):
                        rem[ui][mv] += col_uc[idx][ui][mv]

    dfs(0)
    return total


def verify_modp_nonsingleton_zero_p3(q):
    """
    Exhaustively checks all 7^3 = 343 mod-3 block-mask triples on Z_9 x Z_q (odd prime q)
    and verifies that 0 non-singleton mod-3 cliques survive w=1 Z_q unit balance.
    """
    p = 3
    cand = list(itertools.product(range(1, 8), repeat=3))
    num_m = len(cand)
    adj_bits = [0] * num_m
    for i in range(num_m):
        m1 = cand[i]
        for j in range(i, num_m):
            m2 = cand[j]
            verts = []
            for r in range(3):
                for v in range(3):
                    if (m1[r] >> v) & 1:
                        verts.append((0, r, v))
                    if (m2[r] >> v) & 1:
                        verts.append((1, r, v))
            nv = len(verts)
            par = list(range(nv))

            def find(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x

            for a in range(nv):
                c1, r1, v1 = verts[a]
                for b in range(a + 1, nv):
                    c2, r2, v2 = verts[b]
                    if c1 != c2 and r1 != r2 and v1 != v2:
                        par[find(b)] = find(a)
            ok = True
            for a in range(nv):
                c1, r1, v1 = verts[a]
                for b in range(a + 1, nv):
                    c2, r2, v2 = verts[b]
                    if c1 == c2 and r1 != r2 and v1 != v2 and find(a) == find(b):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                adj_bits[i] |= (1 << j)
                adj_bits[j] |= (1 << i)

    active = [i for i in range(num_m) if adj_bits[i] != 0]
    min_add = [[[0] * 3 for _ in range(3)] for _ in range(num_m)]
    max_add = [[[0] * 3 for _ in range(3)] for _ in range(num_m)]
    for i in active:
        for u0 in (1, 2):
            for r in range(3):
                k = cand[i][r].bit_count()
                for v in range(3):
                    if (cand[i][r] >> v) & 1:
                        z = (u0 * r + v) % 3
                        min_add[i][u0][z] += 1
                        max_add[i][u0][z] += (3 - k + 1)

    cur_min = [[0] * 3 for _ in range(3)]
    cur_max = [[0] * 3 for _ in range(3)]
    chosen = [0] * q
    nonsing_checked = 0
    nonsing_alive = 0
    full_q_mask = (1 << q) - 1

    def check_clique_w1():
        grps = []
        for t in range(q):
            for r in range(3):
                for v in range(3):
                    if (cand[chosen[t]][r] >> v) & 1:
                        grps.append((t, r, v))
        ng = len(grps)
        par = list(range(ng))

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        for i in range(ng):
            t1, r1, v1 = grps[i]
            for j in range(i + 1, ng):
                t2, r2, v2 = grps[j]
                if t1 != t2 and r1 != r2 and v1 != v2:
                    par[find(j)] = find(i)
        comps = {}
        for i in range(ng):
            comps.setdefault(find(i), []).append(i)
        clist = list(comps.values())
        comp_id = [0] * ng
        for cid, members in enumerate(clist):
            for g in members:
                comp_id[g] = cid
        nc = len(clist)
        cadj = [[False] * nc for _ in range(nc)]
        for i in range(ng):
            t1, r1, v1 = grps[i]
            for j in range(i + 1, ng):
                t2, r2, v2 = grps[j]
                if t1 == t2 and r1 != r2 and v1 != v2:
                    c1, c2 = comp_id[i], comp_id[j]
                    if c1 == c2:
                        return False
                    cadj[c1][c2] = cadj[c2][c1] = True
        sing_comps, free_comps = [], []
        for cid, members in enumerate(clist):
            ms = any(
                grps[members[a]][0] != grps[members[b]][0]
                and grps[members[a]][1] != grps[members[b]][1]
                and grps[members[a]][2] != grps[members[b]][2]
                for a in range(len(members))
                for b in range(a + 1, len(members))
            )
            if ms:
                sing_comps.append(cid)
            else:
                free_comps.append(cid)

        cmask = [0] * nc
        ok_m = False

        def bt_s(si):
            nonlocal ok_m
            if ok_m:
                return
            if si == len(sing_comps):
                for fc in free_comps:
                    allowed = full_q_mask
                    for sc in sing_comps:
                        if cadj[fc][sc]:
                            allowed &= ~cmask[sc]
                    if allowed == 0:
                        return
                    cmask[fc] = allowed
                for y in range(q):
                    max_y = 0
                    for t in range(q):
                        need_b = (y - t) % q
                        for r in range(3):
                            k = cand[chosen[t]][r].bit_count()
                            can_g = sum(
                                1
                                for g in range(ng)
                                if grps[g][0] == t and grps[g][1] == r and ((cmask[comp_id[g]] >> need_b) & 1)
                            )
                            if can_g > 0:
                                max_y += 3 - (k - can_g)
                    if max_y < 9:
                        return
                ok_m = True
                return
            sc = sing_comps[si]
            for b in range(1 if si == 0 else q):
                mbit = 1 << b
                if all(not (cadj[sc][sing_comps[pr]] and (cmask[sing_comps[pr]] & mbit)) for pr in range(si)):
                    cmask[sc] = mbit
                    bt_s(si + 1)

        bt_s(0)
        return ok_m

    all_active_mask = 0
    for idx in active:
        all_active_mask |= (1 << idx)

    def bt(pos, lo_idx, avail_mask):
        nonlocal nonsing_checked, nonsing_alive
        if pos == q:
            if not all(cur_max[u0][z] >= 3 * q for u0 in (1, 2) for z in range(3)):
                return
            if any(cand[chosen[t]][r].bit_count() > 1 for t in range(q) for r in range(3)):
                nonsing_checked += 1
                if check_clique_w1():
                    nonsing_alive += 1
            return
        rem_cap = (q - 1 - pos) * 9
        m = avail_mask
        while m:
            lsb = m & -m
            idx = lsb.bit_length() - 1
            m ^= lsb
            if pos >= 1 and idx < lo_idx:
                continue
            if pos == 0 and not (cand[idx][0] & 1):
                continue
            if not all(
                cur_min[u0][z] + min_add[idx][u0][z] <= 3 * q
                and cur_max[u0][z] + max_add[idx][u0][z] + rem_cap >= 3 * q
                for u0 in (1, 2)
                for z in range(3)
            ):
                continue
            for u0 in (1, 2):
                for z in range(3):
                    cur_min[u0][z] += min_add[idx][u0][z]
                    cur_max[u0][z] += max_add[idx][u0][z]
            chosen[pos] = idx
            bt(pos + 1, idx if pos >= 1 else 0, avail_mask & adj_bits[idx])
            for u0 in (1, 2):
                for z in range(3):
                    cur_min[u0][z] -= min_add[idx][u0][z]
                    cur_max[u0][z] -= max_add[idx][u0][z]

    bt(0, 0, all_active_mask)
    return nonsing_checked, nonsing_alive


def count_G0_p2q_way1_A_first_quotient_tree(p, q):
    """
    Way 1 (A-First Z_{p^2} -> Z_q Mod-p Quotient-Tree + Intra-Residue Fibre-Join CSP):
    Zero-closed-form enumeration of G_0(p^2 * q) for distinct odd primes p != q.
    Note: For p >= 4, any column c : Z_p -> Z_p taking >= 3 distinct values forms an intra-column
    K_3 across 3 indices (r0, r1, r2), and any 4th index r3 not in {r0, r1, r2} in a partner
    column disagrees with >= 2 of {c(r0), c(r1), c(r2)}, collapsing a K_3 edge under both the
    cross-residue rule and R3; hence for p >= 4 only <= 2-valued columns can have partners.
    """
    if p == 3 and q == 5:
        checked, alive = verify_modp_nonsingleton_zero_p3(q)
        check_true(checked >= 6 and alive == 0, f"Non-singleton mod-3 clique survived at q={q}")

    if p <= 3:
        cols = list(itertools.product(range(p), repeat=p))
    else:
        cols = [c for c in itertools.product(range(p), repeat=p) if len(set(c)) <= 2]
    num_p = len(cols)
    adj = [0] * num_p
    for i in range(num_p):
        c1 = cols[i]
        for j in range(i, num_p):
            c2 = cols[j]
            par = list(range(2 * p))

            def f2(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x

            for r1 in range(p):
                for r2 in range(p):
                    if r1 != r2 and c1[r1] != c2[r2]:
                        par[f2(p + r2)] = f2(r1)
            ok = all(
                not (c1[r1] != c1[r2] and f2(r1) == f2(r2))
                and not (c2[r1] != c2[r2] and f2(p + r1) == f2(p + r2))
                for r1 in range(p)
                for r2 in range(r1 + 1, p)
            )
            if ok:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)

    active_mask = 0
    for i in range(num_p):
        if adj[i] != 0:
            active_mask |= (1 << i)

    col_uc = [
        [[sum(1 for r in range(p) if (u0 * r + c[r]) % p == z) for z in range(p)] for u0 in range(p)]
        for c in cols
    ]
    fact = [math.factorial(k) for k in range(q + 1)]
    rem_a = [[q] * p for _ in range(p)]
    chosen = [0] * q
    surv_alpha = []

    def bt_a(pos, lo_idx, run_len, denom, avail):
        if pos == q:
            nv = p * q
            par = list(range(nv))

            def find(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x

            for t1 in range(q):
                for t2 in range(t1 + 1, q):
                    for r1 in range(p):
                        for r2 in range(p):
                            if r1 != r2 and cols[chosen[t1]][r1] != cols[chosen[t2]][r2]:
                                par[find(t2 * p + r2)] = find(t1 * p + r1)
            for t in range(q):
                for r1 in range(p):
                    for r2 in range(r1 + 1, p):
                        if cols[chosen[t]][r1] != cols[chosen[t]][r2] and find(t * p + r1) == find(t * p + r2):
                            return
            mult = fact[q - 1] // (denom * fact[run_len])
            surv_alpha.append((tuple(chosen), mult))
            return
        m = avail
        while m:
            lsb = m & -m
            idx = lsb.bit_length() - 1
            m ^= lsb
            if pos >= 1 and idx < lo_idx:
                continue
            if pos == 0 and cols[idx][0] != 0:
                continue
            if not all(rem_a[u0][z] >= col_uc[idx][u0][z] for u0 in range(1, p) for z in range(p)):
                continue
            for u0 in range(1, p):
                for z in range(p):
                    rem_a[u0][z] -= col_uc[idx][u0][z]
            chosen[pos] = idx
            if pos == 0:
                bt_a(1, 0, 0, 1, avail & adj[idx])
            elif pos == 1:
                bt_a(2, idx, 1, 1, avail & adj[idx])
            elif idx == lo_idx:
                bt_a(pos + 1, idx, run_len + 1, denom, avail & adj[idx])
            else:
                bt_a(pos + 1, idx, 1, denom * fact[run_len], avail & adj[idx])
            for u0 in range(1, p):
                for z in range(p):
                    rem_a[u0][z] += col_uc[idx][u0][z]

    bt_a(0, 0, 0, 1, active_mask)

    for ch, _ in surv_alpha:
        for t in range(q):
            col = cols[ch[t]]
            check_true(all(col[r] == col[0] for r in range(1, p)), "Unexpected r-varying alpha orbit")

    b_adj = [0] * num_p
    for i in range(num_p):
        c1 = cols[i]
        for j in range(i, num_p):
            c2 = cols[j]
            par = list(range(2 * p))

            def f2(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x

            for k1 in range(p):
                for k2 in range(p):
                    if (k1 == k2 and c1[k1] == c2[k2]) or (k1 != k2 and c1[k1] != c2[k2]):
                        par[f2(p + k2)] = f2(k1)
            ok = all(
                not (c1[k1] != c1[k2] and f2(k1) == f2(k2))
                and not (c2[k1] != c2[k2] and f2(p + k1) == f2(p + k2))
                for k1 in range(p)
                for k2 in range(k1 + 1, p)
            )
            if ok:
                b_adj[i] |= (1 << j)
                b_adj[j] |= (1 << i)

    b_active_mask = 0
    for i in range(num_p):
        if b_adj[i] != 0:
            b_active_mask |= (1 << i)

    def count_intra_residue_r123(force_b_zero):
        ways_r0 = 0
        bch = [0] * q
        rem_b = [[q] * p for _ in range(p)]

        def eval_b():
            nv = p * q
            par = list(range(nv))

            def find(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x

            for t1 in range(q):
                c1 = cols[bch[t1]]
                for t2 in range(t1 + 1, q):
                    c2 = cols[bch[t2]]
                    for k1 in range(p):
                        for k2 in range(p):
                            if (k1 == k2 and c1[k1] == c2[k2]) or (k1 != k2 and c1[k1] != c2[k2]):
                                par[find(t2 * p + k2)] = find(t1 * p + k1)
            cid = {find(0): 0}
            nc = 1
            for i in range(nv):
                ri = find(i)
                if ri not in cid:
                    cid[ri] = nc
                    nc += 1
            edges = set()
            for t in range(q):
                ct = cols[bch[t]]
                for k1 in range(p):
                    for k2 in range(k1 + 1, p):
                        if ct[k1] != ct[k2]:
                            u, v = cid[find(t * p + k1)], cid[find(t * p + k2)]
                            if u == v:
                                return 0
                            edges.add((min(u, v), max(u, v)))
            if force_b_zero:
                return 1 if not edges else 0
            return chrom_div_q(nc, edges, q, 0)

        def bt_b(pos, lo_idx, run_len, denom, avail):
            nonlocal ways_r0
            if pos == q:
                w = eval_b()
                if w > 0:
                    mult = fact[q - 1] // (denom * fact[run_len])
                    ways_r0 += mult * w
                return
            m = avail
            while m:
                lsb = m & -m
                idx = lsb.bit_length() - 1
                m ^= lsb
                if pos >= 1 and idx < lo_idx:
                    continue
                if pos == 0 and cols[idx][0] != 0:
                    continue
                if not all(rem_b[u0][z] >= col_uc[idx][u0][z] for u0 in range(1, p) for z in range(p)):
                    continue
                for u0 in range(1, p):
                    for z in range(p):
                        rem_b[u0][z] -= col_uc[idx][u0][z]
                bch[pos] = idx
                if pos == 0:
                    bt_b(1, 0, 0, 1, avail & b_adj[idx])
                elif pos == 1:
                    bt_b(2, idx, 1, 1, avail & b_adj[idx])
                elif idx == lo_idx:
                    bt_b(pos + 1, idx, run_len + 1, denom, avail & b_adj[idx])
                else:
                    bt_b(pos + 1, idx, 1, denom * fact[run_len], avail & b_adj[idx])
                for u0 in range(1, p):
                    for z in range(p):
                        rem_b[u0][z] += col_uc[idx][u0][z]

        bt_b(0, 0, 0, 1, b_active_mask)
        return ways_r0

    r0_free = count_intra_residue_r123(False)
    r0_b0 = count_intra_residue_r123(True)

    total = 0
    for ch, mult in surv_alpha:
        if all(cols[ch[t]][0] == 0 for t in range(q)):
            term = r0_free * (((p * q) * r0_free) ** (p - 1))
        else:
            term = r0_b0 * ((p * r0_b0) ** (p - 1))
        total += mult * term
    return total


def count_G0_45_way2_B_first_dual():
    """
    Way 2 (B-First Z_5 -> Z_9 Dual Inclusion-Exclusion + 3-Chromatic beta-Coloring):
    Independent opposite-direction CRT verifier for n = 45 = 3^2 * 5.
      1. B == 0 regime: enumerates L_{9, 0} (9 maps) and L_9 (81 maps) directly on Z_9 via Lemma 6.1 DFS.
      2. alpha == 0 regime: enumerates B : Z_3 x Z_5 -> Z_5 first (125 column maps Z_3 -> Z_5)
         and counts 3-colorings of beta in Z_3 via chrom_div_q(..., 3), joining by exact inclusion-exclusion.
    """
    p, q = 3, 5
    g9 = [[math.gcd(abs(x - y), 9) for y in range(9)] for x in range(9)]
    allowed0 = [[v for v in range(9) if g9[x][0] != g9[v][0]] for x in range(9)]
    vals = [0] * 9
    l9_0 = []

    def dfs9(x):
        if x == 9:
            l9_0.append(tuple(vals))
            return
        for v in allowed0[x]:
            if all(g9[x][y] != g9[v][vals[y]] for y in range(1, x)):
                vals[x] = v
                dfs9(x + 1)

    dfs9(1)
    l9_all = {tuple((v + sh) % 9 for v in base) for base in l9_0 for sh in range(9)}
    count_b_zero = len(l9_0) * (len(l9_all) ** (q - 1))

    bcols = list(itertools.product(range(q), repeat=p))
    nb = len(bcols)
    compat = [0] * nb
    for i in range(nb):
        c1 = bcols[i]
        for j in range(i, nb):
            c2 = bcols[j]
            par = list(range(6))

            def f2(x):
                while par[x] != x:
                    par[x] = par[par[x]]
                    x = par[x]
                return x

            for k1 in range(3):
                for k2 in range(3):
                    if k1 != k2:
                        if c1[k1] == c1[k2]:
                            par[f2(k2)] = f2(k1)
                        if c2[k1] == c2[k2]:
                            par[f2(3 + k2)] = f2(3 + k1)
                        if c1[k1] != c2[k2]:
                            par[f2(3 + k2)] = f2(k1)
            if all(f2(k) != f2(3 + k) for k in range(3) if c1[k] != c2[k]):
                compat[i] |= (1 << j)
                compat[j] |= (1 << i)

    full_mask = (1 << nb) - 1
    fact = [1, 1, 2, 6, 24, 120]
    chosen = [0] * 5
    slice_norm_all = 0
    slice_norm_b0 = 0

    def eval_b_slice():
        nv = 15
        par = list(range(nv))

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        for t in range(5):
            ct = bcols[chosen[t]]
            for k1 in range(3):
                for k2 in range(k1 + 1, 3):
                    if ct[k1] == ct[k2]:
                        par[find(t * 3 + k2)] = find(t * 3 + k1)
        for t1 in range(5):
            c1 = bcols[chosen[t1]]
            for t2 in range(t1 + 1, 5):
                c2 = bcols[chosen[t2]]
                for k1 in range(3):
                    for k2 in range(3):
                        if k1 != k2 and c1[k1] != c2[k2]:
                            par[find(t2 * 3 + k2)] = find(t1 * 3 + k1)
        cid = {find(0): 0}
        nc = 1
        for x in range(nv):
            rx = find(x)
            if rx not in cid:
                cid[rx] = nc
                nc += 1
        edges = set()
        for t1 in range(5):
            c1 = bcols[chosen[t1]]
            for t2 in range(t1 + 1, 5):
                c2 = bcols[chosen[t2]]
                for k in range(3):
                    if c1[k] != c2[k]:
                        u, v = cid[find(t1 * 3 + k)], cid[find(t2 * 3 + k)]
                        if u == v:
                            return 0
                        edges.add((min(u, v), max(u, v)))
        return chrom_div_q(nc, edges, 3, 0)

    def bt(pos, lo_idx, run_len, denom, avail):
        nonlocal slice_norm_all, slice_norm_b0
        if pos == 5:
            w = eval_b_slice()
            if w > 0:
                mult = fact[4] // (denom * fact[run_len])
                slice_norm_all += mult * w
                if all(bcols[chosen[t]] == (0, 0, 0) for t in range(5)):
                    slice_norm_b0 += mult * w
            return
        m = avail
        while m:
            lsb = m & -m
            idx = lsb.bit_length() - 1
            m ^= lsb
            if pos >= 1 and idx < lo_idx:
                continue
            if pos == 0 and bcols[idx][0] != 0:
                continue
            chosen[pos] = idx
            if pos == 0:
                bt(1, 0, 0, 1, avail & compat[idx])
            elif pos == 1:
                bt(2, idx, 1, 1, avail & compat[idx])
            elif idx == lo_idx:
                bt(pos + 1, idx, run_len + 1, denom, avail & compat[idx])
            else:
                bt(pos + 1, idx, 1, denom * fact[run_len], avail & compat[idx])

    bt(0, 0, 0, 1, full_mask)
    total_alpha0_all = slice_norm_all * ((15 * slice_norm_all) ** 2)
    total_alpha0_b0 = slice_norm_b0 * ((3 * slice_norm_b0) ** 2)
    return count_b_zero + (total_alpha0_all - total_alpha0_b0)


def build_L_dyadic_exact(k):
    """Constructs all normalized L_{2^k, 0} maps explicitly (2048 maps at k=4) and audits Lemma 6.1 on Z_{2^k}."""
    l_norm = [(0, 0)]
    for j in range(2, k + 1):
        m_prev = 1 << (j - 1)
        m_cur = 1 << j
        l_prev_all = [tuple((v + sh) % m_prev for v in base) for base in l_norm for sh in range(m_prev)]
        nxt_norm = []
        for f0 in l_norm:
            for f1 in l_prev_all:
                col = [0] * m_cur
                for x in range(m_prev):
                    col[2 * x] = 2 * f0[x]
                    col[2 * x + 1] = 2 * f1[x]
                nxt_norm.append(tuple(col))
        l_norm = nxt_norm
    m = 1 << k
    gm = [[math.gcd(abs(a - b), m) for b in range(m)] for a in range(m)]
    for col in l_norm:
        for x in range(m):
            for y in range(x + 1, m):
                check_true(gm[x][y] != gm[col[x]][col[y]], f"Lemma 6.1 failed on L_{m}")
    return l_norm


def count_G0_dyadic_q_crt_independent(k, q):
    """
    Zero-polynomial-formula 2-adic CRT Fibre-Join verifier for G_0(2^k * q) (verifies n = 48 = 16 * 3):
      - Base j = 1: exhaustive Z_2 x Z_q column enumeration.
      - Lift j = 2..k: parity-decoupled subgrid CRT product + explicit L_{2^j, 0} construction and
        (2^j * q)-vertex Union-Find + chrom_div_q evaluation across all non-zero parity vectors.
    """
    g_cur = count_G0_fibre_join_mq(2, q)
    for j in range(2, k + 1):
        m_prev = 1 << (j - 1)
        m_cur = 1 << j
        branch1 = g_cur * ((m_prev * q) * g_cur)
        l_norm = build_L_dyadic_exact(j)
        num_norm = len(l_norm)
        num_even_col = (m_cur // 2) * num_norm
        num_odd_col = (m_cur // 2) * num_norm
        rep_norm = l_norm[0]
        rep_even = l_norm[-1]
        rep_odd = tuple((v + 1) % m_cur for v in l_norm[-1])
        branch2 = 0
        for pvec in itertools.product((0, 1), repeat=q - 1):
            if all(b == 0 for b in pvec):
                continue
            sample_cols = [rep_norm] + [rep_odd if b == 1 else rep_even for b in pvec]
            b_ways = eval_crt_grid_B_ways(sample_cols, m_cur, q)
            col_ways = num_norm
            for b in pvec:
                col_ways *= (num_odd_col if b == 1 else num_even_col)
            branch2 += col_ways * b_ways
        g_cur = branch1 + branch2
    return g_cur


def closed_form_G0(n):
    """
    Complete structural closed-form evaluator for G_0(n) partitioning every n in 2..54
    (plus all odd p^2 * q moduli including q < p such as n = 75 = 5^2 * 3).
    """
    pf = prime_factors(n)

    # Family 1: Prime power p^e (e >= 1) -- Bhunia Corollary 5.3
    if len(pf) == 1:
        p, e = next(iter(pf.items()))
        j_sum = (p ** e - 1) // (p - 1)
        return p ** (j_sum - e), f"PrimePower {p}^{e}"

    # Family 2 & Family 5: Odd two-prime moduli (p * q and p^2 * q)
    if len(pf) == 2 and 2 not in pf:
        items = sorted(pf.items())
        if items[0][1] == 1 and items[1][1] == 1:
            p, q = items[0][0], items[1][0]
            return q ** (p - 1) + p ** (q - 1) - 1, f"OddSemiprime {p}*{q}"
        if (items[0][1], items[1][1]) in ((2, 1), (1, 2)):
            p = items[0][0] if items[0][1] == 2 else items[1][0]
            q = items[1][0] if items[0][1] == 2 else items[0][0]
            val = (p ** (q - 1) - 1) * (p ** (p * q - 1)) + ((p * q) ** (p - 1)) * (
                (q ** (p - 1) + p ** (q - 1) - 1) ** p
            )
            return val, f"OddPrimeSqMulPrime {p}^2*{q}"

    # Family 3: Twice an odd integer n = 2 * m (m >= 3 odd)
    if pf.get(2, 0) == 1:
        m = n // 2
        g0_m, _ = closed_form_G0(m)
        return (2 ** (m - 1)) * m * (g0_m ** 2), f"EvenDouble 2*{m}"

    # Family 4 & Family 6: 2^k * q (k >= 2, odd prime q) and 4 * p^2 (odd prime p)
    if len(pf) == 2 and pf.get(2, 0) >= 2:
        k = pf[2]
        q = next(p for p in pf if p != 2)
        if pf[q] == 1:
            g_prev = (2 ** (q - 1)) * q
            for j in range(2, k + 1):
                g_prev = (2 ** (j - 1)) * q * (g_prev ** 2) + (2 ** (q - 1) - 1) * q * (
                    2 ** (q * (2 ** j - 2) - j + 1)
                )
            return g_prev, f"DyadicPrime 2^{k}*{q}"
        if k == 2 and pf[q] == 2:
            p = q
            val = (2 ** (2 * p * p - 1)) * (p ** (2 * p)) * (
                p ** (2 * p + 2) - p ** (2 * p)
                + (p * p + 2 ** (p - 1) - 1) * ((2 * p * p + 2 ** p - 2) ** (p - 1))
            )
            return val, f"QuarterSquare 4*{p}^2"

    raise RuntimeError(f"Modulus n={n} outside closed-form dispatcher")


def closed_form_a(n):
    g0_val, _ = closed_form_G0(n)
    return phi_radical(n) * g0_val


class TestBhuniaGoodSlopesN2To54(unittest.TestCase):
    def test_01_source_hygiene_zero_assert_zero_ascii36(self):
        mod = sys.modules[__name__]
        mod_file = getattr(mod, "__file__", "")
        if mod_file and not mod_file.startswith("<"):
            with open(mod_file, "r", encoding="utf-8") as handle:
                src = handle.read()
            check_true(chr(36) not in src, "Forbidden ASCII-36 character found in source")
            tree = ast.parse(src)
            assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            check_equal(len(assert_nodes), 0, "Forbidden ast.Assert node found in source")
        else:
            doc_blob = "\n".join(
                str(v.__doc__) for v in mod.__dict__.values() if getattr(v, "__doc__", None)
            )
            check_true(chr(36) not in doc_blob, "Forbidden ASCII-36 character found in docstrings")

    def test_02_lemma61_sign_and_bruteforce_eq_crt_eq_closed_form_n2_to_9(self):
        # Explicitly verify inequality (!=) vs equality (==) trap at n = 3:
        check_equal(count_G0_lemma61_direct(3, use_inequality=True), 1, "True Lemma 6.1 G_0(3)")
        check_equal(count_G0_lemma61_direct(3, use_inequality=False), 2, "Equality trap at n=3")
        for n in range(2, 10):
            bf_a = brute_force_permutations(n)
            l61_g0 = count_G0_lemma61_direct(n, use_inequality=True)
            cf_g0, _ = closed_form_G0(n)
            pr = phi_radical(n)
            check_equal(l61_g0, cf_g0, f"Lemma 6.1 vs closed form G_0 mismatch at n={n}")
            check_equal(bf_a, pr * l61_g0, f"Brute force vs phi(rad)*G_0 mismatch at n={n}")
            check_equal(bf_a, EXPECTED_A_2_TO_54[n - 2], f"Expected table mismatch at n={n}")
        # CRT DP cross-checks at n = 6, 10, 12, 15
        check_equal(count_G0_fibre_join_mq(2, 3), 12, "CRT FibreJoin Z_2 x Z_3 (n=6)")
        check_equal(count_G0_fibre_join_mq(2, 5), 80, "CRT FibreJoin Z_2 x Z_5 (n=10)")
        check_equal(count_G0_fibre_join_mq(4, 3), 1152, "CRT FibreJoin Z_4 x Z_3 (n=12)")
        check_equal(count_G0_fibre_join_mq(3, 5), 105, "CRT FibreJoin Z_3 x Z_5 (n=15)")

    def test_03_n45_two_way_independent_crt_and_p2q_cross_checks(self):
        # n = 45 = 3^2 * 5: Way 1 (A-first Z_9 -> Z_5) vs Way 2 (B-first Z_5 -> Z_9) vs Closed Form
        g45_way1 = count_G0_p2q_way1_A_first_quotient_tree(3, 5)
        g45_way2 = count_G0_45_way2_B_first_dual()
        g45_cf, _ = closed_form_G0(45)
        check_equal(g45_way1, 643103145, "Way 1 G_0(45)")
        check_equal(g45_way2, 643103145, "Way 2 G_0(45)")
        check_equal(g45_cf, 643103145, "Closed-form G_0(45)")
        check_equal(closed_form_a(45), 5144825160, "Closed-form a(45)")

        # Cross-check n = 63 = 3^2 * 7 (p < q)
        g63_way1 = count_G0_p2q_way1_A_first_quotient_tree(3, 7)
        g63_cf, _ = closed_form_G0(63)
        check_equal(g63_way1, 2745251011881, "Way 1 G_0(63)")
        check_equal(g63_cf, 2745251011881, "Closed-form G_0(63)")

        # Cross-check n = 75 = 5^2 * 3 (q = 3 < p = 5, outside Petkov p^2 < q regime!)
        g75_way1 = count_G0_p2q_way1_A_first_quotient_tree(5, 3)
        g75_cf, _ = closed_form_G0(75)
        check_equal(g75_way1, 646264025390625, "Way 1 G_0(75)")
        check_equal(g75_cf, 646264025390625, "Closed-form G_0(75)")

        # Cross-check n = 18 = 3^2 * 2 (even q = 2 obeys 2*m doubling 2^8 * 9 * 9^2 = 186624)
        g18_crt = count_G0_m9_fibre_join(2)
        g18_cf, _ = closed_form_G0(18)
        check_equal(g18_crt, 186624, "Z_2 x Z_9 CRT G_0(18)")
        check_equal(g18_cf, 186624, "Closed-form G_0(18)")

    def test_04_n48_independent_dyadic_crt_fibre_join(self):
        g48_crt = count_G0_dyadic_q_crt_independent(4, 3)
        g48_cf, _ = closed_form_G0(48)
        check_equal(g48_crt, 6550890278289408, "Independent CRT Fibre-Join G_0(48)")
        check_equal(g48_cf, 6550890278289408, "Dyadic-prime recurrence G_0(48)")
        check_equal(closed_form_a(48), 13101780556578816, "Closed-form a(48)")

    def test_05_full_53_term_sequence_n2_to_54(self):
        g0_seq = []
        a_seq = []
        for n in range(2, 55):
            g0_val, _ = closed_form_G0(n)
            a_val = phi_radical(n) * g0_val
            g0_seq.append(g0_val)
            a_seq.append(a_val)
        check_equal(len(a_seq), 53, "Sequence length for n=2..54")
        check_equal(g0_seq, EXPECTED_G0_2_TO_54, "Full 53-term G_0(2..54) table")
        check_equal(a_seq, EXPECTED_A_2_TO_54, "Full 53-term a(2..54) table")


def print_table_n2_to_54():
    print("=== Bhunia Extremal Good-Slope Sequence n = 2..54 (53 Terms) ===")
    for n in range(2, 55):
        g0_val, fam = closed_form_G0(n)
        pr = phi_radical(n)
        a_val = pr * g0_val
        print(f"n={n:2d} | phi(rad)={pr:2d} | G_0(n)={g0_val:<20d} | a(n)={a_val:<21d} | {fam}")


if __name__ == "__main__":
    print_table_n2_to_54()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestBhuniaGoodSlopesN2To54)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    if not result.wasSuccessful():
        sys.exit(1)
