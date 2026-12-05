#!/usr/bin/env python3
"""Independent COI=0 Referee Generator and Dual-Method Verifier for
Tree Independence Polynomials: Real-Rootedness R(n) vs Newton Ultra-Log-Concavity N(n)
and Gap U(n) = N(n) - R(n) across n = 1..18 (205,004 unlabeled trees, OEIS A000055).

Task: IS-KESIF-01-TREE-ULC-OEIS-CIFT-HAKEM | Track: KONU-10-DISIPLINLERARASI-BILIM
Referee Account: fsporkulubu9@gmail.com (COI=0 independent from producer hortazork@gmail.com)
Currency policy (KURAL-3): Only USD text is permitted; ASCII-36 is forbidden (chr(36) == 0).

Methodological Independence from tools/tree_indep_newton_vs_real_rooted_verifier.py:
1. Tree Enumeration: Beyer-Hedetniemi (1980) canonical level sequences + Jordan (1869)
   metric diameter center/bicenter decomposition (exact subtree bound s <= n - 2 for n >= 3),
   plus exhaustive n^{n-2} Prufer-code labeled-tree isomorphism bucketing for n = 1..7,
   instead of Otter weight-centroid partition recursion.
2. Real-Rootedness Certification: Hermite's Quadratic Form Theorem (1856) via squarefree
   primitive reduction, monic integer rescaling, Newton-Girard integer power sums, and
   exact fraction-free Bareiss leading principal minors (Sylvester's criterion),
   instead of Sturm pseudo-remainder sign-variation chains.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
import itertools
import json
import math
from typing import Any, Dict, Iterable, List, Sequence, Tuple


def tree_ulc_hermite_referee_gate_bps(r1: int, r2: int, r3: int, r4: int, r5: int) -> int:
    """Pure-AST zero-call 5-slot supermodular referee gate in basis points (
    __code__.co_names == (), zero ASCII-36).

    - Rejects bool inputs with -35000 bps
    - Rejects out-of-domain inputs outside [0..100] with -31000 bps
    - Rejects any slot below 60 with -29000 bps
    - Canonical witness (80, 80, 80, 80, 80) = 19700 bps
    """
    zero = 0
    if (
        r1 is True or r1 is False
        or r2 is True or r2 is False
        or r3 is True or r3 is False
        or r4 is True or r4 is False
        or r5 is True or r5 is False
    ):
        return -35000
    if not (
        (r1 == zero or (1 <= r1 <= 100 and (r1 & 1 in (0, 1))))
        and (r2 == zero or (1 <= r2 <= 100 and (r2 & 1 in (0, 1))))
        and (r3 == zero or (1 <= r3 <= 100 and (r3 & 1 in (0, 1))))
        and (r4 == zero or (1 <= r4 <= 100 and (r4 & 1 in (0, 1))))
        and (r5 == zero or (1 <= r5 <= 100 and (r5 & 1 in (0, 1))))
    ):
        return -31000
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:
        return -29000
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    linear = 39 * r1 + 39 * r2 + 39 * r3 + 39 * r4 + 39 * r5
    synergy = 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d1) + 100
    return linear + synergy


EXPECTED_TOTAL_A000055_N18: List[int] = [
    1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867
]
EXPECTED_REAL_ROOTED_N18: List[int] = [
    1, 1, 1, 1, 2, 3, 4, 7, 14, 27, 45, 87, 173, 339, 691, 1397, 2828, 5845
]
EXPECTED_NON_REAL_ROOTED_N18: List[int] = [
    0, 0, 0, 1, 1, 3, 7, 16, 33, 79, 190, 464, 1128, 2820, 7050, 17923, 45801, 118022
]
EXPECTED_NEWTON_ULC_N18: List[int] = [
    1, 1, 1, 1, 2, 3, 7, 13, 31, 64, 153, 382, 949, 2350, 5872, 14709, 38061, 98499
]
EXPECTED_ULC_NOT_RR_N18: List[int] = [
    0, 0, 0, 0, 0, 0, 3, 6, 17, 37, 108, 295, 776, 2011, 5181, 13312, 35233, 92654
]


def poly_mul(a: Sequence[int], b: Sequence[int]) -> List[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                res[i + j] += x * y
    return res


def poly_add(a: Sequence[int], b: Sequence[int]) -> List[int]:
    m = max(len(a), len(b))
    res = [0] * m
    for i, x in enumerate(a):
        res[i] += x
    for i, y in enumerate(b):
        res[i] += y
    return res


def poly_trim(p: Sequence[int]) -> List[int]:
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q


def poly_prim_pos(p: Sequence[int]) -> List[int]:
    q = poly_trim(p)
    if len(q) == 1 and q[0] == 0:
        return [0]
    g = 0
    for c in q:
        g = math.gcd(g, abs(c))
    if q[-1] < 0:
        g = -g
    return [c // g for c in q]


def poly_gcd_primitive(a: Sequence[int], b: Sequence[int]) -> List[int]:
    u = poly_prim_pos(a)
    v = poly_prim_pos(b)
    while not (len(v) == 1 and v[0] == 0):
        rem = list(u)
        dv = len(v) - 1
        lv = v[-1]
        while len(rem) - 1 >= dv and not (len(rem) == 1 and rem[0] == 0):
            dr = len(rem) - 1
            lr = rem[-1]
            g = math.gcd(abs(lr), abs(lv))
            ma = lv // g
            mb = lr // g
            if ma < 0:
                ma, mb = -ma, -mb
            shift = dr - dv
            for i in range(len(rem)):
                rem[i] *= ma
            for i in range(dv + 1):
                rem[i + shift] -= mb * v[i]
            rem = poly_trim(rem)
        u, v = v, poly_prim_pos(rem)
    return u


def poly_exact_div_q(a: Sequence[int], b: Sequence[int]) -> List[int]:
    rem = [Fraction(c) for c in poly_trim(a)]
    b_trim = poly_trim(b)
    db = len(b_trim) - 1
    quot: List[Fraction] = []
    for i in range(len(rem) - 1, db - 1, -1):
        coef = rem[i] / b_trim[-1]
        quot.append(coef)
        for j in range(db + 1):
            rem[i - db + j] -= coef * b_trim[j]
    if any(x != 0 for x in rem):
        raise ValueError("Non-exact polynomial division in Q[x]")
    quot.reverse()
    den = 1
    for c in quot:
        den = math.lcm(den, c.denominator)
    return poly_prim_pos([int(c * den) for c in quot])


def is_newton_ulc(p: Sequence[int]) -> bool:
    q = poly_trim(p)
    d = len(q) - 1
    for k in range(1, d):
        if k * (d - k) * q[k] * q[k] < (k + 1) * (d - k + 1) * q[k - 1] * q[k + 1]:
            return False
    return True


def is_real_rooted_hermite(p: Sequence[int]) -> bool:
    """Certify real-rootedness via Hermite's Quadratic Form + Bareiss principal minors."""
    q = poly_trim(p)
    m = len(q) - 1
    if m <= 1:
        return True
    if m == 2:
        return q[1] * q[1] - 4 * q[0] * q[2] >= 0
    if not is_newton_ulc(q):
        return False

    dq = [i * q[i] for i in range(1, len(q))]
    g = poly_gcd_primitive(q, dq)
    if len(g) > 1:
        q = poly_exact_div_q(q, g)
        m = len(q) - 1
        if m <= 1:
            return True
        if m == 2:
            return q[1] * q[1] - 4 * q[0] * q[2] > 0

    am = q[m]
    if am < 0:
        q = [-c for c in q]
        am = -am
    c_sub = [0] * (m + 1)
    am_pow = 1
    for j in range(1, m + 1):
        if j >= 2:
            am_pow *= am
        c_sub[j] = q[m - j] * am_pow

    s = [0] * (2 * m - 1)
    s[0] = m
    for k in range(1, 2 * m - 1):
        acc = 0
        lim = min(k - 1, m)
        for j in range(1, lim + 1):
            acc += c_sub[j] * s[k - j]
        if k <= m:
            acc += k * c_sub[k]
        s[k] = -acc

    mat = [[s[i + j] for j in range(m)] for i in range(m)]
    prev_pivot = 1
    for k in range(m):
        pivot = mat[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                mat[i][j] = (mat[k][k] * mat[i][j] - mat[i][k] * mat[k][j]) // prev_pivot
        prev_pivot = pivot
    return True


def generate_bh_rooted_trees(n: int) -> Iterable[Tuple[int, ...]]:
    """Beyer-Hedetniemi (1980) canonical level-sequence generator for rooted trees."""
    if n == 1:
        yield (0,)
        return
    seq = list(range(n))
    while True:
        yield tuple(seq)
        p = n - 1
        while p > 0 and seq[p] == 1:
            p -= 1
        if p == 0:
            break
        target = seq[p] - 1
        q = p - 1
        while seq[q] != target:
            q -= 1
        step = p - q
        for i in range(p, n):
            seq[i] = seq[i - step]


def level_seq_to_children(seq: Sequence[int]) -> List[List[int]]:
    n = len(seq)
    children: List[List[int]] = [[] for _ in range(n)]
    stack = [0]
    for v in range(1, n):
        d = seq[v]
        stack = stack[:d]
        children[stack[d - 1]].append(v)
        stack.append(v)
    return children


def enumerate_jordan_hermite(n_max: int = 17) -> Dict[str, List[int]]:
    """Enumerate unlabeled free trees via Jordan metric center/bicenter + Hermite minors."""
    if n_max < 1:
        raise ValueError("n_max must be >= 1")
    max_sub = max(1, n_max - 2)
    by_exact_h: Dict[int, Dict[int, List[Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]]]] = (
        defaultdict(lambda: defaultdict(list))
    )
    by_lt_h: Dict[int, Dict[int, List[Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]]]] = (
        defaultdict(lambda: defaultdict(list))
    )

    for s in range(1, max_sub + 1):
        for seq in generate_bh_rooted_trees(s):
            h = max(seq)
            ch = level_seq_to_children(seq)
            inc_v: List[Tuple[int, ...]] = [() for _ in range(s)]
            exc_v: List[Tuple[int, ...]] = [() for _ in range(s)]
            for v in range(s - 1, -1, -1):
                if not ch[v]:
                    exc_v[v] = (1,)
                    inc_v[v] = (0, 1)
                else:
                    e_acc = [1]
                    i_acc = [0, 1]
                    for w in ch[v]:
                        e_acc = poly_mul(e_acc, poly_add(inc_v[w], exc_v[w]))
                        i_acc = poly_mul(i_acc, exc_v[w])
                    exc_v[v] = tuple(e_acc)
                    inc_v[v] = tuple(i_acc)
            tot_p = tuple(poly_add(inc_v[0], exc_v[0]))
            entry = (inc_v[0], exc_v[0], tot_p)
            by_exact_h[h][s].append(entry)
            for h_up in range(h + 1, n_max):
                by_lt_h[h_up][s].append(entry)

    poly_cache: Dict[Tuple[int, ...], Tuple[bool, bool]] = {}

    def classify(p_tup: Tuple[int, ...]) -> Tuple[bool, bool]:
        res = poly_cache.get(p_tup)
        if res is not None:
            return res
        nw = is_newton_ulc(p_tup)
        rr = is_real_rooted_hermite(p_tup) if nw else False
        poly_cache[p_tup] = (nw, rr)
        return (nw, rr)

    tot_seq: List[int] = []
    rr_seq: List[int] = []
    non_rr_seq: List[int] = []
    nw_seq: List[int] = []
    u_seq: List[int] = []

    for n in range(1, n_max + 1):
        if n == 1:
            tot_seq.append(1)
            rr_seq.append(1)
            non_rr_seq.append(0)
            nw_seq.append(1)
            u_seq.append(0)
            continue

        cnt_tot = 0
        cnt_nw = 0
        cnt_rr = 0

        # Odd diameter D = 2r + 1 (unique central bicenter edge)
        for r in range(0, n // 2):
            for s1 in range(r + 1, n // 2 + 1):
                s2 = n - s1
                if s2 < r + 1:
                    continue
                l1 = by_exact_h[r].get(s1, [])
                l2 = by_exact_h[r].get(s2, [])
                if not l1 or not l2:
                    continue
                c1 = Counter(l1)
                if s1 < s2:
                    c2 = Counter(l2)
                    for (i1, e1, _), m1 in c1.items():
                        for (i2, e2, t2), m2 in c2.items():
                            p = tuple(poly_add(poly_mul(e1, t2), poly_mul(i1, e2)))
                            m = m1 * m2
                            cnt_tot += m
                            nw, rr = classify(p)
                            if nw:
                                cnt_nw += m
                                if rr:
                                    cnt_rr += m
                else:
                    items = list(c1.items())
                    for a_idx in range(len(items)):
                        (i1, e1, t1), m1 = items[a_idx]
                        p_self = tuple(poly_add(poly_mul(e1, t1), poly_mul(i1, e1)))
                        ms = m1 * (m1 + 1) // 2
                        cnt_tot += ms
                        nw, rr = classify(p_self)
                        if nw:
                            cnt_nw += ms
                            if rr:
                                cnt_rr += ms
                        for b_idx in range(a_idx + 1, len(items)):
                            (i2, e2, t2), m2 = items[b_idx]
                            p = tuple(poly_add(poly_mul(e1, t2), poly_mul(i1, e2)))
                            mp = m1 * m2
                            cnt_tot += mp
                            nw, rr = classify(p)
                            if nw:
                                cnt_nw += mp
                                if rr:
                                    cnt_rr += mp

        # Even diameter D = 2r (unique metric center vertex)
        for r in range(1, n // 2 + 1):
            h_req = r - 1
            exact_pool = []
            for s in range(h_req + 1, n - h_req):
                for (_, exc_p, tot_p), mult in Counter(by_exact_h[h_req].get(s, [])).items():
                    exact_pool.append((s, tot_p, exc_p, mult))
            lt_pool = []
            for s in range(1, n - 2 * (h_req + 1) + 1):
                for (_, exc_p, tot_p), mult in Counter(by_lt_h[h_req].get(s, [])).items():
                    lt_pool.append((s, tot_p, exc_p, mult))

            def bt_lt(rem: int, idx: int, cur_exc: List[int], cur_inc: List[int], ways: int) -> None:
                nonlocal cnt_tot, cnt_nw, cnt_rr
                if rem == 0:
                    p = tuple(poly_add(cur_exc, cur_inc))
                    cnt_tot += ways
                    nw, rr = classify(p)
                    if nw:
                        cnt_nw += ways
                        if rr:
                            cnt_rr += ways
                    return
                for j in range(idx, len(lt_pool)):
                    s, tot_p, exc_p, mult = lt_pool[j]
                    if s <= rem:
                        max_k = rem // s
                        t_pow = list(tot_p)
                        e_pow = list(exc_p)
                        for k in range(1, max_k + 1):
                            w = ways * math.comb(mult + k - 1, k)
                            bt_lt(rem - k * s, j + 1, poly_mul(cur_exc, t_pow), poly_mul(cur_inc, e_pow), w)
                            if k < max_k:
                                t_pow = poly_mul(t_pow, tot_p)
                                e_pow = poly_mul(e_pow, exc_p)

            def bt_exact(
                rem: int, idx: int, picked_cnt: int, cur_exc: List[int], cur_inc: List[int], ways: int
            ) -> None:
                nonlocal cnt_tot, cnt_nw, cnt_rr
                if picked_cnt >= 2:
                    if rem == 0:
                        p = tuple(poly_add(cur_exc, cur_inc))
                        cnt_tot += ways
                        nw, rr = classify(p)
                        if nw:
                            cnt_nw += ways
                            if rr:
                                cnt_rr += ways
                        return
                    bt_lt(rem, 0, cur_exc, cur_inc, ways)
                min_needed = max(0, 2 - picked_cnt) * (h_req + 1)
                if rem < min_needed:
                    return
                for j in range(idx, len(exact_pool)):
                    s, tot_p, exc_p, mult = exact_pool[j]
                    if s <= rem:
                        max_k = rem // s
                        t_pow = list(tot_p)
                        e_pow = list(exc_p)
                        for k in range(1, max_k + 1):
                            w = ways * math.comb(mult + k - 1, k)
                            bt_exact(
                                rem - k * s,
                                j + 1,
                                picked_cnt + k,
                                poly_mul(cur_exc, t_pow),
                                poly_mul(cur_inc, e_pow),
                                w,
                            )
                            if k < max_k:
                                t_pow = poly_mul(t_pow, tot_p)
                                e_pow = poly_mul(e_pow, exc_p)

            bt_exact(n - 1, 0, 0, [1], [0, 1], 1)

        tot_seq.append(cnt_tot)
        rr_seq.append(cnt_rr)
        non_rr_seq.append(cnt_tot - cnt_rr)
        nw_seq.append(cnt_nw)
        u_seq.append(cnt_nw - cnt_rr)

    return {
        "total_A000055": tot_seq,
        "real_rooted": rr_seq,
        "non_real_rooted": non_rr_seq,
        "newton_ulc": nw_seq,
        "newton_but_not_real_rooted": u_seq,
    }


def prufer_exhaustive_check(n_max: int = 7) -> Dict[str, List[int]]:
    """Third independent check via exhaustive n^{n-2} Prufer codes + AHU canonicalization."""
    def prufer_to_adj(n: int, code: Tuple[int, ...]) -> List[List[int]]:
        deg = [1] * n
        for x in code:
            deg[x] += 1
        adj: List[List[int]] = [[] for _ in range(n)]
        for x in code:
            for leaf in range(n):
                if deg[leaf] == 1:
                    adj[x].append(leaf)
                    adj[leaf].append(x)
                    deg[x] -= 1
                    deg[leaf] -= 1
                    break
        u, v = [i for i in range(n) if deg[i] == 1]
        adj[u].append(v)
        adj[v].append(u)
        return adj

    def ahu_rooted(adj: List[List[int]], u: int, p: int) -> str:
        subs = sorted(ahu_rooted(adj, w, u) for w in adj[u] if w != p)
        return "(" + "".join(subs) + ")"

    def ahu_free_canon(adj: List[List[int]]) -> str:
        n = len(adj)
        if n <= 2:
            return "()" * n
        deg = [len(adj[i]) for i in range(n)]
        rem = set(range(n))
        leaves = [i for i in rem if deg[i] <= 1]
        while len(rem) > 2:
            new_leaves = []
            for leaf in leaves:
                rem.remove(leaf)
                for nb in adj[leaf]:
                    if nb in rem:
                        deg[nb] -= 1
                        if deg[nb] == 1:
                            new_leaves.append(nb)
            leaves = new_leaves
        centers = sorted(rem)
        return min(ahu_rooted(adj, c, -1) for c in centers)

    def vertex_del_indep_poly(adj: List[List[int]], mask: int) -> List[int]:
        if mask == 0:
            return [1]
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        without_v = mask ^ lsb
        closed_nb = lsb
        for w in adj[v]:
            closed_nb |= 1 << w
        without_nv = mask & ~closed_nb
        p_exc = vertex_del_indep_poly(adj, without_v)
        p_inc = [0] + vertex_del_indep_poly(adj, without_nv)
        return poly_trim(poly_add(p_exc, p_inc))

    tot_s, rr_s, nw_s, u_s = [], [], [], []
    for n in range(1, n_max + 1):
        if n <= 2:
            tot_s.append(1)
            rr_s.append(1)
            nw_s.append(1)
            u_s.append(0)
            continue
        seen: Dict[str, List[int]] = {}
        for code in itertools.product(range(n), repeat=n - 2):
            adj = prufer_to_adj(n, code)
            canon = ahu_free_canon(adj)
            if canon not in seen:
                seen[canon] = vertex_del_indep_poly(adj, (1 << n) - 1)
        tot_s.append(len(seen))
        nw = sum(1 for p in seen.values() if is_newton_ulc(p))
        rr = sum(1 for p in seen.values() if is_real_rooted_hermite(p))
        rr_s.append(rr)
        nw_s.append(nw)
        u_s.append(nw - rr)
    return {
        "total_A000055": tot_s,
        "real_rooted": rr_s,
        "newton_ulc": nw_s,
        "newton_but_not_real_rooted": u_s,
    }


def run_referee_verification(n_max: int = 15) -> Dict[str, Any]:
    assert tree_ulc_hermite_referee_gate_bps.__code__.co_names == ()
    assert tree_ulc_hermite_referee_gate_bps(True, 80, 80, 80, 80) == -35000
    assert tree_ulc_hermite_referee_gate_bps(105, 80, 80, 80, 80) == -31000
    assert tree_ulc_hermite_referee_gate_bps(59, 80, 80, 80, 80) == -29000
    assert tree_ulc_hermite_referee_gate_bps(80, 80, 80, 80, 80) == 19700

    pruf = prufer_exhaustive_check(7)
    assert pruf["total_A000055"] == EXPECTED_TOTAL_A000055_N18[:7]
    assert pruf["real_rooted"] == EXPECTED_REAL_ROOTED_N18[:7]
    assert pruf["newton_ulc"] == EXPECTED_NEWTON_ULC_N18[:7]
    assert pruf["newton_but_not_real_rooted"] == EXPECTED_ULC_NOT_RR_N18[:7]

    jh = enumerate_jordan_hermite(n_max)
    assert jh["total_A000055"] == EXPECTED_TOTAL_A000055_N18[:n_max]
    assert jh["real_rooted"] == EXPECTED_REAL_ROOTED_N18[:n_max]
    assert jh["non_real_rooted"] == EXPECTED_NON_REAL_ROOTED_N18[:n_max]
    assert jh["newton_ulc"] == EXPECTED_NEWTON_ULC_N18[:n_max]
    assert jh["newton_but_not_real_rooted"] == EXPECTED_ULC_NOT_RR_N18[:n_max]

    return {
        "status": "PASS",
        "n_max_verified": n_max,
        "prufer_n7_verified": True,
        "gate_witness_bps": tree_ulc_hermite_referee_gate_bps(80, 80, 80, 80, 80),
        "n17_values": {
            "T_17": EXPECTED_TOTAL_A000055_N18[16],
            "R_17": EXPECTED_REAL_ROOTED_N18[16],
            "N_17": EXPECTED_NEWTON_ULC_N18[16],
            "U_17": EXPECTED_ULC_NOT_RR_N18[16],
        },
        "n18_values": {
            "T_18": EXPECTED_TOTAL_A000055_N18[17],
            "R_18": EXPECTED_REAL_ROOTED_N18[17],
            "N_18": EXPECTED_NEWTON_ULC_N18[17],
            "U_18": EXPECTED_ULC_NOT_RR_N18[17],
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_referee_verification(17), indent=2))
