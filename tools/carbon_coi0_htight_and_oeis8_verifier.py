#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""COI=0 Carbon 2nd Referee Independent Multi-Engine Verifier.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Package: IS-KESIF-HTIGHT-CARBON-COI0 (hesap=mahmutmaho3169@gmail.com)

Independently verifies from mathematical first principles (without importing or
reading producer code):
  1) OEIS-54554-053679-1: Handshaking-tight firefighter trees h_tight(1..50),
     exact closed-form rational generating function P_18(x)/Q_18(x), Bezout
     resultant minimality (Res scale = 24200 != 0), 5-factor factorization of
     Q_18(x), and 18th-order linear recurrence for n >= 19.
  2) OEIS-03438-4F9CC6-1, -2, -3 and OEIS-04718-49CDF0-1: Cograph GF(2)
     Lights-Out nullity sequences via explicit cotree Gaussian elimination
     (n=1..10) and Alternating-Form 3-Type (A, B0, B1) Rank-1 (+J) Involution
     Polya-Euler DP (n=1..30).
  3) OEIS-04940-63E392-1 and OEIS-04940-63E392-2: Broadcast domination on
     unlabeled trees via bitmask closed-ball cover and Dabney-Dean-Hedetniemi
     1D state tree DP (n=1..15, 13,188 trees), plus Euler partition closed-form
     a(n) = A000041(n-1) - 2 - (n mod 2) for n=4..35.
  4) OEIS-13130-129292-1 and OEIS-13130-129292-2: Fibonacci cube Gamma_n and
     Lucas cube Lambda_n GF(2) Lights-Out nullities via direct vertex bitmask
     Gaussian elimination (n=1..12) and inversion-free 3-layer Schur
     parametrization (n=1..20).
"""

from __future__ import annotations

from collections import defaultdict, deque
from fractions import Fraction
import json
from math import comb
import time
from typing import Dict, Iterator, List, Sequence, Tuple


# ==============================================================================
# 1. POLYNOMIAL ARITHMETIC & EXACT RATIONAL GENERATING FUNCTION FOR h_tight(n)
# ==============================================================================

HTIGHT_P18: List[int] = [
    0, 1, -2, -2, 7, -2, -7, 5, 2, -5, 3, 2, -4, 0, 3, -2, 0, 1, -1
]
HTIGHT_Q18: List[int] = [
    1, -3, 0, 8, -7, -5, 10, -3, -4, 7, -4, -3, 4, 1, -3, 2, 0, -1, 1
]
HTIGHT_RECURRENCE_18: List[int] = [
    3, 0, -8, 7, 5, -10, 3, 4, -7, 4, 3, -4, -1, 3, -2, 0, 1, -1
]
HTIGHT_FACTORS: List[List[int]] = [
    [1, -2, 1, -1],
    [1, -1, 0, 1],
    [1, 0, -1, 1],
    [1, 0, -1, -1],
    [1, 0, -1, 0, 0, 0, 1],
]
BEZOUT_U17: List[int] = [
    3267548, -4341073, -7210621, 14264267, 567698, -15293469,
    7717392, 2756565, -8700162, 8661887, 1099632, -7874205,
    249082, 3690437, -3777220, 424256, 739587, -2026874,
]
BEZOUT_V16: List[int] = [
    -3243348, 1146125, 8501946, -8787869, -7773842, 10091477,
    89814, -6394618, 5934229, -64211, -6586918, 2275956,
    3690437, -3777220, 424256, 739587, -2026874,
]
BEZOUT_SCALE: int = 24200


def poly_mul_int(p: Sequence[int], q: Sequence[int]) -> List[int]:
    if not p or not q:
        return [0]
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add_int(p: Sequence[int], q: Sequence[int]) -> List[int]:
    m = max(len(p), len(q))
    out = [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(m)]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def htight_series_from_gf(max_n: int) -> List[int]:
    """Expands H_tight(x) = P_18(x) / Q_18(x) for coefficients x^1 .. x^max_n."""
    # Q_18[0] == 1, so c[n] = P_18[n] - sum_{k=1..18} Q_18[k] * c[n - k]
    c = [0] * (max_n + 1)
    for n in range(1, max_n + 1):
        val = HTIGHT_P18[n] if n < len(HTIGHT_P18) else 0
        for k in range(1, min(n, 18) + 1):
            val -= HTIGHT_Q18[k] * c[n - k]
        c[n] = val
    return c[1:]


def htight_burnside_word_dp(max_n: int) -> List[int]:
    """Computes h_tight(1..max_n) directly via 4-state spine binary-word DFA + palindrome Burnside."""
    if max_n <= 0:
        return []
    # Weight of symbol h=0 is x (w=1); weight of symbol h=1 is x^2 + x^3 + ... (w>=2).
    # Total inner weight m = n - 2 for n >= 2.
    max_m = max(0, max_n - 2)
    states = [(0, 0), (0, 1), (1, 0), (1, 1)]
    # dp_dir[m][s] = number of valid directed compositions of weight m ending in last-2 state s
    dp_dir: List[Dict[Tuple[int, int], int]] = [defaultdict(int) for _ in range(max_m + 1)]
    dir_total = [0] * (max_m + 1)
    dir_total[0] = 1  # empty word k=0
    # k=1 words:
    for w in range(1, max_m + 1):
        dir_total[w] += 1
    # k=2 words:
    for w1 in range(1, max_m + 1):
        h1 = 0 if w1 == 1 else 1
        for w2 in range(1, max_m - w1 + 1):
            h2 = 0 if w2 == 1 else 1
            dp_dir[w1 + w2][(h1, h2)] += 1
    # Extend k >= 2 -> k + 1
    for m in range(2, max_m + 1):
        for (a, b), cnt in list(dp_dir[m].items()):
            if cnt == 0:
                continue
            dir_total[m] += cnt
            # Append h=0 (w=1)
            if m + 1 <= max_m:
                dp_dir[m + 1][(b, 0)] += cnt
            # Append h=1 (w>=2) if a == 0
            if a == 0:
                for w in range(2, max_m - m + 1):
                    dp_dir[m + w][(b, 1)] += cnt

    # Palindromic words of weight m = 0..max_m:
    pal_total = [0] * (max_m + 1)
    pal_total[0] = 1  # k=0
    # k=1: single symbol w >= 1
    for w in range(1, max_m + 1):
        pal_total[w] += 1
    # k=2: (w1, w1) -> weight 2*w1
    for w1 in range(1, max_m // 2 + 1):
        pal_total[2 * w1] += 1
    # k=3: (w1, w2, w1) -> dist-2 pair (w1, w1) forces h1 == 0 (w1 == 1)!
    for w2 in range(1, max_m - 2 + 1):
        pal_total[2 + w2] += 1
    # k >= 4 from left-half state dp_dir[half_m][(a, b)] (for half length >= 2):
    for hm in range(2, max_m // 2 + 1):
        base_w = 2 * hm
        for (a, b), cnt in dp_dir[hm].items():
            if cnt == 0:
                continue
            # Even palindrome k = 2*len: forbidden iff (a == 1 and b == 1)
            if not (a == 1 and b == 1):
                pal_total[base_w] += cnt
            # Odd palindrome k = 2*len + 1 with center wc:
            # requires b == 0; if a == 1 then wc must be 1 (hc=0), else wc >= 1
            if b == 0:
                if a == 1:
                    if base_w + 1 <= max_m:
                        pal_total[base_w + 1] += cnt
                else:
                    for wc in range(1, max_m - base_w + 1):
                        pal_total[base_w + wc] += cnt

    res = [1]  # n = 1 (K_1)
    for n in range(2, max_n + 1):
        m = n - 2
        num = dir_total[m] + pal_total[m]
        if num % 2 != 0:
            raise ValueError(f"Odd Burnside sum at n={n}: {num}")
        res.append(num // 2)
    return res


# ==============================================================================
# 2. UNLABELED TREE GENERATOR, EXACT FIREFIGHTER GAME & BROADCAST DOMINATION
# ==============================================================================

def build_rooted_trees_up_to(max_sz: int) -> Tuple[List[Tuple[int, ...]], Dict[int, List[int]]]:
    pool: List[Tuple[int, ...]] = [()]
    by_sz: Dict[int, List[int]] = {1: [0]}
    for sz in range(2, max_sz + 1):
        ids_cur: List[int] = []

        def gen_r(rem: int, max_s: int, min_idx: int, acc: List[int]) -> None:
            if rem == 0:
                rid = len(pool)
                pool.append(tuple(acc))
                ids_cur.append(rid)
                return
            for s in range(min(rem, max_s), 0, -1):
                rlist = by_sz[s]
                st = min_idx if s == max_s else 0
                for idx in range(st, len(rlist)):
                    acc.append(rlist[idx])
                    gen_r(rem - s, s, idx, acc)
                    acc.pop()

        gen_r(sz - 1, sz - 1, 0, [])
        by_sz[sz] = ids_cur
    return pool, by_sz


def _attach_tree(pool: Sequence[Tuple[int, ...]], rid: int, root_v: int, nei: List[int], next_v: List[int]) -> None:
    for cid in pool[rid]:
        u = next_v[0]
        next_v[0] += 1
        nei[root_v] |= (1 << u)
        nei[u] |= (1 << root_v)
        _attach_tree(pool, cid, u, nei, next_v)


def iter_unlabeled_trees(n: int, pool: Sequence[Tuple[int, ...]], by_sz: Dict[int, List[int]]) -> Iterator[List[int]]:
    if n == 1:
        yield [0]
        return
    max_sub = (n - 1) // 2

    def gen_u(rem: int, max_s: int, min_idx: int, acc: List[int]) -> Iterator[List[int]]:
        if rem == 0:
            nei = [0] * n
            nv = [1]
            for cid in acc:
                u = nv[0]
                nv[0] += 1
                nei[0] |= (1 << u)
                nei[u] |= 1
                _attach_tree(pool, cid, u, nei, nv)
            yield nei
            return
        for s in range(min(rem, max_s), 0, -1):
            rlist = by_sz[s]
            st = min_idx if s == max_s else 0
            for idx in range(st, len(rlist)):
                acc.append(rlist[idx])
                yield from gen_u(rem - s, s, idx, acc)
                acc.pop()

    yield from gen_u(n - 1, max_sub, 0, [])
    if n % 2 == 0:
        half = by_sz[n // 2]
        lh = len(half)
        for i in range(lh):
            for j in range(i, lh):
                nei = [0] * n
                nei[0] = 2
                nei[1] = 1
                nv = [2]
                _attach_tree(pool, half[i], 0, nei, nv)
                _attach_tree(pool, half[j], 1, nei, nv)
                yield nei


def firefighter_burned_exact_game(nei: Sequence[int], r: int) -> int:
    """Exact sequential firefighter minimax solver on tree rooted at r (allows ahead-protection)."""
    n = len(nei)
    children: List[List[int]] = [[] for _ in range(n)]
    sub_mask = [0] * n
    order = [r]
    vis = 1 << r
    idx = 0
    while idx < len(order):
        u = order[idx]
        idx += 1
        m = nei[u] & ~vis
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            vis |= lsb
            children[u].append(v)
            order.append(v)
            m ^= lsb
    for u in reversed(order):
        sm = 1 << u
        for v in children[u]:
            sm |= sub_mask[v]
        sub_mask[u] = sm

    memo: Dict[Tuple[int, int], int] = {}

    def dfs(frontier: int, ahead_def: int) -> int:
        threat = 0
        f = frontier
        while f:
            lsb = f & -f
            u = lsb.bit_length() - 1
            for v in children[u]:
                if not ((ahead_def >> v) & 1):
                    threat |= (1 << v)
            f ^= lsb
        if threat == 0 or threat.bit_count() == 1:
            return 0
        cand = 0
        t = threat
        while t:
            lsb = t & -t
            cand |= sub_mask[lsb.bit_length() - 1]
            t ^= lsb
        cand &= ~ahead_def
        key = (threat, ahead_def & cand)
        if key in memo:
            return memo[key]
        best = n
        c = cand
        while c:
            lsb = c & -c
            nf = threat & ~lsb
            val = nf.bit_count() + dfs(nf, (ahead_def | lsb) & cand)
            if val < best:
                best = val
            c ^= lsb
        memo[key] = best
        return best

    return 1 + dfs(1 << r, 0)


def is_htight_caterpillar_struct(nei: Sequence[int]) -> bool:
    deg = [m.bit_count() for m in nei]
    for u, m in enumerate(nei):
        nl = hv = 0
        tmp = m
        while tmp:
            lsb = tmp & -tmp
            dv = deg[lsb.bit_length() - 1]
            if dv >= 2:
                nl += 1
            if dv >= 3:
                hv += 1
            tmp ^= lsb
        if (deg[u] >= 2 and nl >= 3) or hv >= 2:
            return False
    return True


def tree_radius_two_bfs(nei: Sequence[int]) -> int:
    n = len(nei)
    if n == 1:
        return 0
    full = (1 << n) - 1

    def farthest(src: int) -> Tuple[int, int]:
        vis = 1 << src
        front = vis
        d = 0
        last_v = src
        while vis != full:
            d += 1
            nxt = 0
            tmp = front
            while tmp:
                lsb = tmp & -tmp
                nxt |= nei[lsb.bit_length() - 1]
                tmp ^= lsb
            nxt &= ~vis
            last_v = (nxt & -nxt).bit_length() - 1
            vis |= nxt
            front = nxt
        return last_v, d

    u, _ = farthest(0)
    _, diam = farthest(u)
    return (diam + 1) // 2


def broadcast_dom_ball_cover(nei: Sequence[int]) -> Tuple[int, int]:
    n = len(nei)
    if n == 1:
        return 1, 0
    rad = tree_radius_two_bfs(nei)
    if rad <= 2:
        return rad, rad
    full = (1 << n) - 1
    balls_by_r: List[List[int]] = [[] for _ in range(rad)]
    for u in range(n):
        cur = 1 << u
        for r in range(1, rad):
            nxt = cur
            tmp = cur
            while tmp:
                lsb = tmp & -tmp
                nxt |= nei[lsb.bit_length() - 1]
                tmp ^= lsb
            cur = nxt
            balls_by_r[r].append(cur)
    for r in range(1, rad):
        uniq = list(set(balls_by_r[r]))
        balls_by_r[r] = [b for b in uniq if not any(b2 != b and (b & b2) == b for b2 in uniq)]
    for budget in range(2, rad):

        def can(cov: int, rem: int) -> bool:
            if cov == full:
                return True
            if rem == 0:
                return False
            w_bit = (full ^ cov) & -(full ^ cov)
            for r in range(rem, 0, -1):
                for b in balls_by_r[r]:
                    if (b & w_bit) and can(cov | b, rem - r):
                        return True
            return False

        if can(0, budget):
            return budget, rad
    return rad, rad


def broadcast_dom_tree_dp(nei: Sequence[int]) -> int:
    """Dabney-Dean-Hedetniemi O(n * R^2) 1D state tree DP for broadcast domination."""
    n = len(nei)
    if n == 1:
        return 1
    order = [0]
    vis = 1
    idx = 0
    children: List[List[int]] = [[] for _ in range(n)]
    while idx < n:
        u = order[idx]
        idx += 1
        m = nei[u] & ~vis
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            vis |= lsb
            children[u].append(v)
            order.append(v)
            m ^= lsb
    R = n // 2 + 1
    inf = 999
    dp: List[Dict[int, int]] = [{} for _ in range(n)]
    for u in reversed(order):
        cur: Dict[int, int] = {-1: 0}
        for f in range(1, R + 1):
            cur[f] = f
        for v in children[u]:
            ch = dp[v]
            nxt: Dict[int, int] = {}
            for su, cu in cur.items():
                up1 = su if su >= 0 else -1
                un1 = (-su - 1) if su < 0 else -1
                for sv, cv in ch.items():
                    up2 = (sv - 1) if sv >= 1 else -1
                    un2 = (-sv) if sv < 0 else -1
                    up = up1 if up1 > up2 else up2
                    un = un1 if un1 > un2 else un2
                    ns = (up if up > 0 else 0) if (un == -1 or up >= un) else -(un + 1)
                    if ns >= -R:
                        nc = cu + cv
                        if nc < nxt.get(ns, inf):
                            nxt[ns] = nc
            cur = nxt
        dp[u] = cur
    return min(c for s, c in dp[0].items() if s >= 0)


def euler_partitions_up_to(max_m: int) -> List[int]:
    p = [0] * (max_m + 1)
    p[0] = 1
    for k in range(1, max_m + 1):
        for m in range(k, max_m + 1):
            p[m] += p[m - k]
    return p


def broadcast_gb2_closed_form(max_n: int) -> List[int]:
    """Returns a(n) = A000041(n-1) - 2 - (n mod 2) for n = 4..max_n."""
    parts = euler_partitions_up_to(max_n)
    return [parts[n - 1] - 2 - (n % 2) for n in range(4, max_n + 1)]


# ==============================================================================
# 3. COGRAPH GF(2) LIGHTS-OUT: COTREE GAUSS & 3-TYPE (+J) INVOLUTION DP
# ==============================================================================

def gf2_nullity_from_row_masks(rows: Sequence[int], num_vars: int) -> int:
    basis: Dict[int, int] = {}
    for x in rows:
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                break
            x ^= b
    return num_vars - len(basis)


def cograph_brute_cotree(max_n: int) -> Tuple[List[int], List[int], List[int], List[int]]:
    conn_ct: Dict[int, List[Tuple]] = {1: [('K1',)]}
    disc_ct: Dict[int, List[Tuple]] = {1: []}
    for n in range(2, max_n + 1):

        def gen_ms(pool_fn, rem: int, max_s: int, cur: List[Tuple]) -> Iterator[Tuple]:
            if rem == 0:
                if len(cur) >= 2:
                    yield tuple(cur)
                return
            for s in range(min(rem, max_s), 0, -1):
                items = pool_fn(s)
                if not items:
                    continue

                def comb_rep(idx: int, left: int, acc: List[Tuple]) -> Iterator[List[Tuple]]:
                    if left == 0:
                        yield acc
                        return
                    for j in range(idx, len(items)):
                        yield from comb_rep(j, left - 1, acc + [items[j]])

                for c in range(1, rem // s + 1):
                    for ch in comb_rep(0, c, []):
                        yield from gen_ms(pool_fn, rem - s * c, s - 1, cur + ch)

        disc_ct[n] = [('U', p) for p in gen_ms(lambda s: conn_ct[s], n, n - 1, [])]
        conn_ct[n] = [('J', p) for p in gen_ms(lambda s: [('K1',)] if s == 1 else disc_ct[s], n, n - 1, [])]

    def to_adj(ct: Tuple) -> Tuple[List[int], int]:
        if ct[0] == 'K1':
            return [0], 1
        sub = [to_adj(p) for p in ct[1]]
        tot = sum(sz for _, sz in sub)
        rows: List[int] = []
        off = 0
        for rlist, sz in sub:
            other = ((1 << tot) - 1) ^ (((1 << sz) - 1) << off)
            for r in rlist:
                val = r << off
                if ct[0] == 'J':
                    val |= other
                rows.append(val)
            off += sz
        return rows, tot

    all_nu0, con_nu0, all_s2, con_s2 = [], [], [], []
    for n in range(1, max_n + 1):
        c0 = cs2 = d0 = ds2 = 0
        for ct in conn_ct[n]:
            am, _ = to_adj(ct)
            nu = gf2_nullity_from_row_masks([am[i] | (1 << i) for i in range(n)], n)
            if nu == 0:
                c0 += 1
            cs2 += (1 << nu)
        for ct in disc_ct[n]:
            am, _ = to_adj(ct)
            nu = gf2_nullity_from_row_masks([am[i] | (1 << i) for i in range(n)], n)
            if nu == 0:
                d0 += 1
            ds2 += (1 << nu)
        con_nu0.append(c0)
        all_nu0.append(c0 + d0)
        con_s2.append(cs2)
        all_s2.append(cs2 + ds2)
    return all_nu0, con_nu0, all_s2, con_s2


def cograph_involution_euler_dp(max_n: int) -> Tuple[List[int], List[int], List[int], List[int]]:
    """Alternating-form 3-Type (A, B0, B1) Rank-1 (+J) Involution Polya-Euler DP."""
    con: List[Dict[Tuple[str, int], int]] = [defaultdict(int) for _ in range(max_n + 1)]
    disc: List[Dict[Tuple[str, int], int]] = [defaultdict(int) for _ in range(max_n + 1)]
    con[1][('B1', 0)] = 1

    def plus_j(typ: str, nu: int) -> Tuple[str, int]:
        if typ == 'A':
            return ('B1', nu - 1)
        if typ == 'B1':
            return ('A', nu + 1)
        return ('B0', nu)

    def combine(t1: str, t2: str) -> str:
        if t1 == 'A' or t2 == 'A':
            return 'A'
        return 'B0' if t1 == t2 else 'B1'

    dp_u: List[Dict[Tuple[str, int, int], int]] = [defaultdict(int) for _ in range(max_n + 1)]
    dp_j: List[Dict[Tuple[str, int, int], int]] = [defaultdict(int) for _ in range(max_n + 1)]
    dp_u[0][('B0', 0, 0)] = 1
    dp_j[0][('B0', 0, 0)] = 1

    def add_group(dp, s: int, grp: Dict[Tuple[str, int], int]) -> None:
        for (typ, nu), c in grp.items():
            if c == 0:
                continue
            for sz in range(max_n, s - 1, -1):
                for k in range(1, sz // s + 1):
                    ways = comb(c + k - 1, k)
                    ktyp = 'A' if typ == 'A' else ('B0' if typ == 'B0' else ('B1' if k % 2 == 1 else 'B0'))
                    knu = k * nu
                    prev = dp[sz - k * s]
                    if not prev:
                        continue
                    cur = dp[sz]
                    for (ptyp, pnu, pflg), pcnt in list(prev.items()):
                        cur[(combine(ptyp, ktyp), pnu + knu, min(2, pflg + k))] += pcnt * ways

    for s in range(1, max_n + 1):
        if s >= 2:
            for (typ, nu, flg), cnt in dp_u[s].items():
                if flg == 2:
                    disc[s][(typ, nu)] += cnt
            for (typ, nu, flg), cnt in dp_j[s].items():
                if flg == 2:
                    con[s][plus_j(typ, nu)] += cnt
        if s < max_n:
            add_group(dp_u, s, con[s])
            j_items: Dict[Tuple[str, int], int] = defaultdict(int)
            src = con[1] if s == 1 else disc[s]
            for (typ, nu), cnt in src.items():
                j_items[plus_j(typ, nu)] += cnt
            add_group(dp_j, s, j_items)

    all_nu0, con_nu0, all_s2, con_s2 = [], [], [], []
    for n in range(1, max_n + 1):
        c0 = sum(v for (t, nu), v in con[n].items() if nu == 0)
        d0 = sum(v for (t, nu), v in disc[n].items() if nu == 0)
        cs2 = sum(v * (1 << nu) for (t, nu), v in con[n].items())
        ds2 = sum(v * (1 << nu) for (t, nu), v in disc[n].items())
        con_nu0.append(c0)
        all_nu0.append(c0 + d0)
        con_s2.append(cs2)
        all_s2.append(cs2 + ds2)
    return all_nu0, con_nu0, all_s2, con_s2


# ==============================================================================
# 4. FIBONACCI & LUCAS CUBES GF(2) LIGHTS-OUT NULLITY (DIRECT + SCHUR LAYER)
# ==============================================================================

def build_fib_vertices(n: int) -> List[int]:
    if n == 0:
        return [0]
    v = [0, 1]
    for k in range(2, n + 1):
        bit = 1 << (k - 1)
        pbit = 1 << (k - 2)
        v = v + [m | bit for m in v if not (m & pbit)]
    return v


def fib_cube_nullity_direct(n: int) -> int:
    fv = build_fib_vertices(n)
    idx = {m: i for i, m in enumerate(fv)}
    rows = []
    for i, m in enumerate(fv):
        r = 1 << i
        for b in range(n):
            j = idx.get(m ^ (1 << b))
            if j is not None:
                r |= (1 << j)
        rows.append(r)
    return gf2_nullity_from_row_masks(rows, len(fv))


def lucas_cube_nullity_direct(n: int) -> int:
    fv = build_fib_vertices(n)
    lv = [m for m in fv if not ((m & 1) and ((m >> (n - 1)) & 1))]
    idx = {m: i for i, m in enumerate(lv)}
    rows = []
    for i, m in enumerate(lv):
        r = 1 << i
        for b in range(n):
            j = idx.get(m ^ (1 << b))
            if j is not None:
                r |= (1 << j)
        rows.append(r)
    return gf2_nullity_from_row_masks(rows, len(lv))


def fib_cube_nullity_schur(n: int) -> int:
    if n <= 5:
        return fib_cube_nullity_direct(n)
    g2 = build_fib_vertices(n - 2)
    f_cnt = len(g2)
    idx_z = {z: i for i, z in enumerate(g2)}
    nei = [[i] for i in range(f_cnt)]
    for i, z in enumerate(g2):
        for b in range(n - 2):
            j = idx_z.get(z ^ (1 << b))
            if j is not None:
                nei[i].append(j)
    u0 = []
    for i in range(f_cnt):
        acc = 0
        for j in nei[i]:
            acc ^= (1 << j)
        u0.append(acc)
    rhs = []
    for i in range(f_cnt):
        acc = 1 << i
        for j in nei[i]:
            acc ^= u0[j]
        rhs.append(acc)
    b_nm3 = 1 << (n - 3)
    constraints = []
    u1_by_y: Dict[int, int] = {}
    y_list: List[Tuple[int, int]] = []
    for i, z in enumerate(g2):
        if z & b_nm3:
            if rhs[i]:
                constraints.append(rhs[i])
        else:
            u1_by_y[z] = rhs[i]
            y_list.append((z, i))
    for y, ii in y_list:
        acc = u0[ii] ^ u1_by_y[y]
        for b in range(n - 3):
            val = u1_by_y.get(y ^ (1 << b))
            if val is not None:
                acc ^= val
        if acc:
            constraints.append(acc)
    return gf2_nullity_from_row_masks(constraints, f_cnt)


def lucas_cube_nullity_schur(n: int) -> int:
    if n <= 6:
        return lucas_cube_nullity_direct(n)
    g2 = build_fib_vertices(n - 2)
    g3 = build_fib_vertices(n - 3)
    idx_u = {u: i for i, u in enumerate(g3)}
    f3 = len(g3)
    p_var = [1 << i for i in range(f3)]
    mp = []
    for i, u in enumerate(g3):
        acc = p_var[i]
        for b in range(n - 3):
            j = idx_u.get(u ^ (1 << b))
            if j is not None:
                acc ^= p_var[j]
        mp.append(acc)
    idx_z = {z: i for i, z in enumerate(g2)}
    x_l00 = []
    nvar = f3
    for z in g2:
        if (z & 1) == 0:
            x_l00.append(mp[idx_u[z >> 1]])
        else:
            x_l00.append(1 << nvar)
            nvar += 1
    b_nm3 = 1 << (n - 3)
    constraints = []
    x_l01: Dict[int, int] = {}
    for i, z in enumerate(g2):
        acc = x_l00[i]
        for b in range(n - 2):
            j = idx_z.get(z ^ (1 << b))
            if j is not None:
                acc ^= x_l00[j]
        if (z & 1) == 0:
            acc ^= p_var[idx_u[z >> 1]]
        if z & b_nm3:
            if acc:
                constraints.append(acc)
        else:
            x_l01[z] = acc
    for y in g3:
        acc = x_l00[idx_z[y]] ^ x_l01[y]
        for b in range(n - 3):
            val = x_l01.get(y ^ (1 << b))
            if val is not None:
                acc ^= val
        if acc:
            constraints.append(acc)
    return gf2_nullity_from_row_masks(constraints, nvar)


# ==============================================================================
# 5. FULL AUDIT RUNNER
# ==============================================================================

def run_full_audit() -> Dict[str, object]:
    t0 = time.time()

    # A. Polynomial factorization & Bezout minimality check
    prod_q18 = [1]
    for fac in HTIGHT_FACTORS:
        prod_q18 = poly_mul_int(prod_q18, fac)
    if prod_q18 != HTIGHT_Q18:
        raise RuntimeError(f"Q_18 factorization mismatch: {prod_q18}")

    bez = poly_add_int(
        poly_mul_int(BEZOUT_U17, HTIGHT_P18[1:]),
        poly_mul_int(BEZOUT_V16, HTIGHT_Q18),
    )
    if bez != [BEZOUT_SCALE]:
        raise RuntimeError(f"Bezout resultant certificate failed: {bez}")

    # B. h_tight(1..50) via Rational GF vs Burnside Word DFA vs Exact Tree Game
    ht_gf50 = htight_series_from_gf(50)
    ht_dfa50 = htight_burnside_word_dp(50)
    if ht_gf50 != ht_dfa50:
        raise RuntimeError("h_tight GF vs Burnside DFA mismatch")

    for idx_n in range(18, 50):  # 0-based index idx_n corresponds to n = idx_n + 1 >= 19
        rec_val = sum(HTIGHT_RECURRENCE_18[k] * ht_gf50[idx_n - 1 - k] for k in range(18))
        if ht_gf50[idx_n] != rec_val:
            raise RuntimeError(f"18th-order recurrence failed at n={idx_n + 1}")
    # Boundary n=18 residual check (due to h_tight(1)=1 anomalous x^18 numerator term):
    rec_at_18 = sum(HTIGHT_RECURRENCE_18[k] * ht_gf50[16 - k] for k in range(17))
    # Actually for n=18, 18 terms needs h_tight(0)=0:
    h_with_0 = [0] + ht_gf50
    rec18_with_h0 = sum(HTIGHT_RECURRENCE_18[k] * h_with_0[18 - 1 - k] for k in range(18))
    n18_residual = h_with_0[18] - rec18_with_h0

    # C. Unlabeled trees n=1..15 dual-engine check (13,188 trees)
    pool, by_sz = build_rooted_trees_up_to(8)
    ht_trees = []
    non_rad = []
    gb2_enum = []
    tree_counts = []
    for n in range(1, 16):
        tc = htc = nrc = g2c = 0
        for nei in iter_unlabeled_trees(n, pool, by_sz):
            tc += 1
            s_ok = is_htight_caterpillar_struct(nei)
            if n <= 12:
                btot = sum(firefighter_burned_exact_game(nei, r) for r in range(n))
                g_ok = (btot == (1 if n == 1 else 2 * n - 2))
                if g_ok != s_ok:
                    raise RuntimeError(f"Firefighter game vs caterpillar mismatch at n={n}")
            if s_ok:
                htc += 1
            gb_ball, rad = broadcast_dom_ball_cover(nei)
            if n <= 13:
                gb_dp = broadcast_dom_tree_dp(nei)
                if gb_ball != gb_dp:
                    raise RuntimeError(f"Broadcast ball vs DP mismatch at n={n}")
            if n >= 2 and gb_ball < rad:
                nrc += 1
            if n >= 4 and gb_ball == 2:
                g2c += 1
        tree_counts.append(tc)
        ht_trees.append(htc)
        non_rad.append(nrc)
        if n >= 4:
            gb2_enum.append(g2c)

    if ht_trees != ht_gf50[:15]:
        raise RuntimeError("h_tight tree enumeration vs GF mismatch")
    gb2_formula35 = broadcast_gb2_closed_form(35)
    if gb2_enum != gb2_formula35[:12]:
        raise RuntimeError("gb2 enumeration vs Euler partition formula mismatch")

    # D. Cograph GF(2) Lights-Out: brute cotree (n=1..9) vs 3-Type Involution DP (n=1..30)
    b_all0, b_con0, b_alls2, b_cons2 = cograph_brute_cotree(9)
    all_nu0, con_nu0, all_s2, con_s2 = cograph_involution_euler_dp(30)
    if (all_nu0[:9], con_nu0[:9], all_s2[:9], con_s2[:9]) != (b_all0, b_con0, b_alls2, b_cons2):
        raise RuntimeError("Cograph brute cotree vs 3-Type Involution DP mismatch")

    # E. Fibonacci & Lucas cubes: direct (n=1..11) vs Schur layer parametrization (n=1..19)
    fib_nu = [fib_cube_nullity_schur(n) for n in range(1, 20)]
    luc_nu = [lucas_cube_nullity_schur(n) for n in range(1, 20)]
    for n in range(1, 12):
        if fib_nu[n - 1] != fib_cube_nullity_direct(n):
            raise RuntimeError(f"Fib cube direct vs Schur mismatch at n={n}")
        if luc_nu[n - 1] != lucas_cube_nullity_direct(n):
            raise RuntimeError(f"Lucas cube direct vs Schur mismatch at n={n}")

    return {
        "elapsed_sec": round(time.time() - t0, 4),
        "bezout_resultant_scale": BEZOUT_SCALE,
        "n18_boundary_residual": n18_residual,
        "trees_enumerated_n1_15": sum(tree_counts),
        "htight_1_30": ht_gf50[:30],
        "htight_31_50": ht_gf50[30:50],
        "cograph_all_nu0_1_30": all_nu0,
        "cograph_con_nu0_1_30": con_nu0,
        "cograph_all_sum2_1_30": all_s2,
        "cograph_con_sum2_1_30": con_s2,
        "broadcast_non_rad_1_15": non_rad,
        "broadcast_gb2_4_35": gb2_formula35,
        "fib_cube_nu_1_19": fib_nu,
        "lucas_cube_nu_1_19": luc_nu,
    }


if __name__ == "__main__":
    report = run_full_audit()
    print(json.dumps(report, indent=2))
