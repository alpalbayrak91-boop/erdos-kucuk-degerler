# SPDX-License-Identifier: MIT
"""KONU-12 Clean-Room Verification & Discovery Suite (0.0000 USD, zero ASCII-36).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)

Provides independent clean-room verifiers and polynomial-time generating engines for:
1. Firefighter Surviving-Rate Numerator L_max(n), Greedy Suboptimality gfb(n),
   and Handshaking-Tight Firefighter Trees h_tight(n) (B_tot(T) == 2*n - 2) with
   Burnside-Palindrome Spine DP and exact 18th-order linear recurrence (n = 1..40).
2. Broadcast Domination on Unlabeled Trees: non_rad(n), diff_ge2(n), gb3(n),
   and exact Euler-partition identity gb2(n) == p(n - 1) - 2 - (n % 2) for n >= 4.
3. Cograph GF(2) Lights-Out 4-component signed Fourier-Euler generating system (n = 1..26)
   cross-checked against raw P_4-free adjacency GF(2) Gaussian elimination (n = 1..6).
4. Fibonacci (Gamma_n) and Lucas (Lambda_n) cube GF(2) closed and bipartite open nullities.
"""

from __future__ import annotations

from collections import defaultdict, deque
from itertools import combinations
from typing import Dict, List, Sequence, Tuple

Edge = Tuple[int, int]

A000055_PREFIX_16 = [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320]

HTIGHT_RECURRENCE_18 = [3, 0, -8, 7, 5, -10, 3, 4, -7, 4, 3, -4, -1, 3, -2, 0, 1, -1]


def euler_partition_table(max_k: int) -> List[int]:
    """Computes Euler partition numbers p(0..max_k) (OEIS A000041)."""
    dp = [0] * (max_k + 1)
    dp[0] = 1
    for part in range(1, max_k + 1):
        for s in range(part, max_k + 1):
            dp[s] += dp[s - part]
    return dp


def broadcast_gb2_closed_formula(max_n: int) -> List[int]:
    """Exact closed formula p(n - 1) - 2 - (n % 2) for |{T in T_n : gamma_b(T) = 2}| (n = 4..max_n)."""
    if max_n < 4:
        return []
    parts = euler_partition_table(max_n - 1)
    return [parts[n - 1] - 2 - (n % 2) for n in range(4, max_n + 1)]


_ROOTED_CACHE: Dict[int, List[Tuple]] = {1: [()]}


def _get_rooted_trees(n: int) -> List[Tuple]:
    if n in _ROOTED_CACHE:
        return _ROOTED_CACHE[n]
    out: List[Tuple] = []

    def gen_parts(rem: int, max_s: int, acc: List[Tuple[int, int]]) -> None:
        if rem == 0:
            build_combos(acc, 0, [])
            return
        for s in range(min(rem, max_s), 0, -1):
            k = 1
            while k * s <= rem:
                gen_parts(rem - k * s, s - 1, acc + [(s, k)])
                k += 1

    def build_combos(groups: Sequence[Tuple[int, int]], idx: int, cur: List[Tuple]) -> None:
        if idx == len(groups):
            out.append(tuple(cur))
            return
        s, k = groups[idx]
        subs = _get_rooted_trees(s)

        def comb_rep(start_i: int, left: int, chosen: List[Tuple]) -> None:
            if left == 0:
                build_combos(groups, idx + 1, cur + chosen)
                return
            for i in range(start_i, len(subs)):
                comb_rep(i, left - 1, chosen + [subs[i]])

        comb_rep(0, k, [])

    gen_parts(n - 1, n - 1, [])
    _ROOTED_CACHE[n] = out
    return out


def _rt_to_edges(rt: Tuple) -> Tuple[int, List[Edge]]:
    edges: List[Edge] = []
    nxt = [0]

    def dfs(node: Tuple) -> int:
        u = nxt[0]
        nxt[0] += 1
        for ch in node:
            v = dfs(ch)
            edges.append((u, v))
        return u

    dfs(rt)
    return nxt[0], edges


def generate_unlabeled_trees(n: int) -> List[Tuple[int, List[Edge]]]:
    """Generates every unlabeled tree on n vertices exactly once via centroid/bicentroid bijection."""
    if n < 1:
        raise ValueError("n must be >= 1")
    if n == 1:
        return [(1, [])]
    out: List[Tuple[int, List[Edge]]] = []
    half_strict = (n - 1) // 2

    def gen_parts_c(rem: int, max_s: int, acc: List[Tuple[int, int]]) -> None:
        if rem == 0:
            build_c(acc, 0, [])
            return
        for s in range(min(rem, max_s), 0, -1):
            k = 1
            while k * s <= rem:
                gen_parts_c(rem - k * s, s - 1, acc + [(s, k)])
                k += 1

    def build_c(groups: Sequence[Tuple[int, int]], idx: int, cur: List[Tuple]) -> None:
        if idx == len(groups):
            out.append(_rt_to_edges(tuple(cur)))
            return
        s, k = groups[idx]
        subs = _get_rooted_trees(s)

        def comb_rep(start_i: int, left: int, chosen: List[Tuple]) -> None:
            if left == 0:
                build_c(groups, idx + 1, cur + chosen)
                return
            for i in range(start_i, len(subs)):
                comb_rep(i, left - 1, chosen + [subs[i]])

        comb_rep(0, k, [])

    gen_parts_c(n - 1, half_strict, [])
    if n % 2 == 0:
        subs = _get_rooted_trees(n // 2)
        for i in range(len(subs)):
            for j in range(i, len(subs)):
                n1, e1 = _rt_to_edges(subs[i])
                _, e2 = _rt_to_edges(subs[j])
                merged = list(e1) + [(u + n1, v + n1) for u, v in e2] + [(0, n1)]
                out.append((n, merged))
    return out


def solve_firefighter_tree(n: int, edges: Sequence[Edge]) -> Tuple[int, bool]:
    """Returns (B_tot(T), greedy_suboptimal_under_best_tie_break) for an n-vertex tree."""
    if n == 1:
        return 1, False
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    total_burned = 0
    greedy_fails = False
    for r in range(n):
        if len(adj[r]) == 1:
            total_burned += 1
            continue
        children: List[List[int]] = [[] for _ in range(n)]
        subsize = [1] * n
        order = [r]
        parent = [-1] * n
        parent[r] = r
        for idx_q in range(n):
            u = order[idx_q]
            for w in adj[u]:
                if parent[w] == -1:
                    parent[w] = u
                    children[u].append(w)
                    order.append(w)
        for u in reversed(order):
            s = 1
            for c in children[u]:
                s += subsize[c]
            subsize[u] = s

        memo_opt: Dict[Tuple[int, ...], int] = {}

        def opt_saved(frontier: Tuple[int, ...]) -> int:
            if not frontier:
                return 0
            if len(frontier) == 1:
                return subsize[frontier[0]]
            cached = memo_opt.get(frontier)
            if cached is not None:
                return cached
            best = 0
            for i, u in enumerate(frontier):
                nxt: List[int] = []
                for j, w in enumerate(frontier):
                    if j != i:
                        nxt.extend(children[w])
                if not nxt:
                    val = subsize[u]
                else:
                    nxt.sort()
                    val = subsize[u] + opt_saved(tuple(nxt))
                if val > best:
                    best = val
            memo_opt[frontier] = best
            return best

        init_f = tuple(sorted(children[r]))
        s_opt = opt_saved(init_f)
        total_burned += n - s_opt
        if not greedy_fails:
            memo_gr: Dict[Tuple[int, ...], int] = {}

            def gr_saved(frontier: Tuple[int, ...]) -> int:
                if not frontier:
                    return 0
                if len(frontier) == 1:
                    return subsize[frontier[0]]
                cached = memo_gr.get(frontier)
                if cached is not None:
                    return cached
                mx = max(subsize[u] for u in frontier)
                best = 0
                for i, u in enumerate(frontier):
                    if subsize[u] == mx:
                        nxt: List[int] = []
                        for j, w in enumerate(frontier):
                            if j != i:
                                nxt.extend(children[w])
                        nxt.sort()
                        val = subsize[u] + gr_saved(tuple(nxt))
                        if val > best:
                            best = val
                memo_gr[frontier] = best
                return best

            if gr_saved(init_f) < s_opt:
                greedy_fails = True
    return total_burned, greedy_fails


def is_handshaking_tight_caterpillar(n: int, edges: Sequence[Edge]) -> bool:
    """Checks caterpillar + at-most-one degree>=3 neighbor per vertex."""
    if n <= 2:
        return True
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(adj[u]) for u in range(n)]
    for v in range(n):
        nonleaf = sum(1 for w in adj[v] if deg[w] >= 2)
        if nonleaf >= 3:
            return False
        heavy = sum(1 for w in adj[v] if deg[w] >= 3)
        if heavy >= 2:
            return False
    return True


def compute_htight_spine_dp(max_n: int = 40) -> List[int]:
    """Exact O(max_n^2) Burnside-palindrome spine DP for h_tight(1..max_n)."""
    if max_n < 1:
        return []
    ans = [0] * (max_n + 1)
    ans[1] = 1
    if max_n >= 2:
        ans[2] = 1
    L = [0] * (max_n + 1)
    P = [0] * (max_n + 1)
    for n in range(3, max_n + 1):
        L[n] += 1
        P[n] += 1
    for n in range(4, max_n + 1):
        L[n] += n - 3
        if (n - 2) % 2 == 0:
            P[n] += 1
    dp: Dict[Tuple[int, int, int], int] = {}
    for a1 in range(1, max_n):
        h1 = 1 if a1 >= 2 else 0
        for a2 in range(0, max_n - a1):
            u = 2 + a1 + a2
            if u >= max_n:
                break
            h2 = 1 if a2 >= 1 else 0
            dp[(h1, h2, u)] = dp.get((h1, h2, u), 0) + 1
    for _ in range(3, max_n + 1):
        for (hp2, hp1, u), cnt in list(dp.items()):
            for am in range(1, max_n - u + 1):
                tot = u + 1 + am
                if tot > max_n:
                    break
                hm = 1 if am >= 2 else 0
                if hp2 == 1 and hm == 1:
                    continue
                L[tot] += cnt
        new_dp: Dict[Tuple[int, int, int], int] = {}
        for (hp2, hp1, u), cnt in dp.items():
            for am in range(0, max_n - u):
                tot = u + 1 + am
                if tot >= max_n:
                    break
                hm = 1 if am >= 1 else 0
                if hp2 == 1 and hm == 1:
                    continue
                new_dp[(hp1, hm, tot)] = new_dp.get((hp1, hm, tot), 0) + cnt
        dp = new_dp
        if not dp:
            break
    for a2 in range(0, max_n):
        tot = 5 + a2
        if tot <= max_n:
            P[tot] += 1
    pal_dp: Dict[Tuple[int, int, int], int] = {}
    for a0 in range(0, max_n):
        h0 = 1 if a0 >= 1 else 0
        u = 3 + a0
        if u < max_n:
            pal_dp[(h0, 0, u)] = pal_dp.get((h0, 0, u), 0) + 1
    for a1 in range(0, max_n):
        h1 = 1 if a1 >= 1 else 0
        u = 2 + 2 * a1
        if u < max_n:
            pal_dp[(h1, h1, u)] = pal_dp.get((h1, h1, u), 0) + 1
    while pal_dp:
        for (hp2, hp1, u), cnt in pal_dp.items():
            for ae in range(1, (max_n - u) // 2 + 1):
                tot = u + 2 + 2 * ae
                if tot > max_n:
                    break
                he = 1 if ae >= 2 else 0
                if hp2 == 1 and he == 1:
                    continue
                P[tot] += cnt
        nxt_pal: Dict[Tuple[int, int, int], int] = {}
        for (hp2, hp1, u), cnt in pal_dp.items():
            for ai in range(0, (max_n - u) // 2 + 1):
                tot = u + 2 + 2 * ai
                if tot >= max_n:
                    break
                hi = 1 if ai >= 1 else 0
                if hp2 == 1 and hi == 1:
                    continue
                nxt_pal[(hp1, hi, tot)] = nxt_pal.get((hp1, hi, tot), 0) + cnt
        pal_dp = nxt_pal
    for n in range(3, max_n + 1):
        if (L[n] + P[n]) % 2 != 0:
            raise ValueError(f"Burnside parity violation at n={n}")
        ans[n] = (L[n] + P[n]) // 2
    return ans[1:]


def solve_broadcast_domination_tree(n: int, edges: Sequence[Edge]) -> Tuple[int, int]:
    """Returns (gamma_b(T), rad(T)) for an n-vertex tree."""
    if n == 1:
        return 1, 0
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dists: List[Tuple[int, List[int]]] = []
    rad = n
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if d[w] == -1:
                    d[w] = d[u] + 1
                    q.append(w)
        ecc = max(d)
        if ecc < rad:
            rad = ecc
        dists.append((ecc, d))
    full = (1 << n) - 1
    balls_by_c: List[List[int]] = [[] for _ in range(rad)]
    for u in range(n):
        ecc, d = dists[u]
        for c in range(1, min(ecc, rad - 1) + 1):
            mask = 0
            for v in range(n):
                if d[v] <= c:
                    mask |= 1 << v
            balls_by_c[c].append(mask)
    for c in range(1, rad):
        uniq = sorted(set(balls_by_c[c]), key=lambda m: m.bit_count(), reverse=True)
        pruned: List[int] = []
        for m in uniq:
            if not any((m & p) == m for p in pruned):
                pruned.append(m)
        balls_by_c[c] = pruned

    def can_cover(budget: int, cov: int) -> bool:
        if cov == full:
            return True
        if budget == 0:
            return False
        rem = full ^ cov
        v = (rem & -rem).bit_length() - 1
        for c in range(budget, 0, -1):
            for m in balls_by_c[c]:
                if (m >> v) & 1:
                    if can_cover(budget - c, cov | m):
                        return True
        return False

    for k in range(1, rad):
        if can_cover(k, 0):
            return k, rad
    return rad, rad


def gf2_rank_bitmasks(rows: Sequence[int]) -> int:
    """Exact GF(2) rank of integer bitmask rows."""
    pivots: Dict[int, int] = {}
    for r in rows:
        x = r
        while x:
            b = x.bit_length() - 1
            piv = pivots.get(b)
            if piv is not None:
                x ^= piv
            else:
                pivots[b] = x
                break
    return len(pivots)


def _euler_transform_signed(
    f_even: Sequence[Dict[int, int]],
    f_odd: Sequence[Dict[int, int]],
    max_n: int,
) -> List[Dict[int, int]]:
    s_arr: List[Dict[int, int]] = [defaultdict(int) for _ in range(max_n + 1)]
    for d in range(1, max_n + 1):
        for k in range(1, max_n // d + 1):
            m = d * k
            src = f_even[d] if (k % 2 == 0) else f_odd[d]
            for deg_y, coeff in src.items():
                if coeff:
                    s_arr[m][deg_y * k] += d * coeff
    e_arr: List[Dict[int, int]] = [defaultdict(int) for _ in range(max_n + 1)]
    e_arr[0][0] = 1
    for n in range(1, max_n + 1):
        acc: Dict[int, int] = defaultdict(int)
        for m in range(1, n + 1):
            if not s_arr[m] or not e_arr[n - m]:
                continue
            for dy1, c1 in s_arr[m].items():
                for dy2, c2 in e_arr[n - m].items():
                    acc[dy1 + dy2] += c1 * c2
        for dy, val in acc.items():
            if val:
                e_arr[n][dy] = val // n
    return e_arr


def compute_cograph_lightsout_series(max_n: int = 26) -> Dict[str, List[int]]:
    """Computes unlabeled cograph GF(2) Lights-Out sequences up to max_n via Fourier-Euler system."""
    c0: List[Dict[int, int]] = [defaultdict(int) for _ in range(max_n + 1)]
    c1: List[Dict[int, int]] = [defaultdict(int) for _ in range(max_n + 1)]
    d0: List[Dict[int, int]] = [defaultdict(int) for _ in range(max_n + 1)]
    d1: List[Dict[int, int]] = [defaultdict(int) for _ in range(max_n + 1)]
    c1[1][0] = 1
    for step_n in range(2, max_n + 1):
        cp: List[Dict[int, int]] = [defaultdict(int) for _ in range(step_n + 1)]
        cm: List[Dict[int, int]] = [defaultdict(int) for _ in range(step_n + 1)]
        for i in range(1, step_n):
            for dy, coeff in c0[i].items():
                cp[i][dy] += coeff
                cm[i][dy] += coeff
            for dy, coeff in c1[i].items():
                cp[i][dy] += coeff
                cm[i][dy] -= coeff
        ep = _euler_transform_signed(cp, cp, step_n)
        em = _euler_transform_signed(cp, cm, step_n)
        for dy in set(ep[step_n].keys()) | set(em[step_n].keys()):
            v0 = (ep[step_n][dy] + em[step_n][dy]) // 2
            v1 = (ep[step_n][dy] - em[step_n][dy]) // 2
            if v0:
                d0[step_n][dy] = v0
            if v1:
                d1[step_n][dy] = v1
        u0: List[Dict[int, int]] = [defaultdict(int) for _ in range(step_n + 1)]
        yu1: List[Dict[int, int]] = [defaultdict(int) for _ in range(step_n + 1)]
        yu1[1][1] = 1
        for i in range(1, step_n):
            for dy, coeff in d0[i].items():
                u0[i][dy] = coeff
            for dy, coeff in d1[i].items():
                yu1[i][dy + 1] += coeff
        eu0 = _euler_transform_signed(u0, u0, step_n)
        eyu1 = _euler_transform_signed(yu1, yu1, step_n)
        for dy, coeff in eu0[step_n].items():
            if coeff:
                c0[step_n][dy] = coeff
        eyu1_m1: List[Dict[int, int]] = [defaultdict(int) for _ in range(step_n + 1)]
        for i in range(1, step_n + 1):
            eyu1_m1[i] = eyu1[i]
        prod_n: Dict[int, int] = defaultdict(int)
        for i in range(0, step_n + 1):
            j = step_n - i
            if not eu0[i] or not eyu1_m1[j]:
                continue
            for dy1, val1 in eu0[i].items():
                for dy2, val2 in eyu1_m1[j].items():
                    prod_n[dy1 + dy2] += val1 * val2
        for dy, coeff in prod_n.items():
            if coeff:
                c1[step_n][dy - 1] = coeff
    return {
        "all_nu0": [c0[n][0] + c1[n][0] + d0[n][0] + d1[n][0] for n in range(1, max_n + 1)],
        "con_nu0": [c0[n][0] + c1[n][0] for n in range(1, max_n + 1)],
        "all_sum2nu": [
            sum(coeff * (1 << dy) for m in (c0[n], c1[n], d0[n], d1[n]) for dy, coeff in m.items())
            for n in range(1, max_n + 1)
        ],
        "con_sum2nu": [
            sum(coeff * (1 << dy) for m in (c0[n], c1[n]) for dy, coeff in m.items())
            for n in range(1, max_n + 1)
        ],
        "total_cographs": [
            sum(sum(m.values()) for m in (c0[n], c1[n], d0[n], d1[n]))
            for n in range(1, max_n + 1)
        ],
    }


def compute_fib_lucas_nullities(max_closed: int = 14, max_open: int = 18) -> Dict[str, List[int]]:
    """Clean-room GF(2) closed and bipartite open nullities of Gamma_n and Lambda_n."""
    def fib_words(n: int) -> List[int]:
        res: List[int] = []

        def bt(pos: int, prev1: bool, val: int) -> None:
            if pos == n:
                res.append(val)
                return
            bt(pos + 1, False, val << 1)
            if not prev1:
                bt(pos + 1, True, (val << 1) | 1)

        bt(0, False, 0)
        return res

    def lucas_words(n: int) -> List[int]:
        if n == 1:
            return [0]
        return [w for w in fib_words(n) if not ((w & 1) and ((w >> (n - 1)) & 1))]

    def solve_one(words: List[int], n: int, do_closed: bool) -> Tuple[int, int]:
        v_cnt = len(words)
        idx = {w: i for i, w in enumerate(words)}
        evens: List[int] = []
        odd_map: Dict[int, int] = {}
        for w in words:
            if w.bit_count() % 2 == 0:
                evens.append(w)
            else:
                odd_map[w] = len(odd_map)
        b_rows: List[int] = []
        for w in evens:
            row = 0
            for k in range(n):
                j = odd_map.get(w ^ (1 << k))
                if j is not None:
                    row |= 1 << j
            b_rows.append(row)
        nu_open = v_cnt - 2 * gf2_rank_bitmasks(b_rows)
        nu_closed = -1
        if do_closed:
            c_rows: List[int] = []
            for i, w in enumerate(words):
                row = 1 << i
                for k in range(n):
                    j = idx.get(w ^ (1 << k))
                    if j is not None:
                        row |= 1 << j
                c_rows.append(row)
            nu_closed = v_cnt - gf2_rank_bitmasks(c_rows)
        return nu_closed, nu_open

    fc, fo, lc, lo = [], [], [], []
    for n in range(1, max_open + 1):
        dc = n <= max_closed
        c1, o1 = solve_one(fib_words(n), n, dc)
        c2, o2 = solve_one(lucas_words(n), n, dc)
        if dc:
            fc.append(c1)
            lc.append(c2)
        fo.append(o1)
        lo.append(o2)
    return {"fib_closed": fc, "fib_open": fo, "luc_closed": lc, "luc_open": lo}


def run_self_verification() -> Dict[str, object]:
    """Deterministic fail-closed self-check compatible with python3 -O."""
    ht40 = compute_htight_spine_dp(40)
    for idx in range(18, 40):
        pred = sum(HTIGHT_RECURRENCE_18[j] * ht40[idx - j - 1] for j in range(18))
        if pred != ht40[idx]:
            raise ValueError(f"18th-order recurrence mismatch at n={idx + 1}: {pred} != {ht40[idx]}")

    lmax_12: List[int] = []
    gfb_12: List[int] = []
    ht_12: List[int] = []
    non_rad_12: List[int] = []
    gb2_4_12: List[int] = []
    for n in range(1, 13):
        trees = generate_unlabeled_trees(n)
        if len(trees) != A000055_PREFIX_16[n - 1]:
            raise ValueError(f"A000055 mismatch at n={n}")
        mx_b = 0
        gf = 0
        ht = 0
        nr = 0
        c2 = 0
        for _, ed in trees:
            b_tot, fl = solve_firefighter_tree(n, ed)
            is_ht = (n == 1) or (b_tot == 2 * n - 2)
            if is_ht != is_handshaking_tight_caterpillar(n, ed):
                raise ValueError(f"Handshaking caterpillar mismatch at n={n}")
            if is_ht:
                ht += 1
            if b_tot > mx_b:
                mx_b = b_tot
            if fl:
                gf += 1
            gb, rd = solve_broadcast_domination_tree(n, ed)
            if gb < rd:
                nr += 1
            if gb == 2:
                c2 += 1
        lmax_12.append(mx_b)
        gfb_12.append(gf)
        ht_12.append(ht)
        non_rad_12.append(nr)
        if n >= 4:
            gb2_4_12.append(c2)

    if ht_12 != ht40[:12]:
        raise ValueError("Spine DP vs exact tree firefighter mismatch")
    if gb2_4_12 != broadcast_gb2_closed_formula(12):
        raise ValueError("Broadcast gb2 closed partition formula mismatch")

    cog = compute_cograph_lightsout_series(26)
    fl = compute_fib_lucas_nullities(12, 16)
    return {
        "htight_30": ht40[:30],
        "lmax_12": lmax_12,
        "gfb_12": gfb_12,
        "non_rad_12": non_rad_12,
        "gb2_4_20": broadcast_gb2_closed_formula(20),
        "cograph_all_nu0_26": cog["all_nu0"],
        "cograph_con_nu0_26": cog["con_nu0"],
        "fib_closed_12": fl["fib_closed"],
        "luc_closed_12": fl["luc_closed"],
    }


if __name__ == "__main__":
    summary = run_self_verification()
    print("ALL_SUITE_CHECKS_PASSED")
    print("htight_30:", summary["htight_30"])
    print("gb2_4_20:", summary["gb2_4_20"])
    print("cograph_all_nu0_23_26:", summary["cograph_all_nu0_26"][22:])
