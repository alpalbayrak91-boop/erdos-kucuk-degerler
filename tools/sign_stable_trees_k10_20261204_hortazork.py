"""Exact enumeration of 1-species sign-stabilizable predator-prey trees (n=1..15).

Implements the Jeffries-Klee-van den Driessche (Canad. J. Math. 29, 1977, 315-326)
necessary and sufficient combinatorial criteria for sign stability of predator-prey
trees (T, R) with |R| = 1:
  1) Color Test (delta): iterative forcing from R (Rules 1 and 2) covers V(T).
  2) Matching Test (epsilon): T has a (V \ R)-complete matching (exact 2-state tree DP).
Cross-verified against exact integer Faddeev-LeVerrier + rational Routh-Hurwitz on n=1..8.
Author metadata: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477.
"""
import json
import time
from fractions import Fraction

A000055_REF = [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741]
A005418_CATERPILLARS = [1, 1, 1, 2, 3, 6, 10, 20, 36, 72, 136, 272, 528, 1056, 2080]


def gen_free_trees(n):
    if n == 1:
        return [[[]]]
    if n == 2:
        return [[[1], [0]]]
    max_r = n // 2
    rooted = {1: [()]}
    for k in range(2, max_r + 1):
        res = []
        all_sub = [(s, t) for s in range(1, k) for t in rooted[s]]

        def build(rem, start_idx, chosen):
            if rem == 0:
                res.append(tuple(chosen))
                return
            for i in range(start_idx, len(all_sub)):
                s, t = all_sub[i]
                if s <= rem:
                    chosen.append(t)
                    build(rem - s, i, chosen)
                    chosen.pop()

        build(k - 1, 0, [])
        rooted[k] = res

    trees = []

    def to_adj(rt):
        adj = []

        def dfs(node):
            u = len(adj)
            adj.append([])
            for ch in node:
                v = dfs(ch)
                adj[u].append(v)
                adj[v].append(u)
            return u

        dfs(rt)
        return adj

    lim = (n - 1) // 2
    all_sub = [(s, t) for s in range(1, lim + 1) for t in rooted[s]]

    def build_c1(rem, start_idx, chosen):
        if rem == 0:
            trees.append(to_adj(tuple(chosen)))
            return
        for i in range(start_idx, len(all_sub)):
            s, t = all_sub[i]
            if s <= rem:
                chosen.append(t)
                build_c1(rem - s, i, chosen)
                chosen.pop()

    build_c1(n - 1, 0, [])
    if n % 2 == 0:
        half = rooted[n // 2]
        m = len(half)
        for i in range(m):
            for j in range(i, m):
                adj1 = to_adj(half[i])
                adj2 = to_adj(half[j])
                off = len(adj1)
                adj = [list(x) for x in adj1] + [[v + off for v in x] for x in adj2]
                adj[0].append(off)
                adj[off].append(0)
                trees.append(adj)
    return trees


def passes_color_test_mask(adj_masks, n, r):
    full = (1 << n) - 1
    B = 1 << r
    while B != full:
        nxt = B
        W = full ^ B
        m = B
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            w = adj_masks[u] & W
            if w and (w & (w - 1)) == 0:
                nxt |= w
        m = W
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            if (adj_masks[u] & W) == 0:
                nxt |= lsb
        if nxt == B:
            return False
        B = nxt
    return True


def build_tree_order(adj):
    n = len(adj)
    parent = [-1] * n
    children = [[] for _ in range(n)]
    order = [0]
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                children[u].append(v)
                order.append(v)
    order.reverse()
    return children, order


def passes_matching_fast(children, rev_order, n, r):
    can_done = [False] * n
    can_up = [False] * n
    for u in rev_order:
        all_done = True
        not_done_cnt = 0
        not_done_c = -1
        any_up = False
        for c in children[u]:
            if not can_done[c]:
                all_done = False
                not_done_cnt += 1
                not_done_c = c
            if can_up[c]:
                any_up = True
        can_up[u] = all_done
        if u == r and all_done:
            can_done[u] = True
        elif not_done_cnt == 0:
            can_done[u] = any_up
        elif not_done_cnt == 1:
            can_done[u] = can_up[not_done_c]
        else:
            can_done[u] = False
    return can_done[0]


def charpoly_int(A):
    n = len(A)
    c = [1] + [0] * n
    M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        AM = [[sum(A[i][t] * M[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(AM[i][i] for i in range(n))
        assert tr % k == 0
        c[k] = -tr // k
        M = [[AM[i][j] + (c[k] if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def is_hurwitz_exact(coeffs):
    if any(x <= 0 for x in coeffs):
        return False
    n = len(coeffs) - 1
    if n <= 1:
        return True
    row0 = [Fraction(x) for x in coeffs[0::2]]
    row1 = [Fraction(x) for x in coeffs[1::2]]
    while len(row1) < len(row0):
        row1.append(Fraction(0))
    table = [row0, row1]
    for i in range(2, n + 1):
        prev2, prev1 = table[i - 2], table[i - 1]
        if prev1[0] <= 0:
            return False
        new_row = [
            (prev1[0] * prev2[j + 1] - prev2[0] * prev1[j + 1]) / prev1[0]
            for j in range(len(prev1) - 1)
        ] + [Fraction(0)]
        if new_row[0] <= 0:
            return False
        table.append(new_row)
    return True


def sigma1_closed_form(n):
    if n <= 2:
        return 1
    if n % 2 == 1:
        return 2 ** ((n - 3) // 2)
    k = n // 2
    return (2 ** (k - 2) + 2 ** ((k - 1) // 2)) // 2


def main():
    t0 = time.time()
    rh_checked = 0
    rh_sound_violations = 0
    for n in range(1, 9):
        for adj in gen_free_trees(n):
            masks = [sum(1 << v for v in nbrs) for nbrs in adj]
            children, rev_order = build_tree_order(adj)
            for r in range(n):
                comb = passes_color_test_mask(masks, n, r) and passes_matching_fast(children, rev_order, n, r)
                A = [[0] * n for _ in range(n)]
                A[r][r] = -1
                for u in range(n):
                    for v in adj[u]:
                        if u < v:
                            A[u][v] = 1
                            A[v][u] = -1
                rh = is_hurwitz_exact(charpoly_int(A))
                rh_checked += 1
                if comb and not rh:
                    rh_sound_violations += 1
    assert rh_sound_violations == 0

    s1122 = [[1, 2, 3, 5], [0], [0], [4, 0], [3], [6, 0], [5]]
    m1122 = [sum(1 << v for v in nbrs) for nbrs in s1122]
    c1122, ro1122 = build_tree_order(s1122)
    assert passes_color_test_mask(m1122, 7, 4) and not passes_matching_fast(c1122, ro1122, 7, 4)
    assert not passes_color_test_mask(m1122, 7, 1) and passes_matching_fast(c1122, ro1122, 7, 1)
    assert not any(passes_color_test_mask(m1122, 7, r) and passes_matching_fast(c1122, ro1122, 7, r) for r in range(7))
    A_r1 = [[0] * 7 for _ in range(7)]
    A_r1[1][1] = -1
    for u in range(7):
        for v in s1122[u]:
            if u < v:
                A_r1[u][v] = 1
                A_r1[v][u] = -1
    cp_r1 = charpoly_int(A_r1)
    assert cp_r1 == [1, 1, 6, 5, 7, 5, 2, 1]

    sigma1, color1, match1, sep = [], [], [], []
    for n in range(1, 16):
        T_list = gen_free_trees(n)
        assert len(T_list) == A000055_REF[n - 1]
        cs = cc = cm = csep = 0
        even_n = (n % 2 == 0)
        for adj in T_list:
            masks = [sum(1 << v for v in nbrs) for nbrs in adj]
            children, rev_order = build_tree_order(adj)
            hc = hm = hb = False
            if even_n:
                # For even n, (V\{r})-complete matching <=> perfect matching (independent of r)
                om = passes_matching_fast(children, rev_order, n, 0)
                hm = om
                for r in range(n):
                    if passes_color_test_mask(masks, n, r):
                        hc = True
                        if om:
                            hb = True
                        break
            else:
                for r in range(n):
                    oc = passes_color_test_mask(masks, n, r)
                    om = passes_matching_fast(children, rev_order, n, r)
                    if oc:
                        hc = True
                    if om:
                        hm = True
                    if oc and om:
                        hb = True
                        break
            if hc:
                cc += 1
            if hm:
                cm += 1
            if hb:
                cs += 1
            if hc and hm and not hb:
                csep += 1
        sigma1.append(cs)
        color1.append(cc)
        match1.append(cm)
        sep.append(csep)
        assert cs == sigma1_closed_form(n)
        assert cc == A005418_CATERPILLARS[n - 1]
        if even_n:
            assert csep == 0

    out = {
        "n_range": [1, 15],
        "total_trees_checked": sum(A000055_REF),
        "rh_checked_n1_8": rh_checked,
        "rh_sound_violations": rh_sound_violations,
        "sigma1": sigma1,
        "color1_A005418": color1,
        "match1": match1,
        "sep": sep,
        "sep_odd_n7_15": [sep[i] for i in range(6, 15, 2)],
        "s1122_r1_charpoly": cp_r1,
        "elapsed_s": round(time.time() - t0, 3),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
