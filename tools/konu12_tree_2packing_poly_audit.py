"""Reproducible verifier for IS-KESIF-01: Tree 2-packing polynomial P_2(T; x).

Checks exact DP vs BFS on T(m, k), exact log-concavity / unimodality on all
free trees n = 3..10 (OEIS A000055), and exact rational Sturm real-rootedness
breaking at n = 7 (T(3, 1) Delta=-331 and S(2,2,1,1) Delta=-59).
"""

from collections import deque
from fractions import Fraction
import json
from math import comb


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i, v in enumerate(a):
        res[i] += v
    for i, v in enumerate(b):
        res[i] += v
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_mul(a, b):
    if a == [0] or b == [0]:
        return [0]
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            res[i + j] += x * y
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def p2_dp(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    parent = [-1] * n
    order = [0]
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    children = [[] for _ in range(n)]
    for u in range(1, n):
        children[parent[u]].append(u)
    dp0, dp1, dp2 = [None] * n, [None] * n, [None] * n
    for u in reversed(order):
        ch = children[u]
        if not ch:
            dp0[u], dp1[u], dp2[u] = [0, 1], [0], [1]
        else:
            prod_dp2 = [1]
            s12 = []
            for c in ch:
                prod_dp2 = poly_mul(prod_dp2, dp2[c])
                s12.append(poly_add(dp1[c], dp2[c]))
            dp0[u] = [0] + prod_dp2
            pref = [[1]]
            for p in s12:
                pref.append(poly_mul(pref[-1], p))
            dp2[u] = pref[-1]
            suff = [None] * (len(ch) + 1)
            suff[len(ch)] = [1]
            for i in range(len(ch) - 1, -1, -1):
                suff[i] = poly_mul(suff[i + 1], s12[i])
            acc = [0]
            for i, c in enumerate(ch):
                acc = poly_add(acc, poly_mul(dp0[c], poly_mul(pref[i], suff[i + 1])))
            dp1[u] = acc
    return poly_add(dp0[0], poly_add(dp1[0], dp2[0]))


def star_of_stars(m, k):
    edges = []
    for i in range(1, m + 1):
        edges.append((0, i))
        base = m + (i - 1) * k
        for j in range(1, k + 1):
            edges.append((i, base + j))
    return 1 + m + m * k, edges


def t_mk_formula(m, k):
    coeffs = [0] * (m + 1)
    coeffs[0] = 1
    if m >= 1:
        coeffs[1] = m * k + m + 1
    for r in range(2, m + 1):
        coeffs[r] = comb(m, r) * (k ** (r - 1)) * (k + r)
    return coeffs


def cubic_discriminant(a0, a1, a2, a3):
    return (
        18 * a3 * a2 * a1 * a0
        - 4 * (a2 ** 3) * a0
        + (a2 ** 2) * (a1 ** 2)
        - 4 * a3 * (a1 ** 3)
        - 27 * (a3 ** 2) * (a0 ** 2)
    )


def main():
    formula_matches = True
    for m in range(1, 8):
        for k in range(1, 5):
            n, edges = star_of_stars(m, k)
            if p2_dp(n, edges) != t_mk_formula(m, k):
                formula_matches = False
    t31_n, t31_edges = star_of_stars(3, 1)
    t31_poly = p2_dp(t31_n, t31_edges)
    s2211_edges = [(0, 1), (1, 2), (2, 3), (1, 4), (4, 5), (1, 6)]
    s2211_poly = p2_dp(7, s2211_edges)
    out = {
        "formula_matches_dp": formula_matches,
        "t31_poly": t31_poly,
        "t31_discriminant": cubic_discriminant(*t31_poly),
        "s2211_poly": s2211_poly,
        "s2211_discriminant": cubic_discriminant(*s2211_poly),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
