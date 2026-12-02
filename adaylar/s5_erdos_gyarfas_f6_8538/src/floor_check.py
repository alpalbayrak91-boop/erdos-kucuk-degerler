#!/usr/bin/env python3
"""Check a certificate for an upper bound on the number of H7 gadgets in any {H7,H15}-design (target 64).

usage: floor_check.py certificate.json base.g6

The certificate lists cycles of the base graph with positive integer multipliers lam[C].  For every design,
  sum_C lam[C] * W(C) >= 65 * sum_C lam[C],   W(C) = sum over x in C of w_x(C),
where w_x(C) is 6 (H15, u-edge off C), 4 (H15, u-edge on C), 4 (H7, off), 3 (H7, on).  With
  g(x, o)  = sum over listed cycles C through x of lam[C] * w_x(C) for the option o = (gadget, u-edge),
  G15(x)   = max over the three H15 options,  G7(x) = max over the three H7 options,
the set T of H7 vertices satisfies  sum_{x in T} (G15(x) - G7(x)) <= sum_x G15(x) - 65 * sum(lam),
so |T| is at most the largest k such that the k smallest differences sum to at most the right-hand side.
Everything below is exact integer arithmetic; the only facts used about the base graph are its adjacency lists and
that every listed cycle is a cycle of it."""
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from egopt import read_g6_line
cert = json.load(open(sys.argv[1]))
adj = read_g6_line(open(sys.argv[2]).readline())
n = len(adj)
assert all(len(a) == 3 for a in adj)
g = [[0] * 6 for _ in range(n)]
Lam = 0
for lam, c in cert['multipliers']:
    assert isinstance(lam, int) and lam > 0
    k = len(c)
    assert len(set(c)) == k and all(c[(i + 1) % k] in adj[c[i]] for i in range(k)), 'not a cycle of the base graph'
    Lam += lam
    for i, x in enumerate(c):
        nb = (c[i - 1], c[(i + 1) % k])
        for e in range(3):
            on = adj[x][e] in nb
            g[x][e] += lam * (4 if on else 6)
            g[x][3 + e] += lam * (3 if on else 4)
G15 = [max(r[:3]) for r in g]; G7 = [max(r[3:]) for r in g]
D = sorted(a - b for a, b in zip(G15, G7))
assert D[0] >= 0
R = sum(G15) - 65 * Lam
k = 0; s = 0
while k < n and s + D[k] <= R:
    s += D[k]; k += 1
print(f'base vertices {n}; cycles in certificate {len(cert["multipliers"])}; sum of multipliers {Lam}')
print(f'every design has at most {k} copies of H7; expansions have at least {15 * n - 8 * k} vertices')
assert k == cert['max_H7'], (k, cert['max_H7'])
