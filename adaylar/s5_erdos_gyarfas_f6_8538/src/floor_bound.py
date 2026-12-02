#!/usr/bin/python3
"""Upper bound on the number of H7 gadgets in any {H7,H15}-design (target 64) on a cubic base, by LP duality.

Design: each vertex x gets an option o = (gadget, u-edge).  Weight of x on a cycle C through x:
H15: 4 if the u-edge lies on C else 6;  H7: 3 if the u-edge lies on C else 4.  Valid iff W(C) >= 65 for all cycles.
LP relaxation: y[x,o] >= 0, sum_o y[x,o] = 1, sum_{x in C} sum_o w(x,o,C) y[x,o] >= 65, maximise sum over H7 options.

Certificate: nonnegative INTEGER multipliers lam[C] on some cycles.  For every design,
   sum_x g(x, o_x) = sum_C lam[C] W(C) >= 65 * sum(lam),   g(x,o) = sum_{C through x} lam[C] w(x,o,C).
With G15(x) = max over H15 options, G7(x) = max over H7 options, D(x) = G15(x) - G7(x) >= 0:
   sum_{x in T} D(x) <= R := sum_x G15(x) - 65 * sum(lam)   for the set T of H7 vertices,
so |T| <= the largest k for which the k smallest values of D sum to at most R.  This last step is exact integer
arithmetic and only needs the listed cycles to be cycles of the base graph.
usage: floor702.py base.adj cycles.txt [scale] [time_limit]"""
import sys, json, time
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog

adjf, cycf = sys.argv[1], sys.argv[2]
SCALE = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
TL = float(sys.argv[4]) if len(sys.argv) > 4 else 3000
L = open(adjf).read().split('\n'); n = int(L[0]); adj = [list(map(int, L[1 + i].split())) for i in range(n)]
cycles = []
for line in open(cycf):
    c = list(map(int, line.split()))
    if len(c) < 4: continue
    assert c[0] == len(c) - 1
    c = c[1:]
    if 3 * len(c) >= 65: continue                      # automatically satisfied (minimum weight 3 per vertex)
    cycles.append(c)
for c in cycles:                                           # genuine cycles?
    assert len(set(c)) == len(c) and all(c[(i + 1) % len(c)] in adj[c[i]] for i in range(len(c)))
print('vertices', n, 'cycles used', len(cycles), flush=True)
W15 = (6, 4); W7 = (4, 3)

def bound(lam):
    """lam: dict cycle index -> positive integer.  Returns (max number of H7, R, Lambda)."""
    g = np.zeros((n, 6), dtype=object)
    for ci, l in lam.items():
        c = cycles[ci]; k = len(c)
        for i, x in enumerate(c):
            nb = (c[i - 1], c[(i + 1) % k])
            for e in range(3):
                on = adj[x][e] in nb
                g[x][e] += l * W15[on]; g[x][3 + e] += l * W7[on]
    G15 = [max(g[x][0:3]) for x in range(n)]; G7 = [max(g[x][3:6]) for x in range(n)]
    D = sorted(G15[x] - G7[x] for x in range(n))
    assert D[0] >= 0
    Lam = sum(lam.values()); R = sum(G15) - 65 * Lam
    k = 0; s = 0
    while k < n and s + D[k] <= R:
        s += D[k]; k += 1
    return k, R, Lam

# simple certificates: all cycles of one length with weight 1
for ell in sorted(set(len(c) for c in cycles)):
    lam = {i: 1 for i, c in enumerate(cycles) if len(c) == ell}
    k, R, Lam = bound(lam)
    print(f'uniform weights on the {len(lam)} cycles of length {ell}: #H7 <= {k}  (order >= {15*n - 8*k})', flush=True)

# LP
t0 = time.time()
rows = []; cols = []; vals = []
for ci, c in enumerate(cycles):
    k = len(c)
    for i, x in enumerate(c):
        nb = (c[i - 1], c[(i + 1) % k])
        for e in range(3):
            on = adj[x][e] in nb
            rows += [ci, ci]; cols += [6 * x + e, 6 * x + 3 + e]; vals += [-W15[on], -W7[on]]
A = sp.csr_matrix((vals, (rows, cols)), shape=(len(cycles), 6 * n))
Aeq = sp.csr_matrix((np.ones(6 * n), (np.repeat(np.arange(n), 6), np.arange(6 * n))), shape=(n, 6 * n))
cost = np.zeros(6 * n); cost[[6 * x + 3 + e for x in range(n) for e in range(3)]] = -1.0
print('LP built', A.shape, A.nnz, f'[{time.time()-t0:.0f}s]', flush=True)
res = linprog(cost, A_ub=A, b_ub=-65 * np.ones(len(cycles)), A_eq=Aeq, b_eq=np.ones(n), bounds=(0, None), method='highs-ipm',
              options={'time_limit': TL, 'disp': False})
print('LP status', res.status, res.message, 'value', -res.fun if res.fun is not None else None, f'[{time.time()-t0:.0f}s]', flush=True)
dual = -res.ineqlin.marginals                              # >= 0
best = None
for scale in (SCALE, 10 * SCALE, 100, 10, 1):
    lam = {i: int(round(scale * d)) for i, d in enumerate(dual) if round(scale * d) >= 1}
    if not lam: continue
    k, R, Lam = bound(lam)
    print(f'scale {scale}: {len(lam)} cycles with positive integer multiplier, #H7 <= {k} (order >= {15*n - 8*k})', flush=True)
    if best is None or k < best[0]: best = (k, scale, lam)
k, scale, lam = best
json.dump({'base': adjf, 'target': 65, 'max_H7': k, 'min_order': 15 * n - 8 * k, 'scale': scale,
           'multipliers': [[int(l), cycles[i]] for i, l in sorted(lam.items())]}, open('floor_certificate.json', 'w'))
print('certificate written: #H7 <=', k, 'order >=', 15 * n - 8 * k, flush=True)
