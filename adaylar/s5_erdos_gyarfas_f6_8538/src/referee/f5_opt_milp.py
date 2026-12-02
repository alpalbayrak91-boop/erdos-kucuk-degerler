#!/usr/bin/env python3
"""Hakem: Tutte-Coxeter {H7,H15} en fazla H7 sayisi - HiGHS MILP (scipy.optimize.milp)."""
import sys, time
import numpy as np
import networkx as nx
from scipy.optimize import milp, LinearConstraint, Bounds

TL = float(sys.argv[1]) if len(sys.argv) > 1 else 600
G = nx.LCF_graph(30, [-13, -9, 7, -7, 9, 13], 5)
adj = [sorted(G[v]) for v in range(30)]
cyc = []
for s in range(30):
    path = [s]; vis = {s}
    def dfs(u):
        for v in adj[u]:
            if v < s: continue
            if v == s:
                if len(path) >= 3 and path[1] < path[-1]: cyc.append(list(path))
            elif v not in vis and len(path) < 10:
                vis.add(v); path.append(v); dfs(v); path.pop(); vis.discard(v)
    dfs(s)
arcs = [(v, w) for v in range(30) for w in adj[v]]
ai = {a: i for i, a in enumerate(arcs)}
nh, na = 30, len(arcs)
NV = nh + 2 * na          # h, u, z
H = lambda v: v
U = lambda v, w: nh + ai[(v, w)]
Z = lambda v, w: nh + na + ai[(v, w)]
rows, lo, hi = [], [], []
def add(coefs, l, h):
    r = np.zeros(NV);
    for j, c in coefs: r[j] += c
    rows.append(r); lo.append(l); hi.append(h)
for v in range(30):
    add([(U(v, w), 1) for w in adj[v]], 1, 1)
for (v, w) in arcs:
    add([(Z(v, w), 1), (H(v), -1)], -np.inf, 0)
    add([(Z(v, w), 1), (U(v, w), -1)], -np.inf, 0)
    add([(Z(v, w), 1), (H(v), -1), (U(v, w), -1)], -1, np.inf)
for c in cyc:
    L = len(c); coefs = []
    for i in range(L):
        v, a, b = c[i], c[i - 1], c[(i + 1) % L]
        o = [w for w in adj[v] if w not in (a, b)][0]
        coefs += [(U(v, o), 2), (H(v), -1), (Z(v, o), -1)]
    add(coefs, 33 - 4 * L, np.inf)
# simetri kirma (TC yay-gecisli): h0=1, u(0,adj[0][0])=1
add([(H(0), 1)], 1, 1); add([(U(0, adj[0][0]), 1)], 1, 1)
# toplam kesi
add([(H(v), 32) for v in range(30)], -np.inf, 16 * 30 - 90)
A = np.array(rows)
cobj = np.zeros(NV); cobj[:nh] = -1
t0 = time.time()
res = milp(cobj, constraints=LinearConstraint(A, lo, hi), integrality=np.ones(NV), bounds=Bounds(0, 1),
           options={'time_limit': TL, 'disp': False})
print('durum:', res.status, res.message, 'sure: %.1fs' % (time.time() - t0))
if res.x is not None:
    print('en iyi H7 =', round(-res.fun), ' ust sinir (dual) =', getattr(res, 'mip_dual_bound', None))
