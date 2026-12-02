#!/usr/bin/python3
"""Cay(AGL(1,p); t: z->-z, g: z->a z+1), right multiplication.  Orientation u(x) = {x, x g} for every vertex,
gadget H15 everywhere.  Checks W(C) = 6|C| - 2 a(C) >= 65 for all cycles of length <= 21."""
import sys, os, subprocess, collections
CYC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'bin', 'cyc')
p, a = int(sys.argv[1]), int(sys.argv[2])
def mul(x, y):            # (m1,t1)*(m2,t2): z -> m1*(m2 z + t2) + t1
    return (x[0] * y[0] % p, (x[0] * y[1] + x[1]) % p)
t, g = (p - 1, 0), (a, 1)
ainv = pow(a, -1, p); ginv = (ainv, (-ainv) % p)
assert mul(g, ginv) == (1, 0) and mul(t, t) == (1, 0)
idx = {(1, 0): 0}; elems = [(1, 0)]; q = collections.deque([(1, 0)])
while q:
    x = q.popleft()
    for s in (t, g, ginv):
        y = mul(x, s)
        if y not in idx:
            idx[y] = len(elems); elems.append(y); q.append(y)
n = len(elems)
adj = [[idx[mul(x, s)] for s in (t, g, ginv)] for x in elems]
gn = [idx[mul(x, g)] for x in elems]          # u-neighbour of x
open(f'agl_{p}_{a}.adj', 'w').write(f'{n}\n' + '\n'.join(' '.join(map(str, r)) for r in adj) + '\n')
out = subprocess.run([CYC, '21'], stdin=open(f'agl_{p}_{a}.adj'), capture_output=True, text=True).stdout
minW = {}; cnt = collections.Counter(); bad = 0
for line in out.splitlines():
    c = list(map(int, line.split()))
    if len(c) < 3: continue
    if c[0] == len(c) - 1: c = c[1:]      # tolerate a leading length field
    L = len(c); aC = 0
    for i, x in enumerate(c):
        if gn[x] in (c[i - 1], c[(i + 1) % L]): aC += 1
    W = 6 * L - 2 * aC
    cnt[L] += 1
    minW[L] = min(minW.get(L, 10**9), W)
    if W < 65: bad += 1
print('order', n, 'cycles by length', dict(sorted(cnt.items())), 'min W by length', dict(sorted(minW.items())), 'violations', bad)
