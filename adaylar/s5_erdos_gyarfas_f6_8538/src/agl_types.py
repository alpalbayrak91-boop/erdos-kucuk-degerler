#!/usr/bin/python3
"""Cycle types (length; n_t) of Cay(AGL(1,p); t: z->-z, g: z->a z+1) for cycles of length <= 16."""
import sys, os, subprocess, collections
CYC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'bin', 'cyc')
p, a = int(sys.argv[1]), int(sys.argv[2])
def mul(x, y): return (x[0] * y[0] % p, (x[0] * y[1] + x[1]) % p)
t, g = (p - 1, 0), (a, 1)
ainv = pow(a, -1, p); ginv = (ainv, (-ainv) % p)
idx = {(1, 0): 0}; elems = [(1, 0)]; q = collections.deque([(1, 0)])
while q:
    x = q.popleft()
    for s in (t, g, ginv):
        y = mul(x, s)
        if y not in idx: idx[y] = len(elems); elems.append(y); q.append(y)
n = len(elems)
adj = [[idx[mul(x, s)] for s in (t, g, ginv)] for x in elems]
tn = [r[0] for r in adj]
f = f'agl_{p}_{a}.adj'
open(f, 'w').write(f'{n}\n' + '\n'.join(' '.join(map(str, r)) for r in adj) + '\n')
out = subprocess.run([CYC, '16'], stdin=open(f), capture_output=True, text=True).stdout
types = collections.Counter()
for line in out.splitlines():
    c = list(map(int, line.split()))
    if len(c) < 3: continue
    if c[0] == len(c) - 1: c = c[1:]
    L = len(c)
    nt = sum(1 for i, x in enumerate(c) if tn[x] == c[(i + 1) % L])
    types[(L, nt)] += 1
print(f'p={p} a={a} order={n}', dict(sorted(types.items())))
