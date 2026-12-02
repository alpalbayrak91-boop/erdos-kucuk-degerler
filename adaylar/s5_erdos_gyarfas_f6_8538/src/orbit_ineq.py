#!/usr/bin/python3
"""For Cay(<t,g>; t: z->-z, g: z->a z+1) over Z_p: cycle types (length, n_t) for lengths <= 16 and the range of the
fraction q of vertices choosing their t-edge allowed by the orbit inequality
   2 n_t q + (l - n_t)(1 - q) <= 3 l - 33      for every cycle type (l, n_t), 11 <= l <= 16.
Empty range => no valid pure-H15 orientation for the target 64.   usage: orbit_ineq.py p a [p a ...]"""
import sys, os, subprocess, collections
CYC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'bin', 'cyc')
from fractions import Fraction as F
def types(p, a):
    def mul(x, y): return (x[0] * y[0] % p, (x[0] * y[1] + x[1]) % p)
    t, g = (p - 1, 0), (a, 1); ai = pow(a, -1, p); gi = (ai, (-ai) % p)
    idx = {(1, 0): 0}; el = [(1, 0)]; q = collections.deque(el)
    while q:
        x = q.popleft()
        for s in (t, g, gi):
            y = mul(x, s)
            if y not in idx: idx[y] = len(el); el.append(y); q.append(y)
    adj = [[idx[mul(x, s)] for s in (t, g, gi)] for x in el]
    inp = f'{len(el)}\n' + '\n'.join(' '.join(map(str, r)) for r in adj) + '\n'
    out = subprocess.run([CYC, '16'], input=inp, capture_output=True, text=True).stdout
    T = collections.Counter()
    for line in out.splitlines():
        c = list(map(int, line.split()))[1:]
        L = len(c); T[(L, sum(1 for i, x in enumerate(c) if adj[x][0] == c[(i + 1) % L]))] += 1
    return len(el), T
args = list(map(int, sys.argv[1:]))
for p, a in zip(args[0::2], args[1::2]):
    n, T = types(p, a)
    lo, hi = F(0), F(1)
    for (l, nt) in T:
        if l < 11 or l > 16: continue
        # (l - nt) + (3 nt - l) q <= 3l - 33
        c0 = (3 * l - 33) - (l - nt); c1 = 3 * nt - l
        if c1 > 0: hi = min(hi, F(c0, c1))
        elif c1 < 0: lo = max(lo, F(c0, c1))
        elif c0 < 0: lo, hi = F(1), F(0)
    verdict = 'INFEASIBLE by the orbit inequality' if lo > hi else f'not excluded: {lo} <= q <= {hi}'
    print(f'p={p} a={a} N={n} types={dict(sorted(T.items()))} -> {verdict}', flush=True)
