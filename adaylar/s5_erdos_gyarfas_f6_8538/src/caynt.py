#!/usr/bin/python3
import sys, os, subprocess
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
CYC = os.path.join(HERE, 'bin', 'cyc')
sys.path.insert(0, HERE)
def build(p, H, a):
    """Cay(Z_p x| H; t, g, g^-1) with t = (-1, 0), g = (a, 1); same construction as in cayscan.py."""
    Hs = sorted(H); hi = {h: i for i, h in enumerate(Hs)}
    def vid(h, b): return hi[h] * p + b
    def mul(x, y): return ((x[0] * y[0]) % p, (x[0] * y[1] + x[1]) % p)
    t = (p - 1, 0); g = (a, 1); gi = (pow(a, -1, p), (-pow(a, -1, p)) % p)
    return [[vid(*mul((h, b), s)) for s in (t, g, gi)] for h in Hs for b in range(p)]

def girth(adj):
    from collections import deque
    best = 99
    for s in (0,):   # vertex-transitive
        dist = {s: 0}; par = {s: -1}; q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1; par[v] = u; q.append(v)
                elif par[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best

for (p, m, a) in [(29,14,4),(43,14,8),(43,14,32),(23,22,5),(37,36,17),(37,12,8),(37,12,23)]:
    gen = next(x for x in range(2, p) if all(pow(x, (p - 1) // q, p) != 1 for q in range(2, p) if (p - 1) % q == 0 and all(q % r for r in range(2, int(q ** 0.5) + 1))))
    h0 = pow(gen, (p - 1) // m, p)
    H = {pow(h0, i, p) for i in range(m)}
    if a not in H:
        print(p, m, a, 'a not in H'); continue
    adj = build(p, H, a); n = len(adj)
    inp = f'{n}\n' + '\n'.join(' '.join(map(str, x)) for x in adj) + '\n'
    out = subprocess.run([CYC, '16'], input=inp, capture_output=True, text=True).stdout
    prof = Counter()
    for l in out.splitlines():
        C = list(map(int, l.split()[1:])); L = len(C)
        nt = sum(1 for i in range(L) if adj[C[i]][0] == C[(i + 1) % L])
        prof[(L, nt)] += 1
    print(f'p={p} m={m} a={a} N={n} girth={girth(adj)} (len,n_t):count ->', dict(sorted(prof.items())))
