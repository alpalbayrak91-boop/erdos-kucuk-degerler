#!/usr/bin/python3
"""Scan Cayley graphs Cay(Z_p x| H; t, g, g^-1), H <= Z_p^* of even order m, t=(-1,0), g=(a,1),
for a valid pure-H15 orientation against target 64. Reports girth, cycle counts, Garcia's counting
test and the CP-SAT verdict."""
import sys, os, subprocess, time, json
CYC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'bin', 'cyc')
from collections import Counter
from ortools.sat.python import cp_model
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 720
TL = float(sys.argv[2]) if len(sys.argv) > 2 else 60

def primes(n):
    return [p for p in range(3, n) if all(p % q for q in range(2, int(p ** 0.5) + 1))]

def build(p, H, a):
    Hs = sorted(H); hi = {h: i for i, h in enumerate(Hs)}
    m = len(Hs)
    def vid(h, b): return hi[h] * p + b
    def mul(x, y):  # (h1,b1)*(h2,b2): z -> h1*(h2 z + b2) + b1
        return ((x[0] * y[0]) % p, (x[0] * y[1] + x[1]) % p)
    t = (p - 1, 0); g = (a, 1); gi = (pow(a, -1, p), (-pow(a, -1, p)) % p)
    adj = []
    for h in Hs:
        for b in range(p):
            x = (h, b)
            nb = [vid(*mul(x, s)) for s in (t, g, gi)]
            adj.append(nb)
    return adj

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

seen = set()
for p in primes(400):
    for m in range(12, p, 2):
        if (p - 1) % m or p * m > NMAX:
            continue
        # H = subgroup of order m
        gen = next(x for x in range(2, p) if pow(x, (p - 1), p) == 1 and all(pow(x, (p - 1) // q, p) != 1 for q in range(2, p) if (p - 1) % q == 0 and all(q % r for r in range(2, int(q ** 0.5) + 1))))
        h0 = pow(gen, (p - 1) // m, p)
        H = {pow(h0, i, p) for i in range(m)}
        for a in sorted(H):
            if a in (1, p - 1):
                continue
            orda = next(k for k in range(1, m + 1) if pow(a, k, p) == 1)
            if orda < 11:
                continue
            key = (p, m, min(a, pow(a, -1, p)))
            if key in seen:
                continue
            seen.add(key)
            adj = build(p, H, a)
            n = len(adj)
            if len(set(map(tuple, adj))) != n or any(len(set(nb)) != 3 or x in nb for x, nb in enumerate(adj)):
                continue
            # connected?
            st = [0]; vis = {0}
            while st:
                u = st.pop()
                for v in adj[u]:
                    if v not in vis: vis.add(v); st.append(v)
            if len(vis) != n:
                continue
            gi = girth(adj)
            if gi < 11:
                continue
            inp = f'{n}\n' + '\n'.join(' '.join(map(str, x)) for x in adj) + '\n'
            out = subprocess.run([CYC, '16'], input=inp, capture_output=True, text=True).stdout
            cyc = [tuple(map(int, l.split()[1:])) for l in out.splitlines()]
            cnt = Counter(map(len, cyc))
            idx = [{w: i for i, w in enumerate(adj[x])} for x in range(n)]
            mdl = cp_model.CpModel()
            o = [[mdl.NewBoolVar('') for i in range(3)] for x in range(n)]
            for x in range(n): mdl.AddExactlyOne(o[x])
            for C in cyc:
                l = len(C)
                mdl.Add(sum(o[C[i]][3 - idx[C[i]][C[i-1]] - idx[C[i]][C[(i+1) % l]]] for i in range(l)) >= 33 - 2 * l)
            s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = TL; s.parameters.num_search_workers = 2
            t0 = time.time(); st = s.Solve(mdl)
            print(f'p={p} m={m} a={a} ord(a)={orda} N={n} girth={gi} cycles={dict(sorted(cnt.items()))} -> {s.StatusName(st)} ({time.time()-t0:.0f}s)', flush=True)
            if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                u = [adj[x][[s.Value(v) for v in o[x]].index(1)] for x in range(n)]
                json.dump(dict(p=p, m=m, a=a, adj=adj, u_neighbor=u), open(f'cay_p{p}_m{m}_a{a}.json', 'w'))
                print(f'   *** FEASIBLE: f(6) <= {15*n}', flush=True)
print('scan done', flush=True)
