#!/usr/bin/python3
"""Exact optimiser for vertex-replacement constructions avoiding power-of-two cycles.

Model. A cubic base graph B; every vertex x receives a 3-pole gadget from a library
(V1 = keep the vertex, T3 = triangle, H7, H15 = Garcia's gadgets). Oriented gadgets (H7, H15)
have one distinguished attachment u; the choice is which incident base edge gets u.
A cycle of the expanded graph is either inside one gadget, or it projects to a base cycle C
(each gadget has only three attachments, so it is traversed at most once) and its length is
    |C| + sum over x in C of (length of a path inside the gadget of x between the two attachments used).
All path-length sets here are integer intervals, so the set of expanded lengths over C is the
interval [Lmin(C), Lmax(C)]. The construction avoids {4, 8, ..., 2^k} iff every such interval
misses those values (gadget-internal cycles have lengths in {3,5,6,7,9..15}).

This file only searches. Every result must be re-verified on the explicit expanded graph by an
independent cycle enumerator (see egverify.py).
"""
import sys, json, time
from ortools.sat.python import cp_model

# size, (min,max) path length for a traversal through u ("u"), and not through u ("vw")
LIB = {
    'V1':  dict(size=1,  u=(0, 0),  vw=(0, 0),  oriented=False),
    'T3':  dict(size=3,  u=(1, 2),  vw=(1, 2),  oriented=False),
    'H7':  dict(size=7,  u=(2, 6),  vw=(3, 6),  oriented=True),
    'H15': dict(size=15, u=(3, 14), vw=(5, 14), oriented=True),
}


def read_g6_line(s):
    s = s.strip()
    data = [ord(c) - 63 for c in s]
    if data[0] <= 62:
        n = data[0]; data = data[1:]
    elif data[1] <= 62:
        n = (data[1] << 12) | (data[2] << 6) | data[3]; data = data[4:]
    else:
        n = 0
        for d in data[2:8]:
            n = (n << 6) | d
        data = data[8:]
    bits = []
    for d in data:
        for i in range(5, -1, -1):
            bits.append((d >> i) & 1)
    adj = [[] for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].append(j); adj[j].append(i)
            k += 1
    return [sorted(a) for a in adj]


def cycles_upto(adj, maxlen):
    """All simple cycles of length <= maxlen, each once, as vertex tuples (start = smallest vertex)."""
    n = len(adj)
    out = []
    for s in range(n):
        path = [s]
        on = [False] * n
        on[s] = True

        def dfs(u):
            for v in adj[u]:
                if v == s:
                    if len(path) >= 3 and path[1] < path[-1]:
                        out.append(tuple(path))
                elif v > s and not on[v] and len(path) < maxlen:
                    on[v] = True; path.append(v)
                    dfs(v)
                    path.pop(); on[v] = False
        dfs(s)
    return out


def girth(adj):
    from collections import deque
    best = 10 ** 9
    for s in range(len(adj)):
        dist = {s: 0}; par = {s: -1}; q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1; par[v] = u; q.append(v)
                elif par[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def solve(adj, k, lib_names, maxlen=None, time_limit=60.0, workers=2, upper=None, log=False, cycles=None):
    """Minimise the order of the expanded graph. Returns dict or None (infeasible).
    maxlen: only base cycles up to this length are constrained; caller must make sure longer
    cycles are automatically fine (true when every allowed gadget has min traversal >= 2 and
    maxlen + 2*maxlen... see auto_maxlen)."""
    n = len(adj)
    P = [2 ** m for m in range(2, k + 1)]
    top = 2 ** k
    lib = {g: LIB[g] for g in lib_names}
    minmin = min(min(v['u'][0], v['vw'][0]) for v in lib.values())
    if maxlen is None:
        if minmin == 0:
            maxlen = n  # all cycles
        else:
            # cycles with l*(1+minmin) >= top+1 are automatically above the top power
            maxlen = (top) // (1 + minmin)
            maxlen = min(maxlen, n)
    if cycles is None:
        cycles = cycles_upto(adj, maxlen)
    m = cp_model.CpModel()
    t = {(x, g): m.NewBoolVar(f't{x}_{g}') for x in range(n) for g in lib}
    o = {(x, i): m.NewBoolVar(f'o{x}_{i}') for x in range(n) for i in range(3)}
    y = {}
    for x in range(n):
        m.AddExactlyOne(t[x, g] for g in lib)
        m.AddExactlyOne(o[x, i] for i in range(3))
        ori = [g for g in lib if lib[g]['oriented']]
        if ori:
            # orientation is irrelevant for unoriented gadgets: fix it
            m.AddBoolOr([o[x, 0]] + [t[x, g] for g in ori])
        else:
            m.Add(o[x, 0] == 1)
        for g in ori:
            for i in range(3):
                v = m.NewBoolVar(f'y{x}_{g}_{i}')
                m.AddBoolAnd([t[x, g], o[x, i]]).OnlyEnforceIf(v)
                m.AddBoolOr([t[x, g].Not(), o[x, i].Not(), v])
                y[x, g, i] = v
    idx = [{w: i for i, w in enumerate(adj[x])} for x in range(n)]
    for C in cycles:
        l = len(C)
        mn = []
        mx = []
        for a in range(l):
            x = C[a]; p = C[a - 1]; q = C[(a + 1) % l]
            third = 3 - idx[x][p] - idx[x][q]
            for g, d in lib.items():
                if d['u'][0]:
                    mn.append(d['u'][0] * t[x, g])
                if d['u'][1]:
                    mx.append(d['u'][1] * t[x, g])
                if d['oriented'] and d['vw'][0] != d['u'][0]:
                    mn.append((d['vw'][0] - d['u'][0]) * y[x, g, third])
        Lmin = l + sum(mn)
        Lmax = l + sum(mx)
        # windows: (-inf,3], [5,7], [9,15], ..., [2^(k-1)+1, 2^k-1], [2^k+1, inf)
        opts = []
        lo_bound = l  # Lmin >= l always
        wins = [(None, 3)] + [(2 ** j + 1, 2 ** (j + 1) - 1) for j in range(2, k)] + [(top + 1, None)]
        for (lo, hi) in wins:
            if hi is not None and hi < lo_bound:
                continue
            b = m.NewBoolVar('')
            if lo is not None and lo > lo_bound:
                m.Add(Lmin >= lo).OnlyEnforceIf(b)
            if hi is not None:
                m.Add(Lmax <= hi).OnlyEnforceIf(b)
            opts.append(b)
        m.AddBoolOr(opts)
    total = sum(lib[g]['size'] * t[x, g] for x in range(n) for g in lib)
    if upper is not None:
        m.Add(total <= upper)
    m.Minimize(total)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = time_limit
    s.parameters.num_search_workers = workers
    s.parameters.log_search_progress = log
    st = s.Solve(m)
    name = s.StatusName(st)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        types = [next(g for g in lib if s.Value(t[x, g])) for x in range(n)]
        ors = [next(i for i in range(3) if s.Value(o[x, i])) for x in range(n)]
        return dict(status=name, order=int(s.ObjectiveValue()), bound=int(s.BestObjectiveBound()),
                    types=types, u_edge=[adj[x][ors[x]] for x in range(n)], ncycles=len(cycles), maxlen=maxlen)
    return dict(status=name, order=None, ncycles=len(cycles), maxlen=maxlen)


# ---------- explicit expansion ----------
H7E = [('v', 'a'), ('a', 'b'), ('b', 'w'), ('c', 'v'), ('w', 'd'), ('a', 'c'), ('c', 'u'), ('u', 'd'), ('d', 'b')]


def gadget_graph(g):
    """returns (vertex list, edge list, attachments dict {'u':..,'v':..,'w':..})"""
    if g == 'V1':
        return ['p'], [], dict(u='p', v='p', w='p')
    if g == 'T3':
        return ['p', 'q', 'r'], [('p', 'q'), ('q', 'r'), ('r', 'p')], dict(u='p', v='q', w='r')
    if g == 'H7':
        return list('uvwabcd'), H7E, dict(u='u', v='v', w='w')
    if g == 'H15':
        V = [p + X for X in 'AB' for p in 'uvwabcd'] + ['z']
        E = [(p + X, q + X) for X in 'AB' for p, q in H7E] + [('vA', 'vB'), ('wA', 'z'), ('z', 'wB')]
        return V, E, dict(u='z', v='uB', w='uA')
    raise ValueError(g)


def expand(adj, types, u_edge):
    """Explicit expanded graph as adjacency lists. u_edge[x] = neighbour of x whose edge carries attachment u."""
    n = len(adj)
    off = []; cur = 0; names = []
    port = {}
    edges = []
    for x in range(n):
        V, E, att = gadget_graph(types[x])
        pos = {v: cur + i for i, v in enumerate(V)}
        off.append(cur)
        for a, b in E:
            edges.append((pos[a], pos[b]))
        others = [w for w in adj[x] if w != u_edge[x]]
        assert len(others) == 2 and u_edge[x] in adj[x]
        port[x, u_edge[x]] = pos[att['u']]
        port[x, others[0]] = pos[att['v']]
        port[x, others[1]] = pos[att['w']]
        cur += len(V)
    for x in range(n):
        for w in adj[x]:
            if x < w:
                edges.append((port[x, w], port[w, x]))
    N = cur
    A = [set() for _ in range(N)]
    for a, b in edges:
        assert a != b
        assert b not in A[a], 'multi-edge'
        A[a].add(b); A[b].add(a)
    assert all(len(s) == 3 for s in A), 'not cubic'
    return [sorted(s) for s in A]


def to_g6(adj):
    n = len(adj)
    assert n <= 258047
    if n <= 62:
        head = [n + 63]
    else:
        head = [126, ((n >> 12) & 63) + 63, ((n >> 6) & 63) + 63, (n & 63) + 63]
    bits = []
    S = [set(a) for a in adj]
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if i in S[j] else 0)
    while len(bits) % 6:
        bits.append(0)
    body = []
    for i in range(0, len(bits), 6):
        v = 0
        for b in bits[i:i + 6]:
            v = (v << 1) | b
        body.append(v + 63)
    return ''.join(map(chr, head + body))


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('g6file')
    ap.add_argument('--k', type=int, required=True)
    ap.add_argument('--lib', default='V1,T3,H7,H15')
    ap.add_argument('--time', type=float, default=30.0)
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--upper', type=int, default=None)
    ap.add_argument('--mingirth', type=int, default=0)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    best = None
    t0 = time.time()
    res_all = []
    for ln, line in enumerate(open(a.g6file)):
        if not line.strip():
            continue
        adj = read_g6_line(line)
        if a.mingirth and girth(adj) < a.mingirth:
            continue
        up = a.upper if best is None else min(a.upper or 10 ** 9, best - 1)
        r = solve(adj, a.k, a.lib.split(','), time_limit=a.time, workers=a.workers, upper=up)
        r['line'] = ln; r['n'] = len(adj)
        if r['order'] is not None:
            r['g6'] = line.strip()
            res_all.append(r)
            if best is None or r['order'] < best:
                best = r['order']
            print(f"line {ln} n={len(adj)} -> {r['status']} order={r['order']} bound={r['bound']} cyc={r['ncycles']} "
                  f"types={''.join({'V1':'1','T3':'3','H7':'7','H15':'F'}[g] for g in r['types'])}", flush=True)
        elif r['status'] not in ('INFEASIBLE',):
            print(f"line {ln} n={len(adj)} -> {r['status']} (undecided)", flush=True)
            res_all.append(r)
    print(f'done {a.g6file} k={a.k} best={best} time={time.time()-t0:.1f}s', flush=True)
    if a.out:
        json.dump(res_all, open(a.out, 'w'))
