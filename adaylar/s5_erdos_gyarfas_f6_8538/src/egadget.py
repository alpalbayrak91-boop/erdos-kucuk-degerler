#!/usr/bin/python3
"""Search for composite vertex gadgets (3-poles) built from blocks V1/T3/H7/H15 on a small base.

A composite gadget is described by a cubic graph Q+ with a marked vertex v0 ("outside"). Every other
vertex gets a block. Base cycles avoiding v0 become internal cycles of the gadget: their length interval
must miss every power of two (up to 2^k). Base cycles through v0 become attachment-to-attachment paths:
their minimum length is the distance between the corresponding attachments of the composite gadget.

Goal: minimise the gadget order subject to all three attachment distances >= d (or a given triple).
Every hit must be re-verified on the explicit graph by plain cycle enumeration (verify_gadget below).
"""
import sys, os, json, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from egopt import LIB, read_g6_line, cycles_upto, gadget_graph
from ortools.sat.python import cp_model


def solve_gadget(adj, v0, k, dtrip, lib_names=('V1', 'T3', 'H7', 'H15'), time_limit=30.0, workers=2, upper=None):
    n = len(adj)
    top = 2 ** k
    lib = {g: LIB[g] for g in lib_names}
    cycles = cycles_upto(adj, n)
    m = cp_model.CpModel()
    t = {(x, g): m.NewBoolVar(f't{x}_{g}') for x in range(n) for g in lib}
    o = {(x, i): m.NewBoolVar(f'o{x}_{i}') for x in range(n) for i in range(3)}
    y = {}
    ori = [g for g in lib if lib[g]['oriented']]
    for x in range(n):
        m.AddExactlyOne(t[x, g] for g in lib)
        m.AddExactlyOne(o[x, i] for i in range(3))
        m.AddBoolOr([o[x, 0]] + [t[x, g] for g in ori])
        for g in ori:
            for i in range(3):
                v = m.NewBoolVar('')
                m.AddBoolAnd([t[x, g], o[x, i]]).OnlyEnforceIf(v)
                m.AddBoolOr([t[x, g].Not(), o[x, i].Not(), v])
                y[x, g, i] = v
    m.Add(t[v0, 'V1'] == 1)
    idx = [{w: i for i, w in enumerate(adj[x])} for x in range(n)]
    nb0 = adj[v0]
    pair_d = {frozenset((nb0[0], nb0[1])): dtrip[0], frozenset((nb0[0], nb0[2])): dtrip[1], frozenset((nb0[1], nb0[2])): dtrip[2]}
    wins = [(None, 3)] + [(2 ** j + 1, 2 ** (j + 1) - 1) for j in range(2, k)] + [(top + 1, None)]
    for C in cycles:
        l = len(C)
        mn = []; mx = []
        through = v0 in C
        for a in range(l):
            x = C[a]
            if x == v0:
                continue
            p = C[a - 1]; q = C[(a + 1) % l]
            third = 3 - idx[x][p] - idx[x][q]
            for g, d in lib.items():
                if d['u'][0]:
                    mn.append(d['u'][0] * t[x, g])
                if d['u'][1]:
                    mx.append(d['u'][1] * t[x, g])
                if d['oriented'] and d['vw'][0] != d['u'][0]:
                    mn.append((d['vw'][0] - d['u'][0]) * y[x, g, third])
        if through:
            a = C.index(v0)
            need = pair_d[frozenset((C[a - 1], C[(a + 1) % l]))]
            m.Add((l - 2) + sum(mn) >= need)
        else:
            Lmin = l + sum(mn); Lmax = l + sum(mx)
            opts = []
            for (lo, hi) in wins:
                if hi is not None and hi < l:
                    continue
                b = m.NewBoolVar('')
                if lo is not None and lo > l:
                    m.Add(Lmin >= lo).OnlyEnforceIf(b)
                if hi is not None:
                    m.Add(Lmax <= hi).OnlyEnforceIf(b)
                opts.append(b)
            m.AddBoolOr(opts)
    total = sum(lib[g]['size'] * t[x, g] for x in range(n) for g in lib if x != v0)
    if upper is not None:
        m.Add(total <= upper)
    m.Minimize(total)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = time_limit
    s.parameters.num_search_workers = workers
    st = s.Solve(m)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        types = [next(g for g in lib if s.Value(t[x, g])) for x in range(n)]
        ors = [next(i for i in range(3) if s.Value(o[x, i])) for x in range(n)]
        return dict(status=s.StatusName(st), order=int(s.ObjectiveValue()), types=types,
                    u_edge=[adj[x][ors[x]] for x in range(n)], v0=v0)
    return dict(status=s.StatusName(st), order=None)


def build_gadget(adj, v0, types, u_edge):
    """explicit composite gadget: returns (adjacency lists, [three attachment vertices])"""
    n = len(adj)
    cur = 0; port = {}; edges = []
    for x in range(n):
        if x == v0:
            continue
        V, E, att = gadget_graph(types[x])
        pos = {v: cur + i for i, v in enumerate(V)}
        for a, b in E:
            edges.append((pos[a], pos[b]))
        if types[x] in ('V1',):
            for w in adj[x]:
                port[x, w] = pos['p']
        else:
            others = [w for w in adj[x] if w != u_edge[x]]
            port[x, u_edge[x]] = pos[att['u']]
            port[x, others[0]] = pos[att['v']]
            port[x, others[1]] = pos[att['w']]
        cur += len(V)
    for x in range(n):
        for w in adj[x]:
            if x < w and x != v0 and w != v0:
                edges.append((port[x, w], port[w, x]))
    A = [set() for _ in range(cur)]
    for a, b in edges:
        assert a != b and b not in A[a]
        A[a].add(b); A[b].add(a)
    atts = [port[w, v0] for w in adj[v0]]
    return [sorted(s) for s in A], atts


def verify_gadget(A, atts, k):
    """plain enumeration: degrees, cycle lengths (all), attachment distances. returns (ok, dists, cyclelens)"""
    n = len(A)
    degok = all(len(A[x]) == (2 if x in atts else 3) for x in range(n)) and len(set(atts)) == 3
    lens = set()
    sys.setrecursionlimit(100000)
    for s in range(n):
        on = [False] * n; on[s] = True
        def dfs(u, depth, second):
            for v in A[u]:
                if v == s:
                    if depth >= 2 and second < u:
                        lens.add(depth + 1)
                elif v > s and not on[v]:
                    on[v] = True
                    dfs(v, depth + 1, second if depth else v)
                    on[v] = False
        dfs(s, 0, -1)
    from collections import deque
    def bfs(src):
        d = {src: 0}; q = deque([src])
        while q:
            u = q.popleft()
            for v in A[u]:
                if v not in d:
                    d[v] = d[u] + 1; q.append(v)
        return d
    D = [bfs(a) for a in atts]
    dists = sorted([D[0][atts[1]], D[0][atts[2]], D[1][atts[2]]])
    bad = [2 ** j for j in range(2, k + 1) if 2 ** j in lens]
    conn = len(D[0]) == n
    return degok and conn and not bad, dists, sorted(lens)


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('g6file'); ap.add_argument('--k', type=int, default=6)
    ap.add_argument('--d', type=str, default='5,5,5'); ap.add_argument('--time', type=float, default=20.0)
    ap.add_argument('--upper', type=int, default=63)
    ap.add_argument('--lib', default='V1,T3,H7,H15')
    a = ap.parse_args()
    d = tuple(map(int, a.d.split(',')))
    dperms = sorted(set(itertools.permutations(d)))
    best = None; t0 = time.time()
    for ln, line in enumerate(open(a.g6file)):
        if not line.strip():
            continue
        adj = read_g6_line(line)
        for v0 in range(len(adj)):
            for dp in dperms:
                up = a.upper if best is None else min(a.upper, best['order'] - 1)
                r = solve_gadget(adj, v0, a.k, dp, a.lib.split(','), time_limit=a.time, upper=up)
                if r['order'] is not None:
                    A, atts = build_gadget(adj, v0, r['types'], r['u_edge'])
                    ok, dists, lens = verify_gadget(A, atts, a.k)
                    r.update(line=ln, g6=line.strip(), dreq=dp, verified=ok, dists=dists, cyclelens=lens, natt=len(A))
                    print(f"line {ln} v0={v0} d={dp} -> order={r['order']} ({r['status']}) verified={ok} dists={dists} "
                          f"types={[r['types'][x] for x in range(len(adj)) if x != v0]} cycles={lens}", flush=True)
                    if ok and (best is None or r['order'] < best['order']):
                        best = r
                elif r['status'] not in ('INFEASIBLE',):
                    print(f"line {ln} v0={v0} d={dp} -> {r['status']}", flush=True)
    print('BEST', json.dumps(best), f'time={time.time()-t0:.0f}s', flush=True)
