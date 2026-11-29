#!/usr/bin/env python3
"""Counterexamples for the hyperedge template (Erdos 585): the necessary conditions N1-N3 and the bad members T(12), T(18).

usage: hiper_karsi.py            (needs scipy; uses dort_duzenli.py)
Part 1: for each of N1, N2, N3 a small graph with one violating configuration; the explicit 4-regular
        subgraph named in the README is checked edge by edge, and the integer program finds one too.
Part 2: the members T(m) and the three-orbit systems for m = 12 and 18 contain a 4-regular subgraph;
        the violated condition among N1, N2, N3 is listed.  For m = 15, 21, 24, 27, 30 none is violated.
Part 3: all chords of the cubic family merged in pairs (every vertex of B in two sets of size 4), m = 14, 16.
Also N0 (adjacent b, b' in N(a)) and the m = 18 bases tam18, tam18b.
In the output a vertex of B is numbered x_i = i, y_i = m + i.
"""
import itertools
import sys

from dort_duzenli import four_regular_subgraph
from hiper_aile import graph, triples
from kubik_aile import gp


def build(m, h):
    """G for B = GP(m,2) and the triples (or larger sets) h: u1 = 0, u2 = 1, w = 2, a-vertices, x_i, y_i."""
    b, eb = gp(m)
    a = len(h)
    n = a + b + 3
    av = list(range(3, 3 + a))
    bv = list(range(3 + a, n))
    e = {(0, v) for v in range(1, n)} | {(1, v) for v in range(3, n)} | {(2, x) for x in av}
    e |= {(bv[x], bv[y]) for x, y in eb}
    for t, tr in enumerate(h):
        e |= {(av[t], bv[v]) for v in tr}
    return n, sorted(e), av, bv


def dist(m):
    b, eb = gp(m)
    adj = [[] for _ in range(b)]
    for x, y in eb:
        adj[x].append(y)
        adj[y].append(x)
    d = []
    for s in range(b):
        ds = {s: 0}
        q = [s]
        for v in q:
            for z in adj[v]:
                if z not in ds:
                    ds[z] = ds[v] + 1
                    q.append(z)
        d.append(ds)
    return d, adj


def is_four_regular(edges):
    deg = {}
    for x, y in edges:
        deg[x] = deg.get(x, 0) + 1
        deg[y] = deg.get(y, 0) + 1
    return bool(edges) and all(c == 4 for c in deg.values())


def check_explicit(e, sub, label):
    es = {tuple(sorted(p)) for p in e}
    ok = all(tuple(sorted(p)) in es for p in sub) and is_four_regular(sub)
    verts = sorted({v for p in sub for v in p})
    print(f"  explicit subgraph {label}: {len(verts)} vertices, {len(sub)} edges, all edges in G and 4-regular: {ok}")
    assert ok


def violations(m, h):
    """Which of N1, N2, N3 a system h (list of vertex sets of B) violates."""
    d, adj = dist(m)
    n1 = [(t, p) for t, tr in enumerate(h) for p in itertools.combinations(tr, 2) if d[p[0]].get(p[1], 99) == 2]
    cnt = {}
    for t, tr in enumerate(h):
        for v in tr:
            cnt.setdefault(v, []).append(t)
    n2 = [(v, ts) for v, ts in cnt.items() if len(ts) >= 3]
    n3 = [(s, t, sorted(set(h[s]) & set(h[t]))) for s, t in itertools.combinations(range(len(h)), 2)
          if len(set(h[s]) & set(h[t])) >= 2]
    return n1, n2, n3


def part1():
    m = 15
    print("Part 1: small examples on B = GP(15,2); a single violating configuration in each")
    # vertex numbering of B inside build(): x_i = i, y_i = m + i
    x = lambda i: i % m
    y = lambda i: m + i % m
    # N0: N(a) contains two adjacent vertices x0, x1 of B
    n, e, av, bv = build(m, [(x(0), x(1), y(7))])
    a, b0, b1 = av[0], bv[x(0)], bv[x(1)]
    sub = [(0, 1), (0, a), (0, b0), (0, b1), (1, a), (1, b0), (1, b1), (a, b0), (a, b1), (b0, b1)]
    print("N0: one vertex a with N(a) = {x_0, x_1, y_7}; x_0 and x_1 are adjacent in B; the set {u1, u2, a, x_0, x_1} is a K5")
    check_explicit(e, sub, "(K5 on u1,u2,a,b,b')")
    s = four_regular_subgraph(n, e)
    print(f"  n={n} edges={len(e)} integer program: four_regular_subgraph={0 if s is None else 1}"
          + ("" if s is None else f" |S|={len(s)}"))
    # N1: N(a) = {x0, x2, y7}; x0, x2 have the common neighbour x1 (B-distance 2)
    n, e, av, bv = build(m, [(x(0), x(2), y(7))])
    a, b0, b1, c = av[0], bv[x(0)], bv[x(2)], bv[x(1)]
    sub = [(0, a), (1, a), (0, b0), (1, b0), (0, b1), (1, b1), (0, c), (1, c), (a, b0), (a, b1), (b0, c), (b1, c)]
    print("N1: one vertex a with N(a) = {x_0, x_2, y_7}; common neighbour x_1; the set {u1, u2, a, x_0, x_2, x_1}")
    check_explicit(e, sub, "(u1,u2 to a,b,b',c; a-b, a-b', b-c, b'-c)")
    s = four_regular_subgraph(n, e)
    print(f"  n={n} edges={len(e)} integer program: four_regular_subgraph={0 if s is None else 1}"
          + ("" if s is None else f" |S|={len(s)}"))
    # N2: x0 is adjacent to three vertices a
    h = [(x(0), x(5), y(9)), (x(0), x(8), y(3)), (x(0), y(12), y(6))]
    n, e, av, bv = build(m, h)
    b0 = bv[x(0)]
    sub = [(2, av[0]), (2, av[1]), (2, av[2]), (0, av[0]), (0, av[1]), (0, av[2]), (1, av[0]), (1, av[1]),
           (1, av[2]), (b0, av[0]), (b0, av[1]), (b0, av[2]), (0, 2), (1, b0)]
    print("N2: x_0 adjacent to three vertices a_1, a_2, a_3; the set {u1, u2, w, x_0, a_1, a_2, a_3}")
    check_explicit(e, sub, "(w,u1,u2,x_0 to a_i; u1-w, u2-x_0)")
    s = four_regular_subgraph(n, e)
    print(f"  n={n} edges={len(e)} integer program: four_regular_subgraph={0 if s is None else 1}"
          + ("" if s is None else f" |S|={len(s)}"))
    # N3: two vertices a share the two B-neighbours x0 and y7 (distance 3 in B)
    h = [(x(0), y(7), x(11)), (x(0), y(7), y(2))]
    n, e, av, bv = build(m, h)
    b0, b1 = bv[x(0)], bv[y(7)]
    sub = [(0, av[0]), (0, av[1]), (0, b0), (0, b1), (1, av[0]), (1, av[1]), (1, b0), (1, b1),
           (av[0], b0), (av[0], b1), (av[1], b0), (av[1], b1)]
    print("N3: two vertices a, a' with the common B-neighbours x_0, y_7; the set {u1, u2, a, a', x_0, y_7} (octahedron)")
    check_explicit(e, sub, "(u1,u2 to a,a',b,b'; a,a' to b,b')")
    s = four_regular_subgraph(n, e)
    print(f"  n={n} edges={len(e)} integer program: four_regular_subgraph={0 if s is None else 1}"
          + ("" if s is None else f" |S|={len(s)}"))


def part2():
    print("\nPart 2: members of the two families")
    for kind, ms in (("tam", (12, 15, 18, 21, 24, 27, 30)), ("uc", (12, 15, 18, 21, 24, 27, 30)),
                     ("tam18", (18,)), ("tam18b", (18,))):
        for m in ms:
            h = triples(m, kind)
            n1, n2, n3 = violations(m, h)
            n_, e = graph(m, kind)
            line = f"{kind} m={m} n={n_} edges={len(e)} violations: N1={len(n1)} N2={len(n2)} N3={len(n3)}"
            if m in (12, 18):
                s = four_regular_subgraph(n_, e)
                line += f" integer program: four_regular_subgraph={0 if s is None else 1}"
                if s is not None:
                    line += f" |S|={len(s)}"
                if n3:
                    line += f" first N3 pair: a-vertices {n3[0][0]},{n3[0][1]} share B-vertices {n3[0][2]}"
                if n2:
                    line += f" first N2 vertex: {n2[0][0]} in triples {n2[0][1]}"
                if n1:
                    line += f" first N1: triple {n1[0][0]} pair {n1[0][1]}"
            print(line, flush=True)


def part3():
    print("\nPart 3: all 2m chords of F_3 merged in pairs; the chord (x_i, y_{i+3}) with the chord (x_{i+s}, y_{i+s-3}), i = 0..m-1")
    for m in (14, 16):
        for sh in (7, 9):
            h = [(i, m + (i + 3) % m, (i + sh) % m, m + (i + sh - 3) % m) for i in range(m)]
            assert all(len(set(t)) == 4 for t in h)
            cover = {}
            for t in h:
                for v in t:
                    cover[v] = cover.get(v, 0) + 1
            assert set(cover.values()) == {2} and len(cover) == 2 * m
            n, e, av, bv = build(m, h)
            s = four_regular_subgraph(n, e)
            print(f"m={m} s={sh}: {m} vertices a with |N(a)| = 4, n={n} edges={len(e)} integer program: "
                  f"four_regular_subgraph={0 if s is None else 1}" + ("" if s is None else f" |S|={len(s)}"), flush=True)


if __name__ == "__main__":
    part1()
    part2()
    part3()
