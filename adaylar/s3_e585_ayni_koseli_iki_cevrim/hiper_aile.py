#!/usr/bin/env python3
"""The hyperedge template for Erdos problem 585: triple systems on B = GP(m,2) (graph6 output).

usage: hiper_aile.py tam M [J]      full system T(m): four base triples, 4m/3 vertices a      (m = 0 mod 3)
       hiper_aile.py uc  M [J]      partial system: three base triples, m vertices a          (m = 0 mod 3)
       hiper_aile.py tam18 18 [J]   a different base for m = 18 only (tested for m = 18 only)
       hiper_aile.py tam18b 18 [J]  a second different base for m = 18 only
The optional J deletes J vertices a, one at a time: each time a vertex a of smallest degree, ties
broken by the largest vertex number.  Deleting a vertex a keeps the graph good (it is a subgraph).

B = GP(m,2): outer vertices x_0..x_{m-1} (cycle x_i x_{i+1}), inner vertices y_0..y_{m-1}
(edges y_i y_{i+2}), spokes x_i y_i, indices mod m.  Vertex numbers of G: u1 = 0, u2 = 1, w = 2,
then the vertices a (one per triple), then x_0..x_{m-1}, y_0..y_{m-1}.
u1 is adjacent to every other vertex; u2 to every vertex except w; w to u1 and to every a; and
every a to w, u1, u2 and to the three vertices of its triple.  A base triple is shifted by
i -> i + 3j (j = 0..m/3 - 1, indices mod m); the vertices a are numbered base triple by base triple.
Only graph6 lines are printed, so the output can be piped to dort_duzenli.py or cpsat_tek.py.
"""
import sys

from kubik_aile import g6, gp

# a vertex of B is (type, index): type 0 = x_index, type 1 = y_index
BASE = {
    "tam": [[(0, 1), (0, 11), (1, 6)], [(0, 8), (1, 2), (1, 5)],
            [(0, 7), (1, 1), (1, 10)], [(0, 0), (0, 3), (1, 9)]],
    "uc": [[(0, 11), (1, 0), (1, 7)], [(0, 1), (0, 5), (0, 10)], [(1, 2), (1, 3), (1, 11)]],
    "tam18": [[(0, 14), (1, 1), (1, 11)], [(0, 13), (1, 1), (1, 8)], [(0, 6), (0, 9), (1, 0)], [(0, 1), (0, 5), (1, 9)]],
    "tam18b": [[(1, 1), (1, 6), (1, 9)], [(0, 0), (0, 4), (1, 14)], [(0, 0), (1, 10), (1, 11)], [(0, 2), (0, 10), (0, 14)]],
}


def triples(m, kind):
    assert m % 3 == 0 and m >= 12, "m must be a multiple of 3, at least 12"
    assert kind not in ("tam18", "tam18b") or m == 18, "this base is only for m = 18"
    return [tuple(sorted(((i + 3 * j) % m) + (m if t else 0) for t, i in base))
            for base in BASE[kind] for j in range(m // 3)]


def graph(m, kind):
    b, eb = gp(m)
    h = triples(m, kind)
    a = len(h)
    n = a + b + 3
    av = list(range(3, 3 + a))
    bv = list(range(3 + a, n))
    e = {(0, v) for v in range(1, n)} | {(1, v) for v in range(3, n)} | {(2, x) for x in av}
    e |= {(bv[x], bv[y]) for x, y in eb}
    for t, tr in enumerate(h):
        e |= {(av[t], bv[v]) for v in tr}
    return n, sorted(e)


def delete_a(n, e, j):
    for _ in range(j):
        adj = [set() for _ in range(n)]
        for x, y in e:
            adj[x].add(y)
            adj[y].add(x)
        v = min(sorted(adj[2] - {0}), key=lambda a: (len(adj[a]), -a))
        shift = lambda x: x if x < v else x - 1
        e = sorted((shift(x), shift(y)) for x, y in e if v not in (x, y))
        n -= 1
    return n, e


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4) or sys.argv[1] not in BASE:
        sys.exit(__doc__)
    n, e = graph(int(sys.argv[2]), sys.argv[1])
    if len(sys.argv) == 4:
        n, e = delete_a(n, e, int(sys.argv[3]))
    print(g6(n, e))
