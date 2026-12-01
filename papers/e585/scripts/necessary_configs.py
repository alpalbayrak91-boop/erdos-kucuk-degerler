#!/usr/bin/env python3
"""The four configurations (N0)-(N3) of Lemma 5.1, as explicit graphs.  For each one this script
checks that it is 4-regular and finds two edge-disjoint Hamiltonian cycles (brute force), so each
configuration is itself bad.  usage: python3 papers/e585/scripts/necessary_configs.py"""
import itertools

CONF = {
    "N0": (["u1", "u2", "a", "b", "b'"], "all"),
    "N1": (["u1", "u2", "a", "b", "b'", "c"],
           [(u, x) for u in ("u1", "u2") for x in ("a", "b", "b'", "c")] + [("a", "b"), ("a", "b'"), ("c", "b"), ("c", "b'")]),
    "N2": (["u1", "u2", "w", "b", "a1", "a2", "a3"],
           [(x, ai) for ai in ("a1", "a2", "a3") for x in ("w", "u1", "u2", "b")] + [("u1", "w"), ("u2", "b")]),
    "N3": (["u1", "u2", "a", "a'", "b", "b'"],
           [(u, x) for u in ("u1", "u2") for x in ("a", "a'", "b", "b'")] + [("a", "b"), ("a", "b'"), ("a'", "b"), ("a'", "b'")]),
}


def ham_cycles(V, E):
    s = V[0]
    for perm in itertools.permutations(V[1:]):
        if perm[0] > perm[-1]:
            continue
        cyc = (s,) + perm
        es = {frozenset((cyc[i], cyc[(i + 1) % len(cyc)])) for i in range(len(cyc))}
        if es <= E:
            yield cyc, es


for name, (V, E) in CONF.items():
    E = {frozenset(p) for p in (itertools.combinations(V, 2) if E == "all" else E)}
    deg = {v: sum(v in e for e in E) for v in V}
    cs = list(ham_cycles(V, E))
    pair = next(((c1, c2) for (c1, e1), (c2, e2) in itertools.combinations(cs, 2) if not e1 & e2), None)
    print(name, "vertices", len(V), "edges", len(E), "4-regular", set(deg.values()) == {4},
          "two edge-disjoint Hamiltonian cycles:", pair)
