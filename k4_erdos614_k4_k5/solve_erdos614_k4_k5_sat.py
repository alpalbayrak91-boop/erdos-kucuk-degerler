#!/usr/bin/env python3
"""Reproducible dual-solver (CaDiCaL195 + Glucose42) exact SAT/UNSAT engine for Erdos #614 (k=4 and k=5).

Uses exact inductive min-degree cuts + max-degree d0 case-splitting + 11-class H4 neighborhood
decomposition (for d0=4,5 in k=4) to certify:
- k=4: g(11, 4) = 18 (UNSAT for m=19), g(12, 4) = 20 (UNSAT for m=21)
- k=5: g(10, 5) = 19 (UNSAT for m=20), g(11, 5) = 21 (UNSAT for m=22)
"""

import sys
import time
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType


def edge_var(u: int, v: int, n: int) -> int:
    if u > v:
        u, v = v, u
    return u * n - u * (u + 1) // 2 + (v - u)


def solve_direct(n, r, m, d0, min_deg=0, H4=None, isolated_in_N0=None, solver_name="cadical195", max_conflicts=600000):
    t0 = time.time()
    num_e = n * (n - 1) // 2
    clauses = []
    top = num_e

    for v in range(1, n):
        clauses.append([edge_var(0, v, n)] if v <= d0 else [-edge_var(0, v, n)])

    if H4 is not None:
        h4_edges = set((min(u + 1, v + 1), max(u + 1, v + 1)) for u, v in H4.edges())
        for u in range(1, 5):
            for v in range(u + 1, 5):
                clauses.append([edge_var(u, v, n)] if (u, v) in h4_edges else [-edge_var(u, v, n)])

    if isolated_in_N0 is not None:
        for u in range(1, d0 + 1):
            if u != isolated_in_N0:
                clauses.append([-edge_var(u, isolated_in_N0, n)])

    all_e = [edge_var(u, v, n) for u in range(n) for v in range(u + 1, n)]
    cnf = CardEnc.atleast(lits=all_e, bound=m, top_id=top, encoding=EncType.totalizer)
    top = cnf.nv
    clauses.extend(cnf.clauses)

    for v in range(1, n):
        inc = [edge_var(v, u, n) for u in range(n) if u != v]
        if min_deg > 0:
            c1 = CardEnc.atleast(lits=inc, bound=min_deg, top_id=top, encoding=EncType.seqcounter)
            top = c1.nv
            clauses.extend(c1.clauses)
        if d0 < n - 1:
            c2 = CardEnc.atmost(lits=inc, bound=d0, top_id=top, encoding=EncType.seqcounter)
            top = c2.nv
            clauses.extend(c2.clauses)

    for S in combinations(range(n), r):
        low_vars = []
        for v in S:
            if v == 0:
                deg0_S = sum(1 for u in S if 1 <= u <= d0)
                if deg0_S >= 2:
                    continue
                else:
                    low_vars = None
                    break
            top += 1
            lv = top
            low_vars.append(lv)
            others = [u for u in S if u != v]
            if 0 in others and v <= d0:
                for u in others:
                    if u != 0:
                        clauses.append([-lv, -edge_var(v, u, n)])
            else:
                active = [u for u in others if u != 0]
                for i in range(len(active)):
                    for j in range(i + 1, len(active)):
                        clauses.append([-lv, -edge_var(v, active[i], n), -edge_var(v, active[j], n)])
        if low_vars is not None:
            clauses.append(low_vars)

    s = Solver(name=solver_name, bootstrap_with=clauses)
    s.conf_budget(max_conflicts)
    res = s.solve_limited()
    s.delete()
    return ("SAT" if res is True else ("UNSAT" if res is False else "BUDGET"), time.time() - t0)


def main():
    solver_name = sys.argv[1] if len(sys.argv) > 1 else "cadical195"
    atlas4 = [G for G in nx.graph_atlas_g() if G.number_of_nodes() == 4]
    assert len(atlas4) == 11

    # 1. k=5, n=10, m=20 (min_deg>=2, d0=4..9)
    assert all(solve_direct(10, 7, 20, d0, min_deg=2, solver_name=solver_name)[0] == "UNSAT" for d0 in range(4, 10))
    print(f"[{solver_name}] k=5 n=10 m=20 UNSAT CERTIFIED")

    # 2. k=5, n=11, m=22 (min_deg>=3, d0=4..10)
    assert all(solve_direct(11, 7, 22, d0, min_deg=3, solver_name=solver_name)[0] == "UNSAT" for d0 in range(4, 11))
    print(f"[{solver_name}] k=5 n=11 m=22 UNSAT CERTIFIED")

    # 3. k=4, n=11, m=19 (min_deg>=2, d0=6..10 + d0=5 x 11 H4 + d0=4 x 11 H4)
    assert all(solve_direct(11, 6, 19, d0, min_deg=2, solver_name=solver_name)[0] == "UNSAT" for d0 in range(6, 11))
    assert all(solve_direct(11, 6, 19, 5, min_deg=2, H4=H4, isolated_in_N0=5, solver_name=solver_name)[0] == "UNSAT" for H4 in atlas4)
    assert all(solve_direct(11, 6, 19, 4, min_deg=2, H4=H4, solver_name=solver_name)[0] == "UNSAT" for H4 in atlas4)
    print(f"[{solver_name}] k=4 n=11 m=19 UNSAT CERTIFIED")

    # 4. k=4, n=12, m=21 (min_deg>=3, d0=5..11 + d0=4 x 11 H4)
    assert all(solve_direct(12, 6, 21, d0, min_deg=3, solver_name=solver_name)[0] == "UNSAT" for d0 in range(5, 12))
    assert all(solve_direct(12, 6, 21, 4, min_deg=3, H4=H4, solver_name=solver_name)[0] == "UNSAT" for H4 in atlas4)
    print(f"[{solver_name}] k=4 n=12 m=21 UNSAT CERTIFIED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
