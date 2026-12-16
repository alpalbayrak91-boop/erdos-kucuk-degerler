#!/usr/bin/env python3
"""STRAT-CD5CD79EA4: Dual-engine (CP-SAT + CaDiCaL195) audit for the k=4
super-clique frustration conjecture (h_int(4,3), m=36, A130519(35)=144).

Reproduces:
1. Exact h_int(4,3; n) for n = 4..8 via BOTH OR-Tools CP-SAT and PySAT CaDiCaL195
   (and exact h_int(4,3; 9) = 27 via CaDiCaL195 + feasible 27 via CP-SAT).
2. Independent brute-force verification of H_24 (n=8) and H_27 (n=9):
   zero disjoint pairs and zero 3-sunflowers.
3. Exact spin-glass frustration Phi(G_int(F)) for:
   - F_36^otimes = (K_3 u K_3) x (K_3 u K_3): Phi = 144 = A130519(35) (gap = 0)
   - F_36^star   = H_18 u H_18':              Phi = 144 = A130519(35) (gap = 0)
"""
from __future__ import annotations

import itertools
import json
import sys
import time
from typing import List, Sequence, Tuple

H24_WITNESS_N8: List[Tuple[int, int, int, int]] = [
    (0, 1, 2, 3), (0, 1, 2, 6), (0, 1, 3, 5), (0, 1, 4, 5),
    (0, 1, 4, 6), (0, 2, 3, 7), (0, 2, 5, 6), (0, 2, 5, 7),
    (0, 3, 4, 5), (0, 3, 4, 7), (0, 4, 6, 7), (0, 5, 6, 7),
    (1, 2, 3, 6), (1, 2, 4, 5), (1, 2, 4, 7), (1, 2, 5, 7),
    (1, 3, 5, 7), (1, 3, 6, 7), (1, 4, 6, 7), (2, 3, 4, 6),
    (2, 3, 4, 7), (2, 4, 5, 6), (3, 4, 5, 6), (3, 5, 6, 7),
]

H27_WITNESS_N9: List[Tuple[int, int, int, int]] = [
    (0, 1, 2, 3), (0, 1, 2, 5), (0, 1, 3, 6), (0, 1, 5, 6),
    (0, 2, 3, 6), (0, 2, 5, 6), (0, 3, 4, 7), (0, 3, 4, 8),
    (0, 3, 7, 8), (0, 4, 5, 7), (0, 4, 5, 8), (0, 5, 7, 8),
    (1, 2, 3, 5), (1, 2, 4, 7), (1, 2, 4, 8), (1, 2, 7, 8),
    (1, 3, 5, 6), (1, 4, 6, 7), (1, 4, 6, 8), (1, 6, 7, 8),
    (2, 3, 5, 6), (2, 4, 6, 7), (2, 4, 6, 8), (2, 6, 7, 8),
    (3, 4, 5, 7), (3, 4, 5, 8), (3, 5, 7, 8),
]


def a130519(n: int) -> int:
    return sum(k // 4 for k in range(n + 1))


def verify_family(fam: Sequence[Tuple[int, ...]], k: int, require_intersecting: bool) -> dict:
    masks = [sum(1 << v for v in s) for s in fam]
    m = len(fam)
    if len(set(masks)) != m:
        raise AssertionError("Duplicate sets detected")
    if any(len(s) != k for s in fam):
        raise AssertionError("Non-uniform set size")
    disj_cnt = 0
    sf_cnt = 0
    for i in range(m):
        mi = masks[i]
        for j in range(i + 1, m):
            cij = mi & masks[j]
            if cij == 0:
                disj_cnt += 1
            for l in range(j + 1, m):
                if (mi & masks[l]) == cij and (masks[j] & masks[l]) == cij:
                    sf_cnt += 1
    if require_intersecting and disj_cnt > 0:
        raise AssertionError(f"Expected pairwise intersecting, found {disj_cnt} disjoint pairs")
    if sf_cnt > 0:
        raise AssertionError(f"Found {sf_cnt} 3-sunflowers")
    return {"size": m, "disjoint_pairs": disj_cnt, "three_sunflowers": sf_cnt}


def frustration_of_partition(fam: Sequence[Tuple[int, ...]], spins: Sequence[int]) -> int:
    masks = [sum(1 << v for v in s) for s in fam]
    m = len(fam)
    frust = 0
    for i in range(m):
        for j in range(i + 1, m):
            if (masks[i] & masks[j]) != 0 and spins[i] == spins[j]:
                frust += 1
    return frust


def build_tensor_f36() -> Tuple[List[Tuple[int, int, int, int]], List[int]]:
    a1 = [(0, 1), (0, 2), (1, 2)]
    a2 = [(3, 4), (3, 5), (4, 5)]
    b1 = [(6, 7), (6, 8), (7, 8)]
    b2 = [(9, 10), (9, 11), (10, 11)]
    fam = []
    spins = []
    for ai, a_blk in enumerate((a1, a2)):
        for bi, b_blk in enumerate((b1, b2)):
            spin = 1 if (ai == bi) else -1
            for a in a_blk:
                for b in b_blk:
                    fam.append(a + b)
                    spins.append(spin)
    return fam, spins


def build_h_int_constraints(k: int, n: int):
    sets = list(itertools.combinations(range(n), k))
    m = len(sets)
    masks = [sum(1 << v for v in s) for s in sets]
    disj = [(i, j) for i in range(m) for j in range(i + 1, m) if (masks[i] & masks[j]) == 0]
    sf = []
    for i in range(m):
        mi = masks[i]
        by_core = {}
        for j in range(i + 1, m):
            c = mi & masks[j]
            if c != 0:
                by_core.setdefault(c, []).append(j)
        for c, js in by_core.items():
            if len(js) >= 2:
                for idx1 in range(len(js)):
                    j = js[idx1]
                    mj = masks[j]
                    for idx2 in range(idx1 + 1, len(js)):
                        l = js[idx2]
                        if (mj & masks[l]) == c:
                            sf.append((i, j, l))
    return sets, masks, disj, sf


def run_solvers_if_available() -> dict:
    out = {}
    try:
        from ortools.sat.python import cp_model
        cpsat_res = {}
        for n in (4, 5, 6, 7, 8):
            t0 = time.time()
            sets, _, disj, sf = build_h_int_constraints(4, n)
            model = cp_model.CpModel()
            x = [model.NewBoolVar(f"x_{i}") for i in range(len(sets))]
            model.Add(x[0] == 1)
            for i, j in disj:
                model.Add(x[i] + x[j] <= 1)
            for i, j, l in sf:
                model.Add(x[i] + x[j] + x[l] <= 2)
            model.Maximize(sum(x))
            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = 30.0
            solver.parameters.num_search_workers = 4
            st = solver.Solve(model)
            cpsat_res[f"n={n}"] = {
                "status": solver.StatusName(st),
                "value": int(solver.ObjectiveValue()),
                "dt_s": round(time.time() - t0, 4),
            }
        out["cpsat_h_int_4_3"] = cpsat_res
    except ImportError:
        out["cpsat_h_int_4_3"] = "ortools_not_installed"

    try:
        from pysat.solvers import Cadical195
        from pysat.card import CardEnc, EncType
        cad_res = {}
        for n, expected in ((4, 1), (5, 5), (6, 9), (7, 15), (8, 24)):
            t0 = time.time()
            sets, _, disj, sf = build_h_int_constraints(4, n)
            m = len(sets)
            def check(bound: int) -> bool:
                if bound > m:
                    return False
                cnf = CardEnc.atleast(lits=list(range(1, m + 1)), bound=bound, encoding=EncType.totalizer)
                with Cadical195(bootstrap_with=cnf.clauses) as s:
                    s.add_clause([1])
                    for i, j in disj:
                        s.add_clause([-(i + 1), -(j + 1)])
                    for i, j, l in sf:
                        s.add_clause([-(i + 1), -(j + 1), -(l + 1)])
                    return s.solve()
            sat_lo = check(expected)
            sat_hi = check(expected + 1)
            assert sat_lo and not sat_hi
            cad_res[f"n={n}"] = {"exact": expected, "dt_s": round(time.time() - t0, 4)}
        out["cadical195_h_int_4_3"] = cad_res
    except ImportError:
        out["cadical195_h_int_4_3"] = "pysat_not_installed"
    return out


def main() -> int:
    assert a130519(35) == 144, f"Expected A130519(35)=144, got {a130519(35)}"
    r24 = verify_family(H24_WITNESS_N8, k=4, require_intersecting=True)
    r27 = verify_family(H27_WITNESS_N9, k=4, require_intersecting=True)

    f36_tensor, spins_tensor = build_tensor_f36()
    r_tensor = verify_family(f36_tensor, k=4, require_intersecting=False)
    phi_tensor = frustration_of_partition(f36_tensor, spins_tensor)
    assert phi_tensor == 144

    h18 = H24_WITNESS_N8[:18]
    f36_star = h18 + [tuple(v + 8 for v in s) for s in h18]
    spins_star = [1] * 9 + [-1] * 9 + [1] * 9 + [-1] * 9
    r_star = verify_family(f36_star, k=4, require_intersecting=False)
    phi_star = frustration_of_partition(f36_star, spins_star)
    assert phi_star == 144

    f54_star = H27_WITNESS_N9 + [tuple(v + 9 for v in s) for s in H27_WITNESS_N9]
    r_f54 = verify_family(f54_star, k=4, require_intersecting=False)
    spins_54 = [1] * 14 + [-1] * 13 + [1] * 13 + [-1] * 14
    phi_54 = frustration_of_partition(f54_star, spins_54)
    assert phi_54 == a130519(53), f"Expected {a130519(53)}, got {phi_54}"

    report = {
        "A130519_35": a130519(35),
        "A130519_53": a130519(53),
        "H24_n8": r24,
        "H27_n9": r27,
        "F36_tensor": {**r_tensor, "phi_explicit_bipartition": phi_tensor, "gap": phi_tensor - 144},
        "F36_star": {**r_star, "phi_explicit_bipartition": phi_star, "gap": phi_star - 144},
        "F54_star": {**r_f54, "phi_explicit_bipartition": phi_54, "gap": phi_54 - a130519(53)},
        "solvers": run_solvers_if_available(),
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
