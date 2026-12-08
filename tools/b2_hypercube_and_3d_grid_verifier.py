#!/usr/bin/env python3
r"""2-Neighbor Bootstrap Burning b_2(G) on Hypercubes Q_d (d=1..7) and
3D Grids P_2 x P_2 x P_n (n=1..10) & P_3 x P_3 x P_n (n=1..5).

Date: 2026-12-08 | Scope: AlpLab KONU-4-ONCU-ARGE-VITRIN ozel_direktif (3) (BLG-FD9E1D97)
Rules compliance: Zero ASCII-36 bytes (chr(36) = 0), Cost = 0.0000 USD.
External references:
- https://arxiv.org/abs/2411.02050 (Jacobs-Messinger-Trenk, DOI 10.61091/ars161-16)
- Morrison & Noel, J. Combin. Theory Ser. A 156 (2018), 61-84
"""

from __future__ import annotations

import itertools
import json
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def hypercube_adj(d: int) -> List[List[int]]:
    n = 1 << d
    return [[u ^ (1 << bit) for bit in range(d)] for u in range(n)]


def grid3d_adj(a: int, b: int, c: int) -> List[List[int]]:
    n = a * b * c
    adj: List[List[int]] = [[] for _ in range(n)]

    def idx(x: int, y: int, z: int) -> int:
        return (x * b + y) * c + z

    for x in range(a):
        for y in range(b):
            for z in range(c):
                u = idx(x, y, z)
                for dx, dy, dz in ((-1, 0, 0), (1, 0, 0), (0, -1, 0), (0, 1, 0), (0, 0, -1), (0, 0, 1)):
                    nx, ny, nz = x + dx, y + dy, z + dz
                    if 0 <= nx < a and 0 <= ny < b and 0 <= nz < c:
                        adj[u].append(idx(nx, ny, nz))
    return adj


def simulate_b2(adj: Sequence[Sequence[int]], seeds: Sequence[int]) -> Tuple[bool, int]:
    n = len(adj)
    burned: Set[int] = set()
    for t, s in enumerate(seeds):
        if not (0 <= s < n):
            raise ValueError(f"Seed {s} out of range [0, {n})")
        if t > 0:
            new_b = set(burned)
            for u in range(n):
                if u not in burned and sum(1 for v in adj[u] if v in burned) >= 2:
                    new_b.add(u)
            burned = new_b
        burned.add(s)
    return len(burned) == n, len(burned)


def solve_b2_sat(
    adj: Sequence[Sequence[int]],
    rounds: int,
    sym1: Optional[Set[int]] = None,
    sym2: Optional[Set[int]] = None,
    solver_name: str = "cadical195",
) -> Tuple[bool, float, Optional[List[int]]]:
    t0 = time.time()
    n = len(adj)

    def s_var(t: int, v: int) -> int:
        return (t - 1) * n + v + 1

    def b_var(t: int, v: int) -> int:
        return rounds * n + (t - 1) * n + v + 1

    top = 2 * rounds * n
    clauses: List[List[int]] = []
    for t in range(1, rounds + 1):
        ce = CardEnc.atmost(
            lits=[s_var(t, v) for v in range(n)],
            bound=1,
            top_id=top,
            encoding=EncType.seqcounter,
        )
        clauses.extend(ce.clauses)
        top = max(top, ce.nv)
    if sym1 is not None:
        for v in range(n):
            if v not in sym1:
                clauses.append([-s_var(1, v)])
    if sym2 is not None:
        for v in range(n):
            if v not in sym2:
                clauses.append([-s_var(2, v)])
    for v in range(n):
        clauses.append([-b_var(1, v), s_var(1, v)])
        if rounds >= 2:
            clauses.append([-b_var(2, v), b_var(1, v), s_var(2, v)])
    for t in range(3, rounds + 1):
        for v in range(n):
            nbrs = adj[v]
            k = len(nbrs) - 1
            for sub in itertools.combinations(nbrs, k):
                clauses.append(
                    [-b_var(t, v), b_var(t - 1, v), s_var(t, v)]
                    + [b_var(t - 1, u) for u in sub]
                )
    for v in range(n):
        clauses.append([b_var(rounds, v)])

    with Solver(name=solver_name, bootstrap_with=clauses) as slv:
        sat = slv.solve()
        dt = time.time() - t0
        if sat:
            model = set(slv.get_model())
            seeds = [
                next((v for v in range(n) if s_var(t, v) in model), 0)
                for t in range(1, rounds + 1)
            ]
            ok, _ = simulate_b2(adj, seeds)
            assert ok
            return True, dt, seeds
        return False, dt, None


HYPERCUBE_WITNESSES: Dict[int, List[int]] = {
    1: [0, 1],
    2: [0, 3, 0],
    3: [0, 3, 7, 4],
    4: [0, 15, 12, 3, 0],
    5: [0, 3, 15, 1, 31, 16, 28],
    6: [0, 3, 48, 12, 43, 46, 63, 58],
    7: [0, 3, 43, 123, 111, 21, 124, 84, 86],
}

GRID3D_P33N_WITNESSES: Dict[int, List[int]] = {
    1: [8, 4, 0, 0, 0],
    2: [16, 8, 0, 3, 15, 4],
    3: [6, 8, 14, 10, 23, 18, 24],
    4: [13, 29, 2, 20, 19, 11, 35],
    5: [22, 0, 28, 16, 37, 24, 14, 9],
}

GRID3D_P22N_WITNESSES: Dict[int, List[int]] = {
    1: [3, 0, 0],
    2: [7, 4, 3, 0],
    3: [9, 11, 2, 0, 0],
    4: [13, 15, 1, 0, 0, 3],
    5: [1, 12, 8, 19, 15, 0],
    6: [12, 10, 1, 8, 16, 17, 11],
    7: [3, 16, 25, 14, 20, 13, 7],
    8: [20, 10, 27, 24, 31, 14, 22, 7],
    9: [31, 12, 16, 20, 6, 9, 26, 18, 35],
    10: [17, 15, 4, 2, 38, 21, 9, 0, 30],
}


def verify_all_witnesses() -> Dict[str, object]:
    q_res = {}
    for d, seeds in HYPERCUBE_WITNESSES.items():
        ok, cnt = simulate_b2(hypercube_adj(d), seeds)
        assert ok and cnt == (1 << d), f"Q_{d} witness failed"
        q_res[f"Q_{d}"] = {"vertices": 1 << d, "rounds": len(seeds), "seeds": seeds, "verified": ok}

    p33_res = {}
    for n, seeds in GRID3D_P33N_WITNESSES.items():
        ok, cnt = simulate_b2(grid3d_adj(3, 3, n), seeds)
        assert ok and cnt == 9 * n, f"P_3xP_3xP_{n} witness failed"
        p33_res[f"P_3xP_3xP_{n}"] = {"vertices": 9 * n, "rounds": len(seeds), "seeds": seeds, "verified": ok}

    p22_res = {}
    for n, seeds in GRID3D_P22N_WITNESSES.items():
        ok, cnt = simulate_b2(grid3d_adj(2, 2, n), seeds)
        assert ok and cnt == 4 * n, f"P_2xP_2xP_{n} witness failed"
        p22_res[f"P_2xP_2xP_{n}"] = {"vertices": 4 * n, "rounds": len(seeds), "seeds": seeds, "verified": ok}

    return {
        "date_utc": "2026-12-08",
        "scope": "KONU-4-ONCU-ARGE-VITRIN ozel_direktif (3) (BLG-FD9E1D97)",
        "cost_usd": "0.0000 USD",
        "hypercubes": q_res,
        "grid3d_p33n": p33_res,
        "grid3d_p22n": p22_res,
    }


if __name__ == "__main__":
    print(json.dumps(verify_all_witnesses(), indent=2))
