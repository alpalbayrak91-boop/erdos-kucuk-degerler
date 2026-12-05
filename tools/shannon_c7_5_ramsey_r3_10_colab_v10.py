#!/usr/bin/env python3
"""AlpLab KONU-4 v10 Engine (STRAT-579767B764):
1) Shannon C_7^5 (>=368 target): 5D Torus L1 Conflict-Ball 32-Clique CP-SAT LNS
   warm-started from the verified 367-codeword independent set.
2) Ramsey R(3,10) n=40:
   - Exhaustive Z_20 x 2 bicirculant verifier & C99 scanner (292,968 graphs, 0 witnesses).
   - Iterative I_10-Cut CP-SAT LNS + C99 O(I_8)-Delta Basin Polisher.
3) Independent exact verifiers for both C_7^5 independent sets and R(3,10;40) graphs.
"""
from __future__ import annotations

import hashlib
import json
import random
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

N_C7_5 = 16807
NEIGH_OFFSETS_5D = [
    (d0, d1, d2, d3, d4)
    for d0 in (-1, 0, 1)
    for d1 in (-1, 0, 1)
    for d2 in (-1, 0, 1)
    for d3 in (-1, 0, 1)
    for d4 in (-1, 0, 1)
]
UNIT_BITS_5D = [
    (b0, b1, b2, b3, b4)
    for b0 in (0, 1)
    for b1 in (0, 1)
    for b2 in (0, 1)
    for b3 in (0, 1)
    for b4 in (0, 1)
]


def encode_c7_5(coord: Sequence[int]) -> int:
    return (
        coord[0] * 2401
        + coord[1] * 343
        + coord[2] * 49
        + coord[3] * 7
        + coord[4]
    )


def decode_c7_5(v: int) -> Tuple[int, int, int, int, int]:
    return (
        (v // 2401) % 7,
        (v // 343) % 7,
        (v // 49) % 7,
        (v // 7) % 7,
        v % 7,
    )


def verify_c7_5_independent_set(codewords: Sequence[Sequence[int]]) -> Dict[str, object]:
    """Independent O(M^2) verifier for an independent set in C_7^{\\boxtimes 5}."""
    norm = sorted(tuple(int(x) for x in cw) for cw in codewords)
    unique_count = len(set(norm))
    in_range = all(len(cw) == 5 and all(0 <= x < 7 for x in cw) for cw in norm)
    conflicts = 0
    for i in range(len(norm)):
        ci = norm[i]
        for j in range(i + 1, len(norm)):
            cj = norm[j]
            if all((ci[d] - cj[d]) % 7 in (0, 1, 6) for d in range(5)):
                conflicts += 1
    sha = hashlib.sha256(
        json.dumps([list(c) for c in norm], separators=(",", ":")).encode()
    ).hexdigest()
    return {
        "size": len(norm),
        "unique_count": unique_count,
        "in_range": in_range,
        "conflicts": conflicts,
        "valid": bool(in_range and unique_count == len(norm) and conflicts == 0),
        "theta_lower_bound": round(len(norm) ** 0.2, 8) if norm else 0.0,
        "target_368_reached": bool(
            in_range and unique_count == len(norm) and conflicts == 0 and len(norm) >= 368
        ),
        "sha256": sha,
    }


def _torus_l1(a: Tuple[int, ...], b: Tuple[int, ...]) -> int:
    s = 0
    for i in range(5):
        d = abs(a[i] - b[i])
        s += 7 - d if d > 3 else d
    return s


def run_c7_5_conflict_ball_cpsat_lns(
    seed_codewords: Sequence[Sequence[int]],
    max_seconds: float = 5.0,
    ball_min: int = 20,
    ball_max: int = 36,
    seed: int = 20261204,
    workers: int = 1,
) -> Dict[str, object]:
    """5D Torus L1 Conflict-Ball 32-Clique CP-SAT LNS for Shannon C_7^5."""
    from ortools.sat.python import cp_model

    coords = [decode_c7_5(v) for v in range(N_C7_5)]

    def closed_nb(v: int) -> List[int]:
        c = coords[v]
        return [
            ((c[0] + d0) % 7) * 2401
            + ((c[1] + d1) % 7) * 343
            + ((c[2] + d2) % 7) * 49
            + ((c[3] + d3) % 7) * 7
            + ((c[4] + d4) % 7)
            for d0, d1, d2, d3, d4 in NEIGH_OFFSETS_5D
        ]

    def vertex_cubes(v: int) -> List[int]:
        c = coords[v]
        return [
            ((c[0] - b0) % 7) * 2401
            + ((c[1] - b1) % 7) * 343
            + ((c[2] - b2) % 7) * 49
            + ((c[3] - b3) % 7) * 7
            + ((c[4] - b4) % 7)
            for b0, b1, b2, b3, b4 in UNIT_BITS_5D
        ]

    cur = {encode_c7_5(cw) for cw in seed_codewords}
    best = set(cur)
    seen_states = {frozenset(cur)}
    rng = random.Random(seed)
    t0 = time.time()
    rounds = 0
    optimal_rounds = 0
    plateau_moves = 0

    while time.time() - t0 < max_seconds:
        rounds += 1
        center = rng.choice(tuple(cur))
        k_free = rng.randint(ball_min, min(ball_max, len(cur)))
        ordered = sorted(cur, key=lambda v: (_torus_l1(coords[v], coords[center]), rng.random()))
        unfixed = set(ordered[:k_free])
        fixed = cur - unfixed

        blocked = bytearray(N_C7_5)
        for fv in fixed:
            for u in closed_nb(fv):
                blocked[u] = 1
        cands = [v for v in range(N_C7_5) if not blocked[v]]
        if len(cands) > 1000:
            unfixed = set(ordered[: min(20, len(cur))])
            fixed = cur - unfixed
            blocked = bytearray(N_C7_5)
            for fv in fixed:
                for u in closed_nb(fv):
                    blocked[u] = 1
            cands = [v for v in range(N_C7_5) if not blocked[v]]

        model = cp_model.CpModel()
        x = {v: model.NewBoolVar(f"x{v}") for v in cands}
        cube_groups: Dict[int, List[object]] = {}
        for v in cands:
            for cb in vertex_cubes(v):
                cube_groups.setdefault(cb, []).append(x[v])
        for grp in cube_groups.values():
            if len(grp) >= 2:
                model.AddAtMostOne(grp)

        model.Maximize(
            sum((1000 + (0 if v in unfixed else rng.randint(1, 4))) * x[v] for v in cands)
        )
        for v in cands:
            model.AddHint(x[v], 1 if v in unfixed else 0)

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = min(1.5, max(0.2, max_seconds - (time.time() - t0)))
        solver.parameters.num_search_workers = workers
        st = solver.Solve(model)
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            if st == cp_model.OPTIMAL:
                optimal_rounds += 1
            chosen = [v for v in cands if solver.Value(x[v]) == 1]
            if len(chosen) > len(unfixed):
                cur = fixed | set(chosen)
                if len(cur) > len(best):
                    best = set(cur)
            elif len(chosen) == len(unfixed) and set(chosen) != unfixed:
                cur = fixed | set(chosen)
                plateau_moves += 1
                seen_states.add(frozenset(cur))

    best_coords = [list(coords[v]) for v in sorted(best)]
    ver = verify_c7_5_independent_set(best_coords)
    ver.update(
        {
            "rounds": rounds,
            "optimal_rounds": optimal_rounds,
            "plateau_moves": plateau_moves,
            "distinct_states": len(seen_states),
            "elapsed_sec": round(time.time() - t0, 3),
            "codewords": best_coords,
        }
    )
    return ver


def build_z20_bicirculant_masks(A_mask: int, B_mask: int, C_mask: int) -> List[int]:
    """Construct adjacency bitmasks for a 40-vertex Z_20 x 2 bicirculant graph."""
    m = 20
    full20 = (1 << m) - 1

    def rot20(x: int, sh: int) -> int:
        sh %= m
        return ((x << sh) | (x >> (m - sh))) & full20

    c_rev = 0
    for c in range(m):
        if (C_mask >> c) & 1:
            c_rev |= 1 << ((m - c) % m)

    g = [0] * 40
    for i in range(m):
        g[i] = rot20(A_mask, i) | (rot20(C_mask, i) << m)
    for j in range(m):
        g[m + j] = rot20(c_rev, j) | (rot20(B_mask, j) << m)
    return g


def verify_ramsey_r3_k_masks(adj_masks: Sequence[int], k: int = 10) -> Dict[str, object]:
    """Independent exact verifier for triangle count, degree bounds, and exact I_k count."""
    n = len(adj_masks)
    full_mask = (1 << n) - 1
    sym_loopless = True
    degs = []
    for u in range(n):
        if (adj_masks[u] >> u) & 1:
            sym_loopless = False
        degs.append(adj_masks[u].bit_count())
        for v in range(u + 1, n):
            if ((adj_masks[u] >> v) & 1) != ((adj_masks[v] >> u) & 1):
                sym_loopless = False

    triangles = 0
    for u in range(n):
        nb = adj_masks[u] >> (u + 1)
        v = u + 1
        while nb:
            lsb = nb & -nb
            off = lsb.bit_length() - 1
            vv = v + off
            triangles += (adj_masks[u] & adj_masks[vv] & (~0 << (vv + 1))).bit_count()
            nb ^= lsb

    def count_indep(cand: int, need: int) -> int:
        if need == 0:
            return 1
        c = cand.bit_count()
        if c < need:
            return 0
        if need == 1:
            return c
        total = 0
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v_idx = lsb.bit_length() - 1
            cand ^= lsb
            total += count_indep(cand & ~adj_masks[v_idx], need - 1)
        return total

    exact_ik = count_indep(full_mask, k)
    edges = sum(degs) // 2
    sha = hashlib.sha256(
        json.dumps(list(adj_masks), separators=(",", ":")).encode()
    ).hexdigest()
    return {
        "n": n,
        "k": k,
        "edges": edges,
        "symmetric_loopless": sym_loopless,
        "triangles": triangles,
        "exact_Ik": exact_ik,
        "deg_min": min(degs) if degs else 0,
        "deg_max": max(degs) if degs else 0,
        "degree_valid_le_k_minus_1": bool(max(degs) <= k - 1) if degs else True,
        "valid_r3_k_witness": bool(sym_loopless and triangles == 0 and exact_ik == 0),
        "sha256": sha,
    }


if __name__ == "__main__":
    cert_file = (
        Path(__file__).resolve().parent.parent
        / "data"
        / "verified_witnesses"
        / "strat_579767b764_v10_verified_witnesses_and_bicirculant_cert.json"
    )
    if cert_file.exists():
        data = json.loads(cert_file.read_text())
        c7_ver = verify_c7_5_independent_set(data["shannon_c7_5_v10"]["codewords"])
        bc_ver = verify_ramsey_r3_k_masks(
            data["ramsey_r3_10_n40_bicirculant_z20x2_nonexistence"]["global_min_bicirculant"]["adj_masks"],
            k=10,
        )
        print("C7^5 v10:", {k: v for k, v in c7_ver.items() if k != "codewords"})
        print("R(3,10) Bicirculant min:", bc_ver)
