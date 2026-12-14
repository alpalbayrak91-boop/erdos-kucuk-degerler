#!/usr/bin/env python3
"""
STRAT-85F9E03B61 (v28): Shannon Capacity C7^5 (>= 368 target) on Colab
New methods vs v1..v27 & Modal v6:
  Stage 1: Cyclic-Subgroup Quotient-Orbit CP-SAT (Fresh Global Basins, zero V24_SEED freeze):
           Fixes cyclic shift subgroup H = <g> <= Z_7^5 of order 7 with max_k d_{C7}(0, t*g_k) >= 2
           (t=1,2,3), compressing 16,807 vertices into 2,401 orbits and 2,401 32-orbit cliques.
           Solves global quotient packing across multiple non-isomorphic generators g.
  Stage 2: 3-Layer Modular-Linear-Slice CP-SAT:
           Frees 3 consecutive residue classes (c . x) mod 7 in {r, r+1, r+2} (~3/7 of the torus,
           ~150-165 codewords unfrozen simultaneously) with full 32-clique constraints and warm start.
  Stage 3: C++17 OpenMP Multi-Basin Weighted-Tabu/DLS + High-Slack Cluster CP-SAT:
           Harvests diverse 367-codes from V24_SEED_367 and Stage 1 fresh basins, identifies
           minimum-conflict-degree (slack-1) bottleneck clusters of K=95 codewords, and runs
           exact OR-Tools CP-SAT on the induced unblocked subgraph for >= 368.
Outputs verified JSON between ===JSON_START=== and ===JSON_END===.
"""

import hashlib
import json
import os
import platform
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter

T0 = time.time()

try:
    import ortools
    from ortools.sat.python import cp_model
except ImportError:
    subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", "ortools"])
    import ortools
    from ortools.sat.python import cp_model

SMOKE = ("--smoke" in sys.argv)
NUM_WORKERS = min(8, os.cpu_count() or 2)

BUDGET_STAGE1_QUOTIENT_PER_GEN = 2.0 if SMOKE else 12.0
STAGE1_GENERATORS = (
    [(1, 2, 3, 1, 2), (1, 2, 3, 2, 4)]
    if SMOKE
    else [
        (1, 2, 3, 1, 2),
        (1, 2, 3, 2, 4),
        (1, 1, 2, 3, 4),
        (1, 2, 4, 3, 5),
        (1, 3, 2, 6, 4),
    ]
)

BUDGET_STAGE2_SLICE_PER_INST = 2.0 if SMOKE else 10.0
STAGE2_SLICE_SPECS = (
    [((1, 1, 1, 1, 1), 0), ((1, 2, 3, 1, 2), 0)]
    if SMOKE
    else [
        ((1, 1, 1, 1, 1), 0),
        ((1, 1, 1, 1, 1), 2),
        ((1, 2, 3, 1, 2), 0),
        ((1, 2, 3, 1, 2), 3),
        ((1, 2, 4, 3, 5), 1),
        ((1, 3, 2, 6, 4), 4),
    ]
)

BUDGET_STAGE3_CPP = 2.5 if SMOKE else 35.0
BUDGET_STAGE3_CLUSTER_PER_INST = 2.0 if SMOKE else 8.0
STAGE3_CLUSTER_COUNT = 2 if SMOKE else 8

V24_SEED_367 = [
    [0,0,0,6,3],[0,0,1,1,0],[0,0,2,5,4],[0,0,3,0,1],[0,0,4,4,5],[0,0,5,6,2],[0,0,6,2,6],
    [0,1,0,4,2],[0,1,1,1,5],[0,1,1,6,6],[0,1,2,3,2],[0,1,3,5,0],[0,1,4,2,3],[0,1,5,4,1],
    [0,1,6,2,4],[0,2,0,2,0],[0,2,1,6,4],[0,2,2,1,1],[0,2,3,3,5],[0,2,3,5,5],[0,2,4,0,2],
    [0,2,5,2,6],[0,2,6,0,3],[0,3,0,0,6],[0,3,0,2,5],[0,3,1,4,3],[0,3,2,6,0],[0,3,3,3,3],
    [0,3,4,5,1],[0,3,5,2,4],[0,3,6,5,2],[0,4,0,3,0],[0,4,1,0,4],[0,4,2,2,1],[0,4,3,6,5],
    [0,4,4,1,2],[0,4,5,3,6],[0,4,6,0,3],[0,5,0,1,6],[0,5,0,3,5],[0,5,1,5,3],[0,5,2,0,0],
    [0,5,3,4,4],[0,5,4,6,1],[0,5,5,3,4],[0,5,6,5,2],[0,6,0,1,4],[0,6,1,3,1],[0,6,2,0,5],
    [0,6,2,5,6],[0,6,3,2,2],[0,6,4,4,0],[0,6,5,1,3],[0,6,6,4,0],[1,0,0,4,4],[1,0,1,6,1],
    [1,0,2,3,4],[1,0,3,5,2],[1,0,4,0,6],[1,0,4,2,5],[1,0,5,4,3],[1,0,6,0,0],[1,1,0,2,2],
    [1,1,1,4,0],[1,1,2,1,3],[1,1,3,3,0],[1,1,4,0,4],[1,1,5,2,1],[1,1,6,0,5],[1,1,6,5,6],
    [1,2,0,0,1],[1,2,1,4,5],[1,2,2,6,2],[1,2,3,1,6],[1,2,4,5,3],[1,2,5,0,0],[1,2,6,5,4],
    [1,3,0,5,0],[1,3,1,2,3],[1,3,2,4,1],[1,3,3,1,4],[1,3,4,3,1],[1,3,5,0,5],[1,3,5,5,6],
    [1,3,6,3,2],[1,4,0,1,1],[1,4,1,5,5],[1,4,2,0,2],[1,4,3,2,6],[1,4,4,6,3],[1,4,5,1,0],
    [1,4,6,5,4],[1,5,0,6,0],[1,5,1,3,3],[1,5,2,5,1],[1,5,3,2,4],[1,5,4,4,2],[1,5,5,1,5],
    [1,5,5,6,6],[1,6,0,6,5],[1,6,1,1,2],[1,6,2,3,6],[1,6,3,0,3],[1,6,4,2,0],[1,6,5,6,4],
    [1,6,6,2,1],[2,0,0,2,4],[2,0,1,4,2],[2,0,2,1,5],[2,0,2,6,6],[2,0,3,3,2],[2,0,4,5,0],
    [2,0,5,2,3],[2,0,6,5,1],[2,1,0,0,3],[2,1,1,2,0],[2,1,2,6,4],[2,1,3,1,1],[2,1,4,5,5],
    [2,1,5,0,2],[2,1,6,3,6],[2,2,0,5,2],[2,2,1,0,6],[2,2,1,2,5],[2,2,2,4,3],[2,2,3,6,0],
    [2,2,4,3,4],[2,2,5,5,1],[2,2,6,3,4],[2,3,0,3,0],[2,3,1,0,4],[2,3,2,2,1],[2,3,3,4,6],
    [2,3,3,6,5],[2,3,4,1,2],[2,3,6,1,3],[2,4,0,6,2],[2,4,1,1,6],[2,4,1,3,5],[2,4,2,5,3],
    [2,4,3,0,0],[2,4,4,4,4],[2,4,5,6,1],[2,5,0,4,1],[2,5,1,1,4],[2,5,2,3,1],[2,5,3,0,5],
    [2,5,3,5,6],[2,5,4,2,2],[2,5,5,4,0],[2,5,6,2,3],[2,6,0,2,6],[2,6,0,4,6],[2,6,1,6,3],
    [2,6,2,1,0],[2,6,3,5,4],[2,6,4,0,1],[2,6,5,4,5],[2,6,6,0,2],[3,0,0,0,5],[3,0,1,2,2],
    [3,0,2,4,0],[3,0,3,1,3],[3,0,4,3,0],[3,0,5,0,4],[3,0,6,3,1],[3,1,0,5,4],[3,1,1,0,1],
    [3,1,2,4,5],[3,1,3,6,2],[3,1,4,1,6],[3,1,5,5,3],[3,1,6,1,0],[3,2,0,3,2],[3,2,1,5,0],
    [3,2,2,2,3],[3,2,3,4,1],[3,2,4,1,4],[3,2,5,3,2],[3,2,6,1,5],[3,2,6,6,6],[3,3,0,1,1],
    [3,3,1,5,5],[3,3,2,0,2],[3,3,3,2,6],[3,3,4,6,3],[3,3,5,2,0],[3,3,6,6,4],[3,4,0,4,3],
    [3,4,1,6,0],[3,4,2,3,3],[3,4,3,5,1],[3,4,4,2,4],[3,4,5,4,2],[3,4,6,0,6],[3,4,6,2,5],
    [3,5,0,2,1],[3,5,1,6,5],[3,5,2,1,2],[3,5,3,3,6],[3,5,4,0,3],[3,5,5,2,0],[3,5,6,0,4],
    [3,6,0,0,0],[3,6,1,4,4],[3,6,2,6,1],[3,6,3,3,4],[3,6,4,5,2],[3,6,5,0,6],[3,6,5,2,5],
    [3,6,6,5,3],[4,0,0,3,6],[4,0,0,5,6],[4,0,1,0,3],[4,0,2,2,0],[4,0,3,6,4],[4,0,4,1,1],
    [4,0,5,5,5],[4,0,6,1,2],[4,1,0,3,4],[4,1,1,5,2],[4,1,2,0,6],[4,1,2,2,5],[4,1,3,4,3],
    [4,1,4,6,0],[4,1,5,3,4],[4,1,6,6,1],[4,2,0,1,3],[4,2,1,3,0],[4,2,2,0,4],[4,2,3,2,1],
    [4,2,4,4,6],[4,2,4,6,5],[4,2,5,1,2],[4,2,6,4,0],[4,3,0,6,2],[4,3,1,1,6],[4,3,1,3,5],
    [4,3,2,5,3],[4,3,4,0,0],[4,3,4,4,4],[4,3,6,4,5],[4,4,0,2,3],[4,4,1,4,1],[4,4,2,1,4],
    [4,4,3,3,1],[4,4,4,0,5],[4,4,4,5,6],[4,4,5,2,2],[4,4,6,5,0],[4,5,0,0,2],[4,5,1,2,6],
    [4,5,1,4,6],[4,5,2,6,3],[4,5,3,1,0],[4,5,4,5,4],[4,5,5,0,1],[4,5,6,5,5],[4,6,0,5,1],
    [4,6,1,2,4],[4,6,2,4,2],[4,6,3,1,5],[4,6,3,6,6],[4,6,4,3,2],[4,6,5,5,0],[4,6,6,3,3],
    [5,0,0,1,0],[5,0,1,5,4],[5,0,2,0,1],[5,0,3,4,5],[5,0,4,6,2],[5,0,5,1,6],[5,0,6,6,3],
    [5,1,0,1,5],[5,1,1,3,2],[5,1,2,5,0],[5,1,3,2,3],[5,1,4,4,1],[5,1,5,1,4],[5,1,6,4,2],
    [5,2,0,6,4],[5,2,0,6,6],[5,2,1,1,1],[5,2,2,5,5],[5,2,3,0,2],[5,2,4,2,6],[5,2,5,6,3],
    [5,2,6,2,0],[5,3,0,4,3],[5,3,2,3,3],[5,3,2,6,0],[5,3,4,2,4],[5,3,4,5,1],[5,3,6,2,5],
    [5,4,0,0,4],[5,4,1,2,1],[5,4,2,6,5],[5,4,3,1,2],[5,4,4,3,6],[5,4,5,0,3],[5,4,6,0,6],
    [5,4,6,3,0],[5,5,0,5,3],[5,5,1,0,0],[5,5,2,4,4],[5,5,3,6,1],[5,5,4,3,4],[5,5,5,5,2],
    [5,5,6,3,5],[5,6,0,3,1],[5,6,1,0,5],[5,6,2,2,2],[5,6,3,4,0],[5,6,4,1,3],[5,6,5,3,0],
    [5,6,6,1,4],[6,0,0,1,2],[6,0,1,3,6],[6,0,2,0,3],[6,0,3,2,0],[6,0,3,2,5],[6,0,4,6,4],
    [6,0,5,1,1],[6,0,6,4,5],[6,0,6,6,5],[6,1,0,6,1],[6,1,1,3,4],[6,1,2,5,2],[6,1,3,0,6],
    [6,1,4,4,3],[6,1,5,6,0],[6,2,0,4,0],[6,2,1,1,3],[6,2,2,3,0],[6,2,3,0,4],[6,2,4,2,1],
    [6,2,5,4,6],[6,2,5,6,5],[6,2,6,2,2],[6,3,0,4,5],[6,3,1,6,2],[6,3,2,1,6],[6,3,3,5,3],
    [6,3,4,0,0],[6,3,5,4,4],[6,3,6,0,1],[6,4,0,2,3],[6,4,0,5,0],[6,4,2,4,1],[6,4,2,4,6],
    [6,4,4,3,1],[6,4,5,5,6],[6,5,0,5,5],[6,5,1,0,2],[6,5,2,2,4],[6,5,2,2,6],[6,5,3,6,3],
    [6,5,4,1,0],[6,5,4,1,5],[6,5,5,5,4],[6,5,6,1,1],[6,6,0,3,3],[6,6,1,5,1],[6,6,3,4,2],
    [6,6,4,6,6],[6,6,5,3,2],[6,6,6,6,0]
]


def to_idx(pt):
    return (((pt[0] * 7 + pt[1]) * 7 + pt[2]) * 7 + pt[3]) * 7 + pt[4]


def from_idx(idx):
    a4 = idx % 7; idx //= 7
    a3 = idx % 7; idx //= 7
    a2 = idx % 7; idx //= 7
    a1 = idx % 7; idx //= 7
    a0 = idx
    return [a0, a1, a2, a3, a4]


def lee_d(a, b):
    d = abs(a - b)
    return d if d <= 3 else 7 - d


def is_valid_orbit_generator(g):
    if all(x % 7 == 0 for x in g):
        return False
    for t in (1, 2, 3):
        if max(lee_d(0, (t * x) % 7) for x in g) <= 1:
            return False
    return True


def verify_codewords(codewords):
    pts = sorted({tuple(cw) for cw in codewords})
    n = len(pts)
    conflicts = 0
    lee_hist = Counter()
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            b = pts[j]
            ds = [lee_d(a[k], b[k]) for k in range(5)]
            if max(ds) <= 1:
                conflicts += 1
            ds.sort()
            lee_hist[tuple(ds)] += 1
    occ = bytearray(16807)
    for a in pts:
        occ[to_idx(a)] = 1
    clique_violations = 0
    deltas = [(d0, d1, d2, d3, d4)
              for d0 in (0, 1) for d1 in (0, 1) for d2 in (0, 1)
              for d3 in (0, 1) for d4 in (0, 1)]
    for c0 in range(7):
        for c1 in range(7):
            for c2 in range(7):
                for c3 in range(7):
                    for c4 in range(7):
                        s = 0
                        for d0, d1, d2, d3, d4 in deltas:
                            idx = (((((c0 + d0) % 7) * 7 + (c1 + d1) % 7) * 7 + (c2 + d2) % 7) * 7 + (c3 + d3) % 7) * 7 + (c4 + d4) % 7
                            s += occ[idx]
                        if s > 1:
                            clique_violations += 1
    canon = json.dumps([list(p) for p in pts], separators=(",", ":")).encode("utf-8")
    return {
        "ok": (conflicts == 0 and clique_violations == 0 and n == len(codewords)),
        "size": n,
        "conflicts": conflicts,
        "clique_violations_out_of_16807": clique_violations,
        "theta_lb": round(n ** 0.2, 8),
        "lee_spectrum_hash": hashlib.sha256(
            json.dumps(sorted([list(k), v] for k, v in lee_hist.items())).encode()
        ).hexdigest()[:16],
        "codewords_sha256": hashlib.sha256(canon).hexdigest(),
    }


def run_stage1_quotient_cpsat():
    t_s1 = time.time()
    results = []
    best_code = None
    best_size = 0
    deltas = [(d0, d1, d2, d3, d4)
              for d0 in (0, 1) for d1 in (0, 1) for d2 in (0, 1)
              for d3 in (0, 1) for d4 in (0, 1)]

    for g in STAGE1_GENERATORS:
        assert is_valid_orbit_generator(g), f"invalid generator {g}"
        # Normalize each orbit by its lexicographically smallest vertex (fixing x0=0 when g0 != 0)
        # g0 is non-zero mod 7 for all our generators, so every orbit has a unique representative with x0 == 0!
        inv_g0 = pow(g[0], -1, 7)
        orbit_of = [0] * 16807
        rep_pts = []
        rep_map = {}
        for x1 in range(7):
            for x2 in range(7):
                for x3 in range(7):
                    for x4 in range(7):
                        oid = len(rep_pts)
                        rep_pts.append((0, x1, x2, x3, x4))
                        rep_map[(x1, x2, x3, x4)] = oid
        for idx in range(16807):
            x0, x1, x2, x3, x4 = from_idx(idx)
            t = (-x0 * inv_g0) % 7
            rx1 = (x1 + t * g[1]) % 7
            rx2 = (x2 + t * g[2]) % 7
            rx3 = (x3 + t * g[3]) % 7
            rx4 = (x4 + t * g[4]) % 7
            orbit_of[idx] = rep_map[(rx1, rx2, rx3, rx4)]

        # Build the 2,401 distinct 32-orbit cliques (one for each c with c0 == 0)
        model = cp_model.CpModel()
        y = [model.NewBoolVar(f"o_{i}") for i in range(2401)]
        for c1 in range(7):
            for c2 in range(7):
                for c3 in range(7):
                    for c4 in range(7):
                        clq = []
                        for d0, d1, d2, d3, d4 in deltas:
                            idx = ((((d0 * 7 + (c1 + d1) % 7) * 7 + (c2 + d2) % 7) * 7 + (c3 + d3) % 7) * 7 + (c4 + d4) % 7)
                            clq.append(y[orbit_of[idx]])
                        model.AddAtMostOne(clq)

        # Symmetry break: fix orbit (0,0,0,0,0) == 1
        model.Add(y[0] == 1)
        model.Maximize(sum(y))

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = BUDGET_STAGE1_QUOTIENT_PER_GEN
        solver.parameters.num_search_workers = NUM_WORKERS
        solver.parameters.random_seed = 85001 + sum(g)
        status = solver.Solve(model)
        st_name = solver.StatusName(status)
        orbits_found = 0
        words_found = 0
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            chosen_orbits = [i for i in range(2401) if solver.Value(y[i]) == 1]
            orbits_found = len(chosen_orbits)
            words_found = 7 * orbits_found
            if words_found > best_size:
                code = []
                for oid in chosen_orbits:
                    base = rep_pts[oid]
                    for t in range(7):
                        code.append([(base[k] + t * g[k]) % 7 for k in range(5)])
                best_size = words_found
                best_code = code
        results.append({
            "generator": list(g),
            "status": st_name,
            "orbits": orbits_found,
            "codewords": words_found,
            "best_bound_orbits": round(solver.BestObjectiveBound(), 2),
            "wall_s": round(solver.WallTime(), 3),
        })
    return {
        "elapsed_s": round(time.time() - t_s1, 3),
        "generators_tested": len(results),
        "best_fresh_size": best_size,
        "runs": results,
        "best_fresh_code": best_code,
    }


def solve_unfrozen_cpsat(base_code, free_indices_set, target_size, time_limit_s, seed_val):
    """Exact CP-SAT on unfrozen vertices + all unblocked candidates with 32-clique constraints."""
    frozen_pts = [tuple(base_code[i]) for i in range(len(base_code)) if i not in free_indices_set]
    free_seed_pts = {tuple(base_code[i]) for i in free_indices_set}
    frozen_count = len(frozen_pts)
    need = target_size - frozen_count

    blocked = bytearray(16807)
    off3 = (-1, 0, 1)
    for a0, a1, a2, a3, a4 in frozen_pts:
        for d0 in off3:
            b0 = (a0 + d0) % 7
            for d1 in off3:
                b1 = (a1 + d1) % 7
                for d2 in off3:
                    b2 = (a2 + d2) % 7
                    for d3 in off3:
                        b3 = (a3 + d3) % 7
                        for d4 in off3:
                            b4 = (a4 + d4) % 7
                            blocked[(((b0 * 7 + b1) * 7 + b2) * 7 + b3) * 7 + b4] = 1

    cand_indices = [idx for idx in range(16807) if not blocked[idx]]
    cand_map = {idx: i for i, idx in enumerate(cand_indices)}

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(len(cand_indices))]

    deltas = [(d0, d1, d2, d3, d4)
              for d0 in (0, 1) for d1 in (0, 1) for d2 in (0, 1)
              for d3 in (0, 1) for d4 in (0, 1)]
    clique_count = 0
    for c0 in range(7):
        for c1 in range(7):
            for c2 in range(7):
                for c3 in range(7):
                    for c4 in range(7):
                        lits = []
                        for d0, d1, d2, d3, d4 in deltas:
                            idx = (((((c0 + d0) % 7) * 7 + (c1 + d1) % 7) * 7 + (c2 + d2) % 7) * 7 + (c3 + d3) % 7) * 7 + (c4 + d4) % 7
                            ci = cand_map.get(idx)
                            if ci is not None:
                                lits.append(x[ci])
                        if len(lits) >= 2:
                            model.AddAtMostOne(lits)
                            clique_count += 1

    model.Add(sum(x) >= need)
    for ci, idx in enumerate(cand_indices):
        pt = tuple(from_idx(idx))
        model.AddHint(x[ci], 1 if pt in free_seed_pts else 0)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.num_search_workers = NUM_WORKERS
    solver.parameters.random_seed = seed_val
    status = solver.Solve(model)
    st_name = solver.StatusName(status)

    new_code = None
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        chosen = [from_idx(cand_indices[i]) for i in range(len(cand_indices)) if solver.Value(x[i]) == 1]
        new_code = [list(p) for p in frozen_pts] + chosen

    return {
        "status": st_name,
        "frozen_codewords": frozen_count,
        "unfrozen_seed_codewords": len(free_indices_set),
        "candidates": len(cand_indices),
        "active_32_cliques": clique_count,
        "target_in_hole": need,
        "wall_s": round(solver.WallTime(), 3),
        "new_code": new_code,
    }


def run_stage2_modular_slices(base_code):
    t_s2 = time.time()
    runs = []
    found_code = None
    for idx_spec, (coeffs, r0) in enumerate(STAGE2_SLICE_SPECS):
        residues = {r0 % 7, (r0 + 1) % 7, (r0 + 2) % 7}
        free_set = {
            i for i, pt in enumerate(base_code)
            if (sum(coeffs[k] * pt[k] for k in range(5)) % 7) in residues
        }
        res = solve_unfrozen_cpsat(
            base_code, free_set, target_size=368,
            time_limit_s=BUDGET_STAGE2_SLICE_PER_INST,
            seed_val=85100 + idx_spec,
        )
        if res["new_code"] is not None:
            found_code = res["new_code"]
        res_log = {k: v for k, v in res.items() if k != "new_code"}
        res_log["coeffs"] = list(coeffs)
        res_log["residues"] = sorted(residues)
        runs.append(res_log)
        if found_code is not None:
            break
    infeasible_cnt = sum(1 for r in runs if r["status"] == "INFEASIBLE")
    timeout_cnt = sum(1 for r in runs if r["status"] == "UNKNOWN")
    return {
        "elapsed_s": round(time.time() - t_s2, 3),
        "slices_tested": len(runs),
        "infeasible_count": infeasible_cnt,
        "timeout_count": timeout_cnt,
        "found_368": (found_code is not None),
        "runs": runs,
        "found_code": found_code,
    }


CPP_DLS_SOURCE = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int N = 16807;
static int adj[N][242];
static int coord[N][5];

inline int lee_d(int a, int b) {
    int d = abs(a - b);
    return d <= 3 ? d : 7 - d;
}

void build_graph() {
    for (int idx = 0; idx < N; ++idx) {
        int t = idx;
        for (int k = 4; k >= 0; --k) { coord[idx][k] = t % 7; t /= 7; }
    }
    for (int idx = 0; idx < N; ++idx) {
        int cnt = 0;
        int a0 = coord[idx][0], a1 = coord[idx][1], a2 = coord[idx][2], a3 = coord[idx][3], a4 = coord[idx][4];
        for (int d0 = -1; d0 <= 1; ++d0) {
            int b0 = (a0 + d0 + 7) % 7;
            for (int d1 = -1; d1 <= 1; ++d1) {
                int b1 = (a1 + d1 + 7) % 7;
                for (int d2 = -1; d2 <= 1; ++d2) {
                    int b2 = (a2 + d2 + 7) % 7;
                    for (int d3 = -1; d3 <= 1; ++d3) {
                        int b3 = (a3 + d3 + 7) % 7;
                        for (int d4 = -1; d4 <= 1; ++d4) {
                            if (d0 == 0 && d1 == 0 && d2 == 0 && d3 == 0 && d4 == 0) continue;
                            int b4 = (a4 + d4 + 7) % 7;
                            int nb = (((b0 * 7 + b1) * 7 + b2) * 7 + b3) * 7 + b4;
                            adj[idx][cnt++] = nb;
                        }
                    }
                }
            }
        }
    }
}

int main(int argc, char** argv) {
    if (argc < 4) return 1;
    string seed_file = argv[1];
    double budget = atof(argv[2]);
    int n_threads = atoi(argv[3]);
    string out_file = argv[4];

    build_graph();

    vector<int> seed;
    {
        ifstream fin(seed_file);
        int x;
        while (fin >> x) seed.push_back(x);
    }

    auto t_start = chrono::steady_clock::now();
    atomic<long long> total_steps{0};
    atomic<long long> total_1conf{0};
    atomic<bool> found_368{false};
    vector<int> best_368;
    vector<vector<int>> best_367_pool;
    int best_slack1_count = -1;
    vector<int> best_slack1_code = seed;
    mutex mtx;

    #pragma omp parallel num_threads(n_threads)
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(850000ULL + tid * 100003ULL);

        vector<uint8_t> in_set(N, 0);
        vector<int> deg_in(N, 0);
        vector<int> cur;
        vector<int> tabu(N, 0);
        vector<int> weight(N, 1);

        auto load_code = [&](const vector<int>& code) {
            fill(in_set.begin(), in_set.end(), 0);
            fill(deg_in.begin(), deg_in.end(), 0);
            cur.clear();
            for (int v : code) {
                if (in_set[v]) continue;
                in_set[v] = 1;
                cur.push_back(v);
                for (int i = 0; i < 242; ++i) deg_in[adj[v][i]]++;
            }
        };

        auto add_v = [&](int v) {
            in_set[v] = 1;
            cur.push_back(v);
            for (int i = 0; i < 242; ++i) deg_in[adj[v][i]]++;
        };

        auto rem_v = [&](int v) {
            in_set[v] = 0;
            for (size_t i = 0; i < cur.size(); ++i) {
                if (cur[i] == v) { cur[i] = cur.back(); cur.pop_back(); break; }
            }
            for (int i = 0; i < 242; ++i) deg_in[adj[v][i]]--;
        };

        load_code(seed);
        long long steps = 0;
        long long one_conf = 0;
        int iter = 0;

        while (!found_368.load(memory_order_relaxed)) {
            if ((iter & 255) == 0) {
                double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                if (el >= budget) break;
            }
            iter++;
            steps++;

            // Collect 0-conflict and 1-conflict outside vertices
            vector<int> c0, c1;
            c0.reserve(32);
            c1.reserve(512);
            for (int v = 0; v < N; ++v) {
                if (!in_set[v]) {
                    if (deg_in[v] == 0) c0.push_back(v);
                    else if (deg_in[v] == 1) c1.push_back(v);
                }
            }

            if (!c0.empty()) {
                int v = c0[rng() % c0.size()];
                add_v(v);
                if ((int)cur.size() >= 368) {
                    lock_guard<mutex> lk(mtx);
                    if (!found_368.load()) {
                        found_368.store(true);
                        best_368 = cur;
                    }
                    break;
                }
                if ((int)cur.size() == 367) {
                    int s1 = (int)c1.size();
                    lock_guard<mutex> lk(mtx);
                    if (s1 > best_slack1_count) {
                        best_slack1_count = s1;
                        best_slack1_code = cur;
                    }
                    if (best_367_pool.size() < 24 && (rng() % 37 == 0)) {
                        best_367_pool.push_back(cur);
                    }
                }
                continue;
            }

            if ((int)cur.size() == 367) {
                one_conf += (long long)c1.size();
                if ((int)c1.size() > best_slack1_count) {
                    lock_guard<mutex> lk(mtx);
                    if ((int)c1.size() > best_slack1_count) {
                        best_slack1_count = (int)c1.size();
                        best_slack1_code = cur;
                    }
                }
            }

            // (1,1)-swap via a non-tabu 1-conflict vertex or ruin-and-recreate perturbation
            if (!c1.empty() && (iter % 180 != 0)) {
                int best_v = -1;
                int best_score = INT_MAX;
                int tries = min((int)c1.size(), 24);
                for (int t = 0; t < tries; ++t) {
                    int v = c1[rng() % c1.size()];
                    if (tabu[v] > iter && best_v != -1) continue;
                    int sc = weight[v];
                    if (sc < best_score) { best_score = sc; best_v = v; }
                }
                if (best_v == -1) best_v = c1[rng() % c1.size()];
                // Find the unique conflicting vertex in_set
                int blocker = -1;
                for (int i = 0; i < 242; ++i) {
                    int nb = adj[best_v][i];
                    if (in_set[nb]) { blocker = nb; break; }
                }
                if (blocker != -1) {
                    rem_v(blocker);
                    add_v(best_v);
                    tabu[blocker] = iter + 7 + (int)(rng() % 11);
                    weight[blocker]++;
                }
            } else {
                // Periodic k-ejection ruin-and-recreate (k in 5..8)
                int k_ej = 5 + (int)(rng() % 4);
                for (int r = 0; r < k_ej && !cur.empty(); ++r) {
                    int v = cur[rng() % cur.size()];
                    rem_v(v);
                    tabu[v] = iter + 5;
                }
            }
        }
        total_steps.fetch_add(steps);
        total_1conf.fetch_add(one_conf);
    }

    ofstream fout(out_file);
    fout << (found_368.load() ? 1 : 0) << " " << total_steps.load() << " "
         << total_1conf.load() << " " << best_slack1_count << "\n";
    const auto& out_code = found_368.load() ? best_368 : best_slack1_code;
    fout << out_code.size() << "\n";
    for (int v : out_code) fout << v << " ";
    fout << "\n";
    fout << best_367_pool.size() << "\n";
    for (const auto& c : best_367_pool) {
        fout << c.size();
        for (int v : c) fout << " " << v;
        fout << "\n";
    }
    return 0;
}
"""


def run_stage3_dls_and_slack_cpsat(base_code):
    t_s3 = time.time()
    with tempfile.TemporaryDirectory() as td:
        cpp_path = os.path.join(td, "dls_v28.cpp")
        bin_path = os.path.join(td, "dls_v28")
        seed_path = os.path.join(td, "seed.txt")
        out_path = os.path.join(td, "out.txt")
        with open(cpp_path, "w") as f:
            f.write(CPP_DLS_SOURCE)
        with open(seed_path, "w") as f:
            f.write(" ".join(str(to_idx(p)) for p in base_code) + "\n")
        subprocess.check_call(["g++", "-O3", "-std=c++17", "-fopenmp", cpp_path, "-o", bin_path])
        subprocess.check_call([bin_path, seed_path, str(BUDGET_STAGE3_CPP), str(NUM_WORKERS), out_path])
        lines = open(out_path).read().strip().splitlines()

    hdr = lines[0].split()
    found_368_dls = (int(hdr[0]) == 1)
    total_steps = int(hdr[1])
    total_1conf = int(hdr[2])
    best_slack1_cnt = int(hdr[3])
    out_indices = [int(x) for x in lines[2].split()]
    best_code = [from_idx(v) for v in out_indices]

    pool_cnt = int(lines[3])
    distinct_spectra = set()
    distinct_spectra.add(verify_codewords(best_code)["lee_spectrum_hash"])
    for i in range(pool_cnt):
        toks = [int(x) for x in lines[4 + i].split()]
        if toks[0] == 367:
            c = [from_idx(v) for v in toks[1:]]
            distinct_spectra.add(verify_codewords(c)["lee_spectrum_hash"])

    cluster_runs = []
    found_code = best_code if (found_368_dls and len(best_code) >= 368) else None

    if found_code is None:
        # Compute 1-conflict vertices around best_code and pick top high-slack clusters of K=95 codewords
        pts = best_code
        occ = bytearray(16807)
        for p in pts:
            occ[to_idx(p)] = 1
        off3 = (-1, 0, 1)
        deg_in = [0] * 16807
        for a0, a1, a2, a3, a4 in pts:
            for d0 in off3:
                b0 = (a0 + d0) % 7
                for d1 in off3:
                    b1 = (a1 + d1) % 7
                    for d2 in off3:
                        b2 = (a2 + d2) % 7
                        for d3 in off3:
                            b3 = (a3 + d3) % 7
                            for d4 in off3:
                                b4 = (a4 + d4) % 7
                                deg_in[(((b0 * 7 + b1) * 7 + b2) * 7 + b3) * 7 + b4] += 1
        slack1_centers = [from_idx(idx) for idx in range(16807) if not occ[idx] and deg_in[idx] == 1]
        rng = random.Random(852026)
        rng.shuffle(slack1_centers)
        for ci in range(min(STAGE3_CLUSTER_COUNT, len(slack1_centers))):
            center = slack1_centers[ci]
            # Sort codewords by L1 Lee distance to center and unfreeze K=95 closest codewords
            scored = sorted(
                range(len(pts)),
                key=lambda i: (sum(lee_d(pts[i][k], center[k]) for k in range(5)), i),
            )
            K = 95 if not SMOKE else 60
            free_set = set(scored[:K])
            res = solve_unfrozen_cpsat(
                pts, free_set, target_size=368,
                time_limit_s=BUDGET_STAGE3_CLUSTER_PER_INST,
                seed_val=85300 + ci,
            )
            if res["new_code"] is not None:
                found_code = res["new_code"]
            res_log = {k: v for k, v in res.items() if k != "new_code"}
            res_log["cluster_center"] = center
            cluster_runs.append(res_log)
            if found_code is not None:
                break

    return {
        "elapsed_s": round(time.time() - t_s3, 3),
        "dls_steps": total_steps,
        "dls_1conflict_hits": total_1conf,
        "best_slack1_vertex_count": best_slack1_cnt,
        "distinct_367_lee_spectra": len(distinct_spectra),
        "cluster_runs": cluster_runs,
        "cluster_infeasible_count": sum(1 for r in cluster_runs if r["status"] == "INFEASIBLE"),
        "cluster_timeout_count": sum(1 for r in cluster_runs if r["status"] == "UNKNOWN"),
        "best_code": found_code if found_code is not None else best_code,
    }


def main():
    seed_ver = verify_codewords(V24_SEED_367)
    assert seed_ver["ok"] and seed_ver["size"] == 367, f"Seed verification failed: {seed_ver}"

    s1 = run_stage1_quotient_cpsat()
    s1_best_code = s1.pop("best_fresh_code")

    best_code = V24_SEED_367
    if s1_best_code is not None and len(s1_best_code) >= 368:
        best_code = s1_best_code
        s2 = {"skipped": True, "reason": "Stage 1 reached >=368"}
        s3 = {"skipped": True, "reason": "Stage 1 reached >=368"}
    else:
        s2 = run_stage2_modular_slices(V24_SEED_367)
        s2_found = s2.pop("found_code")
        if s2_found is not None and len(s2_found) >= 368:
            best_code = s2_found
            s3 = {"skipped": True, "reason": "Stage 2 reached >=368"}
        else:
            s3 = run_stage3_dls_and_slack_cpsat(V24_SEED_367)
            best_code = s3.pop("best_code")

    final_ver = verify_codewords(best_code)
    target_reached = (final_ver["ok"] and final_ver["size"] >= 368)

    payload = {
        "paket_kodu": "STRAT-85F9E03B61",
        "problem": "Shannon capacity C7^5 (>=368 codewords)",
        "version": "v28",
        "smoke_mode": SMOKE,
        "target_368_verified": target_reached,
        "status": "DOGRULANDI" if target_reached else "DOGRULANMADI",
        "oeis_notes": {
            "exact_sequence_3_10_33_108_367": "No OEIS match for 3,10,33,108,367 (alpha(C_7^d) for d=1..5; d=5 exact value open, known lower bound 367 by Polak-Schrijver 2019).",
            "related_prefix_3_10_33_108": ["A018920", "A060557", "A126184", "A255116", "A271943"],
        },
        "environment": {
            "python": platform.python_version(),
            "cpu_count": os.cpu_count(),
            "ortools_version": ortools.__version__,
            "num_workers": NUM_WORKERS,
            "total_elapsed_s": round(time.time() - T0, 3),
        },
        "stage1_quotient_orbit_cpsat": s1,
        "stage2_modular_linear_3slice_cpsat": s2,
        "stage3_dls_and_high_slack_cluster_cpsat": s3,
        "best_witness_verification": final_ver,
        "best_witness_codewords": sorted([list(p) for p in best_code]),
    }

    print("===JSON_START===")
    print(json.dumps(payload, indent=2))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
