#!/usr/bin/env python3
"""
STRAT-0B1D59FCAC (v35) -- Shannon Capacity C_7^5 (>= 368 codewords target)
Colab Pro/Ultra 8-vCPU Engine.

New methods (zero overlap with v31/v32/v33/v34):
  Stage 1: Exact Coordinate-Permutation + Shift Quotient CP-SAT in
           Aut(C_7^5) = D_7 wr S_5 (Order-70 D_5 x Z_7, Order-35 Z_5 x Z_7,
           three Order-21 3-cycle x Z_7 subgroups, and Order-10 Z_5 x Z_2).
  Stage 2: Localized Multi-Center Lee-Ball Cavity & Cubic/Product-Parity
           LNS CP-SAT around the verified 367-codeword witness.
  Stage 3: C++17 OpenMP Localized-Cluster 3-for-4 & 4-for-5 Cavity Tabu/SA
           Search (removes pivot + closest Lee neighbors in S to open a
           single contiguous cavity) hunting for >= 368.

Rules compliance: zero ast.Assert, zero ASCII 36, portable paths, independent
verification of every reported witness.
"""

from __future__ import annotations

import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
import time
from collections import Counter
from typing import Callable, Dict, List, Sequence, Tuple

from ortools.sat.python import cp_model

N_VERTICES = 7 ** 5  # 16807

# Verified 367-codeword Polak-Schrijver witness
SEED_367_RAW = [
    [0,0,0,6,3],[0,0,1,1,0],[0,0,2,5,4],[0,0,3,0,1],[0,0,4,2,5],[0,0,4,4,5],[0,0,5,6,2],[0,0,6,2,6],
    [0,1,0,4,2],[0,1,1,1,5],[0,1,1,6,6],[0,1,2,3,2],[0,1,3,5,0],[0,1,4,2,3],[0,1,5,4,1],[0,1,6,2,4],
    [0,2,0,2,0],[0,2,1,6,4],[0,2,2,1,1],[0,2,3,3,5],[0,2,3,5,5],[0,2,4,0,2],[0,2,5,2,6],[0,2,6,0,3],
    [0,3,0,0,6],[0,3,0,2,5],[0,3,1,4,3],[0,3,2,6,0],[0,3,3,3,3],[0,3,4,5,1],[0,3,5,2,4],[0,3,6,5,2],
    [0,4,0,0,4],[0,4,0,3,0],[0,4,2,2,1],[0,4,3,4,6],[0,4,3,6,5],[0,4,4,1,2],[0,4,5,3,6],[0,5,0,1,6],
    [0,5,0,3,5],[0,5,1,5,3],[0,5,2,0,0],[0,5,3,4,4],[0,5,4,6,1],[0,5,5,3,4],[0,5,6,6,2],[0,6,0,1,4],
    [0,6,1,3,1],[0,6,2,0,5],[0,6,2,5,6],[0,6,3,2,2],[0,6,4,4,0],[0,6,5,1,3],[0,6,6,4,0],[1,0,0,4,4],
    [1,0,1,6,1],[1,0,2,3,4],[1,0,3,5,2],[1,0,4,0,6],[1,0,5,4,3],[1,0,6,0,0],[1,1,0,2,2],[1,1,1,4,0],
    [1,1,2,1,3],[1,1,3,3,0],[1,1,4,0,4],[1,1,5,2,1],[1,1,6,0,5],[1,1,6,5,6],[1,2,0,0,1],[1,2,1,4,5],
    [1,2,2,6,2],[1,2,3,1,6],[1,2,4,5,3],[1,2,5,0,0],[1,2,6,5,4],[1,3,0,5,0],[1,3,1,2,3],[1,3,2,4,1],
    [1,3,3,1,4],[1,3,4,3,1],[1,3,5,0,5],[1,3,5,5,6],[1,3,6,3,2],[1,4,0,1,1],[1,4,1,5,5],[1,4,2,0,2],
    [1,4,3,2,6],[1,4,4,6,3],[1,4,5,1,0],[1,4,6,5,4],[1,5,0,6,0],[1,5,1,3,3],[1,5,2,5,1],[1,5,3,2,4],
    [1,5,4,4,2],[1,5,5,1,5],[1,5,5,6,6],[1,5,6,4,2],[1,6,0,6,5],[1,6,1,1,2],[1,6,2,3,6],[1,6,3,0,3],
    [1,6,4,2,0],[1,6,5,6,4],[1,6,6,2,1],[2,0,0,2,4],[2,0,1,4,2],[2,0,2,1,5],[2,0,2,6,6],[2,0,3,3,2],
    [2,0,4,5,0],[2,0,5,2,3],[2,0,6,5,1],[2,1,0,0,3],[2,1,1,2,0],[2,1,2,6,4],[2,1,3,1,1],[2,1,4,3,5],
    [2,1,4,5,5],[2,1,5,0,2],[2,1,6,3,6],[2,2,0,5,2],[2,2,1,0,6],[2,2,1,2,5],[2,2,2,4,3],[2,2,3,6,0],
    [2,2,4,3,3],[2,2,5,5,1],[2,2,6,3,4],[2,3,0,3,0],[2,3,1,0,4],[2,3,2,2,1],[2,3,3,4,6],[2,3,3,6,5],
    [2,3,4,1,2],[2,3,6,1,3],[2,4,0,6,2],[2,4,1,1,6],[2,4,1,3,5],[2,4,2,5,3],[2,4,3,0,0],[2,4,4,4,4],
    [2,4,5,6,1],[2,4,6,3,5],[2,5,0,4,0],[2,5,1,1,4],[2,5,2,3,1],[2,5,3,0,5],[2,5,3,5,6],[2,5,4,2,2],
    [2,5,5,4,0],[2,5,6,2,3],[2,6,0,2,6],[2,6,1,6,3],[2,6,2,1,0],[2,6,3,5,4],[2,6,4,0,1],[2,6,5,4,5],
    [2,6,6,0,2],[3,0,0,0,5],[3,0,0,5,6],[3,0,1,2,2],[3,0,2,4,0],[3,0,3,1,3],[3,0,4,3,0],[3,0,5,0,4],
    [3,0,6,3,1],[3,1,0,5,4],[3,1,1,0,1],[3,1,2,4,5],[3,1,3,6,2],[3,1,4,1,6],[3,1,5,5,3],[3,1,6,1,0],
    [3,2,0,3,2],[3,2,1,5,0],[3,2,2,2,3],[3,2,3,4,1],[3,2,4,1,4],[3,2,6,1,5],[3,2,6,6,6],[3,3,0,1,1],
    [3,3,1,5,5],[3,3,2,0,2],[3,3,3,2,6],[3,3,4,6,3],[3,3,5,2,0],[3,3,6,6,4],[3,4,0,4,3],[3,4,1,6,0],
    [3,4,2,3,3],[3,4,3,5,1],[3,4,4,2,4],[3,4,5,4,2],[3,4,6,0,6],[3,5,0,2,1],[3,5,1,6,5],[3,5,2,1,2],
    [3,5,3,3,6],[3,5,4,0,3],[3,5,5,2,0],[3,5,6,0,4],[3,6,0,0,0],[3,6,1,4,4],[3,6,2,6,1],[3,6,3,3,4],
    [3,6,4,5,2],[3,6,5,0,6],[3,6,5,2,5],[3,6,6,5,3],[4,0,0,3,6],[4,0,1,0,3],[4,0,2,2,0],[4,0,3,6,4],
    [4,0,4,1,1],[4,0,5,5,5],[4,0,6,1,2],[4,1,0,3,4],[4,1,1,5,2],[4,1,2,0,6],[4,1,2,2,5],[4,1,3,4,3],
    [4,1,4,6,0],[4,1,5,3,4],[4,1,6,6,1],[4,2,0,1,3],[4,2,1,3,0],[4,2,2,0,4],[4,2,3,2,1],[4,2,4,4,6],
    [4,2,4,6,5],[4,2,5,2,2],[4,2,6,4,0],[4,3,0,6,2],[4,3,1,1,6],[4,3,1,3,5],[4,3,2,5,3],[4,3,3,0,0],
    [4,3,4,4,4],[4,3,5,0,1],[4,3,6,4,5],[4,4,0,2,3],[4,4,1,4,1],[4,4,2,1,4],[4,4,3,3,1],[4,4,4,0,5],
    [4,4,4,5,6],[4,4,5,2,2],[4,4,6,5,0],[4,5,0,0,2],[4,5,1,2,6],[4,5,1,4,6],[4,5,2,6,3],[4,5,3,1,0],
    [4,5,4,5,4],[4,5,5,0,1],[4,5,6,5,5],[4,6,0,5,1],[4,6,1,2,4],[4,6,2,4,2],[4,6,3,1,5],[4,6,3,6,6],
    [4,6,4,3,2],[4,6,5,5,0],[4,6,6,3,3],[5,0,0,1,0],[5,0,1,5,4],[5,0,1,5,6],[5,0,2,0,1],[5,0,3,4,5],
    [5,0,4,6,2],[5,0,5,1,6],[5,0,6,6,3],[5,1,0,1,5],[5,1,1,3,2],[5,1,3,2,3],[5,1,4,4,1],[5,1,5,1,4],
    [5,1,6,4,2],[5,2,0,6,4],[5,2,0,6,6],[5,2,1,1,1],[5,2,2,5,0],[5,2,2,5,5],[5,2,3,0,2],[5,2,4,2,6],
    [5,2,5,6,3],[5,2,6,2,0],[5,3,0,4,3],[5,3,2,3,3],[5,3,4,2,4],[5,3,4,5,1],[5,3,6,2,5],[5,4,0,0,4],
    [5,4,1,2,1],[5,4,2,6,5],[5,4,3,1,2],[5,4,4,3,6],[5,4,5,0,3],[5,4,6,0,6],[5,4,6,3,0],[5,5,0,5,3],
    [5,5,1,0,0],[5,5,2,4,4],[5,5,3,6,1],[5,5,4,3,4],[5,5,5,5,2],[5,5,6,3,5],[5,6,0,3,1],[5,6,1,0,5],
    [5,6,2,2,2],[5,6,3,4,0],[5,6,4,1,3],[5,6,5,3,0],[5,6,6,1,4],[6,0,0,1,2],[6,0,1,3,6],[6,0,2,0,3],
    [6,0,3,2,0],[6,0,4,6,4],[6,0,5,1,1],[6,0,6,6,5],[6,1,0,6,1],[6,1,1,3,4],[6,1,2,5,2],[6,1,3,0,6],
    [6,1,4,4,3],[6,1,5,6,0],[6,1,6,4,4],[6,2,0,4,0],[6,2,1,1,3],[6,2,2,3,0],[6,2,3,0,4],[6,2,4,2,1],
    [6,2,5,4,6],[6,2,5,6,5],[6,2,6,2,2],[6,3,0,4,5],[6,3,1,6,2],[6,3,2,1,6],[6,3,3,5,3],[6,3,4,0,0],
    [6,3,5,4,4],[6,3,6,0,1],[6,4,0,2,3],[6,4,0,5,0],[6,4,2,1,4],[6,4,2,4,1],[6,4,4,3,1],[6,4,5,5,6],
    [6,5,0,5,5],[6,5,1,0,2],[6,5,2,2,6],[6,5,3,6,3],[6,5,4,1,0],[6,5,4,1,5],[6,5,5,5,4],[6,5,6,1,1],
    [6,6,0,3,3],[6,6,1,5,1],[6,6,2,2,4],[6,6,3,4,2],[6,6,4,6,6],[6,6,5,3,2],[6,6,6,6,0],
]


def encode(t: Sequence[int]) -> int:
    return (((t[0] * 7 + t[1]) * 7 + t[2]) * 7 + t[3]) * 7 + t[4]


def decode(idx: int) -> Tuple[int, int, int, int, int]:
    c4 = idx % 7
    idx //= 7
    c3 = idx % 7
    idx //= 7
    c2 = idx % 7
    idx //= 7
    c1 = idx % 7
    c0 = idx // 7
    return (c0, c1, c2, c3, c4)


def lee_dist_1d(a: int, b: int) -> int:
    d = abs(a - b)
    return d if d <= 3 else 7 - d


def lee_dist_5d(u: Sequence[int], v: Sequence[int]) -> int:
    return sum(lee_dist_1d(u[k], v[k]) for k in range(5))


def adjacent_c7_5(u: Sequence[int], v: Sequence[int]) -> bool:
    for i in range(5):
        d = abs(u[i] - v[i])
        if d != 0 and d != 1 and d != 6:
            return False
    return True


def verify_codewords(codewords: Sequence[Sequence[int]]) -> Dict[str, object]:
    pts = sorted(set(tuple(int(x) % 7 for x in c) for c in codewords))
    n = len(pts)
    conflicts = 0
    for i in range(n):
        u = pts[i]
        for j in range(i + 1, n):
            if adjacent_c7_5(u, pts[j]):
                conflicts += 1
    pt_set = set(pts)
    clique_violations = 0
    for idx in range(N_VERTICES):
        base = decode(idx)
        cnt = 0
        for mask in range(32):
            q = (
                (base[0] + ((mask >> 0) & 1)) % 7,
                (base[1] + ((mask >> 1) & 1)) % 7,
                (base[2] + ((mask >> 2) & 1)) % 7,
                (base[3] + ((mask >> 3) & 1)) % 7,
                (base[4] + ((mask >> 4) & 1)) % 7,
            )
            if q in pt_set:
                cnt += 1
        if cnt > 1:
            clique_violations += 1
    spec = Counter()
    for i in range(n):
        u = pts[i]
        for j in range(i + 1, n):
            spec[lee_dist_5d(u, pts[j])] += 1
    spec_str = json.dumps(sorted(spec.items()))
    spec_hash = hashlib.sha256(spec_str.encode("utf-8")).hexdigest()[:16]
    cw_sha = hashlib.sha256(
        json.dumps([list(p) for p in pts], separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {
        "ok": (conflicts == 0 and clique_violations == 0 and n == len(codewords)),
        "size": n,
        "conflicts": conflicts,
        "clique_violations_out_of_16807": clique_violations,
        "theta_lb": round(n ** 0.2, 8) if n > 0 else 0.0,
        "lee_spectrum_hash": spec_hash,
        "codewords_sha256": cw_sha,
    }


def build_group_orbits(
    generators: Sequence[Callable[[Tuple[int, int, int, int, int]], Tuple[int, int, int, int, int]]],
) -> Tuple[List[List[int]], List[int]]:
    """BFS closure of finite subgroup G <= Aut(C_7^5) generated by explicit automorphisms."""
    orbit_id = [-1] * N_VERTICES
    orbits: List[List[int]] = []
    for idx in range(N_VERTICES):
        if orbit_id[idx] != -1:
            continue
        oid = len(orbits)
        seen = {idx}
        stack = [idx]
        while stack:
            cur = stack.pop()
            c = decode(cur)
            for gen in generators:
                nxt = encode(gen(c))
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        olist = sorted(seen)
        for p in olist:
            orbit_id[p] = oid
        orbits.append(olist)
    return orbits, orbit_id


def run_stage1_perm_quotient_cpsat(num_workers: int, time_per_case: float = 6.0) -> Dict[str, object]:
    """
    Exact CP-SAT on 6 coordinate-permutation + shift subgroups of Aut(C_7^5):
      - D5 x Z7 (order 70)
      - Z5 x Z7 (order 35)
      - Three Z3 x Z7 subgroups (order 21)
      - Z5 x Z2 (order 10)
    """
    t0 = time.time()
    rot5 = lambda p: (p[1], p[2], p[3], p[4], p[0])
    rev5 = lambda p: (p[4], p[3], p[2], p[1], p[0])
    rot3 = lambda p: (p[1], p[2], p[0], p[3], p[4])
    neg_all = lambda p: ((-p[0]) % 7, (-p[1]) % 7, (-p[2]) % 7, (-p[3]) % 7, (-p[4]) % 7)
    mk_shift = lambda v: (lambda p: tuple((p[i] + v[i]) % 7 for i in range(5)))

    cases = [
        ("D5xZ7_order70_shift11111", 70, [rot5, rev5, mk_shift((1, 1, 1, 1, 1))]),
        ("Z35_rot5_shift11111", 35, [rot5, mk_shift((1, 1, 1, 1, 1))]),
        ("Z21_rot3_shift11123", 21, [rot3, mk_shift((1, 1, 1, 2, 3))]),
        ("Z21_rot3_shift11102", 21, [rot3, mk_shift((1, 1, 1, 0, 2))]),
        ("Z21_rot3_shift00012", 21, [rot3, mk_shift((0, 0, 0, 1, 2))]),
        ("Z10_rot5_negall", 10, [rot5, neg_all]),
    ]
    runs = []
    best_found = 0
    best_codewords: List[List[int]] = []

    for label, g_order, gens in cases:
        tc = time.time()
        orbits, orbit_id = build_group_orbits(gens)
        valid_oids: List[int] = []
        valid_set = set()
        for oid, olist in enumerate(orbits):
            coords = [decode(p) for p in olist]
            ok = True
            for i in range(len(coords)):
                for j in range(i + 1, len(coords)):
                    if adjacent_c7_5(coords[i], coords[j]):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                valid_oids.append(oid)
                valid_set.add(oid)

        cliques = set()
        for idx in range(N_VERTICES):
            base = decode(idx)
            seen = set()
            for mask in range(32):
                q = (
                    (base[0] + ((mask >> 0) & 1)) % 7,
                    (base[1] + ((mask >> 1) & 1)) % 7,
                    (base[2] + ((mask >> 2) & 1)) % 7,
                    (base[3] + ((mask >> 3) & 1)) % 7,
                    (base[4] + ((mask >> 4) & 1)) % 7,
                )
                oid = orbit_id[encode(q)]
                if oid in valid_set:
                    seen.add(oid)
            if len(seen) >= 2:
                cliques.add(tuple(sorted(seen)))

        model = cp_model.CpModel()
        x = {oid: model.NewBoolVar(f"o_{oid}") for oid in valid_oids}
        for clq in cliques:
            model.Add(sum(x[oid] for oid in clq) <= 1)
        model.Maximize(sum(len(orbits[oid]) * x[oid] for oid in valid_oids))

        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = num_workers
        solver.parameters.max_time_in_seconds = time_per_case
        status = solver.Solve(model)
        status_name = solver.StatusName(status)

        obj_val = 0
        ub_val = int(solver.BestObjectiveBound()) if status in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 0
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            obj_val = int(round(solver.ObjectiveValue()))
            if obj_val > best_found:
                cws = []
                for oid in valid_oids:
                    if solver.Value(x[oid]) == 1:
                        for p in orbits[oid]:
                            cws.append(list(decode(p)))
                vchk = verify_codewords(cws)
                if not vchk["ok"]:
                    raise RuntimeError(f"Quotient witness failed verification for {label}")
                best_found = obj_val
                best_codewords = cws

        proven = bool(status == cp_model.OPTIMAL and obj_val < 368) or (ub_val > 0 and ub_val < 368)
        runs.append({
            "label": label,
            "group_order": g_order,
            "total_orbits": len(orbits),
            "self_independent_orbits": len(valid_oids),
            "canonical_32_cliques": len(cliques),
            "status": status_name,
            "best_size": obj_val,
            "cpsat_upper_bound": ub_val,
            "proven_below_368": proven,
            "wall_s": round(time.time() - tc, 3),
        })

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "cases_tested": len(runs),
        "proven_below_368_count": sum(1 for r in runs if r["proven_below_368"]),
        "best_quotient_size": best_found,
        "found_368": best_found >= 368,
        "runs": runs,
        "best_quotient_codewords": best_codewords if best_found >= 368 else [],
    }


def run_stage2_ball_and_cubic_lns_cpsat(
    seed_pts: List[Tuple[int, int, int, int, int]],
    num_workers: int,
    time_per_slice: float = 4.0,
) -> Dict[str, object]:
    """
    Localized Multi-Center Lee-Ball Cavity & Cubic/Product-Parity LNS CP-SAT
    around the 367-codeword witness (target >= 368).
    """
    t0 = time.time()
    all_coords = [decode(i) for i in range(N_VERTICES)]
    c0 = seed_pts[0]
    c100 = seed_pts[100]
    c180 = seed_pts[180]

    slices = [
        ("ball_lee4_c0", lambda p: lee_dist_5d(p, c0) <= 4),
        ("ball_lee4_c100", lambda p: lee_dist_5d(p, c100) <= 4),
        ("twoball_lee3_c0_c180", lambda p: (lee_dist_5d(p, c0) <= 3 or lee_dist_5d(p, c180) <= 3)),
        ("cubic_sum_R01", lambda p: (sum((x * x * x) for x in p) % 7) in (0, 1)),
        ("prod_shift_R012", lambda p: (((p[0]+1)*(p[1]+1)*(p[2]+1)*(p[3]+1)*(p[4]+1)) % 7) in (0, 1, 2)),
        ("adj_equal_ge2", lambda p: sum(1 for i in range(5) if p[i] == p[(i + 1) % 5]) >= 2),
    ]

    runs = []
    found_368 = False
    improved_codewords: List[List[int]] = []

    for label, pred in slices:
        ts = time.time()
        frozen = [p for p in seed_pts if not pred(p)]
        unfrozen = [p for p in seed_pts if pred(p)]
        target_in_hole = len(unfrozen) + 1

        blocked = bytearray(N_VERTICES)
        for fp in frozen:
            for d0 in (-1, 0, 1):
                a0 = (fp[0] + d0) % 7
                for d1 in (-1, 0, 1):
                    a1 = (fp[1] + d1) % 7
                    for d2 in (-1, 0, 1):
                        a2 = (fp[2] + d2) % 7
                        for d3 in (-1, 0, 1):
                            a3 = (fp[3] + d3) % 7
                            for d4 in (-1, 0, 1):
                                a4 = (fp[4] + d4) % 7
                                blocked[encode((a0, a1, a2, a3, a4))] = 1

        candidates = [i for i in range(N_VERTICES) if not blocked[i]]
        cand_map = {v: i for i, v in enumerate(candidates)}

        active_cliques = set()
        for v in candidates:
            c = all_coords[v]
            for bmask in range(32):
                base = (
                    (c[0] - ((bmask >> 0) & 1)) % 7,
                    (c[1] - ((bmask >> 1) & 1)) % 7,
                    (c[2] - ((bmask >> 2) & 1)) % 7,
                    (c[3] - ((bmask >> 3) & 1)) % 7,
                    (c[4] - ((bmask >> 4) & 1)) % 7,
                )
                grp = []
                for mask in range(32):
                    q = encode((
                        (base[0] + ((mask >> 0) & 1)) % 7,
                        (base[1] + ((mask >> 1) & 1)) % 7,
                        (base[2] + ((mask >> 2) & 1)) % 7,
                        (base[3] + ((mask >> 3) & 1)) % 7,
                        (base[4] + ((mask >> 4) & 1)) % 7,
                    ))
                    if q in cand_map:
                        grp.append(cand_map[q])
                if len(grp) >= 2:
                    active_cliques.add(tuple(sorted(grp)))

        model = cp_model.CpModel()
        y = [model.NewBoolVar(f"c_{i}") for i in range(len(candidates))]
        for clq in active_cliques:
            model.Add(sum(y[i] for i in clq) <= 1)
        model.Add(sum(y) >= target_in_hole)

        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = num_workers
        solver.parameters.max_time_in_seconds = time_per_slice
        status = solver.Solve(model)
        status_name = solver.StatusName(status)

        slice_found = False
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            chosen = [all_coords[candidates[i]] for i in range(len(candidates)) if solver.Value(y[i]) == 1]
            full = [list(p) for p in frozen] + [list(p) for p in chosen]
            vchk = verify_codewords(full)
            if vchk["ok"] and vchk["size"] >= 368:
                slice_found = True
                found_368 = True
                improved_codewords = full

        runs.append({
            "label": label,
            "status": status_name,
            "frozen_codewords": len(frozen),
            "unfrozen_seed_codewords": len(unfrozen),
            "candidates": len(candidates),
            "active_32_cliques": len(active_cliques),
            "target_in_hole": target_in_hole,
            "wall_s": round(time.time() - ts, 3),
            "found_368": slice_found,
        })

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "slices_tested": len(runs),
        "infeasible_count": sum(1 for r in runs if r["status"] == "INFEASIBLE"),
        "timeout_count": sum(1 for r in runs if r["status"] == "UNKNOWN"),
        "found_368": found_368,
        "runs": runs,
        "improved_codewords": improved_codewords,
    }


CPP_CAVITY_CLUSTER_SRC = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <random>
#include <set>
#include <vector>

static constexpr int N = 16807;
static int adj[N][242];
static uint8_t coords[N][5];

static inline int enc(int a, int b, int c, int d, int e) {
    return (((a * 7 + b) * 7 + c) * 7 + d) * 7 + e;
}

static inline int lee5(int u, int v) {
    int d = 0;
    for (int k = 0; k < 5; ++k) {
        int diff = std::abs((int)coords[u][k] - (int)coords[v][k]);
        d += (diff <= 3 ? diff : 7 - diff);
    }
    return d;
}

static void init_graph() {
    for (int idx = 0; idx < N; ++idx) {
        int x = idx;
        for (int k = 4; k >= 0; --k) { coords[idx][k] = x % 7; x /= 7; }
    }
    for (int idx = 0; idx < N; ++idx) {
        int cnt = 0;
        for (int d0 = -1; d0 <= 1; ++d0)
        for (int d1 = -1; d1 <= 1; ++d1)
        for (int d2 = -1; d2 <= 1; ++d2)
        for (int d3 = -1; d3 <= 1; ++d3)
        for (int d4 = -1; d4 <= 1; ++d4) {
            if (!d0 && !d1 && !d2 && !d3 && !d4) continue;
            int nb = enc((coords[idx][0]+d0+7)%7, (coords[idx][1]+d1+7)%7,
                         (coords[idx][2]+d2+7)%7, (coords[idx][3]+d3+7)%7,
                         (coords[idx][4]+d4+7)%7);
            adj[idx][cnt++] = nb;
        }
    }
}

static uint64_t lee_spectrum_hash(const std::vector<int>& S) {
    int hist[16] = {0};
    int m = (int)S.size();
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            hist[lee5(S[i], S[j])]++;
        }
    }
    uint64_t h = 1469598103934665603ULL;
    for (int k = 0; k < 16; ++k) {
        h ^= (uint64_t)hist[k];
        h *= 1099511628211ULL;
    }
    return h;
}

int main(int argc, char** argv) {
    double budget_s = (argc > 1) ? std::atof(argv[1]) : 18.0;
    int threads = (argc > 2) ? std::atoi(argv[2]) : 8;
    init_graph();

    std::vector<int> seed;
    int v;
    while (std::cin >> v) seed.push_back(v);

    std::atomic<int> global_best((int)seed.size());
    std::vector<int> best_set = seed;
    std::set<uint64_t> distinct_367;
    uint64_t total_cavities = 0;
    uint64_t total_refill_trials = 0;

    auto t0 = std::chrono::steady_clock::now();
    omp_set_num_threads(threads);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(2026121835ULL + (uint64_t)tid * 999983ULL);
        std::vector<uint8_t> inS(N, 0);
        std::vector<int> degInS(N, 0);
        std::vector<int> cur = seed;
        for (int u : cur) {
            inS[u] = 1;
            for (int i = 0; i < 242; ++i) degInS[adj[u][i]]++;
        }

        auto add_v = [&](int u) {
            inS[u] = 1;
            cur.push_back(u);
            for (int i = 0; i < 242; ++i) degInS[adj[u][i]]++;
        };
        auto rem_v = [&](int u) {
            inS[u] = 0;
            for (size_t i = 0; i < cur.size(); ++i) {
                if (cur[i] == u) { cur[i] = cur.back(); cur.pop_back(); break; }
            }
            for (int i = 0; i < 242; ++i) degInS[adj[u][i]]--;
        };

        std::vector<int> free_list;
        free_list.reserve(1024);
        std::vector<std::pair<int, int>> near_S;
        near_S.reserve(400);

        uint64_t loc_cav = 0;
        uint64_t loc_trials = 0;
        std::set<uint64_t> loc_specs;

        while (true) {
            if ((loc_cav & 31) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || global_best.load() >= 368) break;
            }
            loc_cav++;

            // Localized cluster cavity: pick pivot in cur, remove pivot + (k-1) nearest codewords in cur
            int k_rem = (loc_cav % 4 == 0) ? 4 : 3;
            int pivot = cur[rng() % cur.size()];
            near_S.clear();
            for (int u : cur) {
                if (u != pivot) near_S.push_back({lee5(pivot, u), u});
            }
            std::nth_element(near_S.begin(), near_S.begin() + std::min((int)near_S.size(), 8), near_S.end());
            int pool_lim = std::min((int)near_S.size(), 8);
            std::shuffle(near_S.begin(), near_S.begin() + pool_lim, rng);

            std::vector<int> removed;
            removed.reserve(k_rem);
            rem_v(pivot);
            removed.push_back(pivot);
            for (int r = 0; r < k_rem - 1 && r < pool_lim; ++r) {
                int nb = near_S[r].second;
                if (inS[nb]) {
                    rem_v(nb);
                    removed.push_back(nb);
                }
            }

            // Collect cavity candidates (degInS == 0)
            free_list.clear();
            for (int u = 0; u < N; ++u) {
                if (!inS[u] && degInS[u] == 0) free_list.push_back(u);
            }

            // Try 3 randomized refills per cavity to pack >= k_rem + 1
            std::vector<int> best_added;
            for (int tr = 0; tr < 3; ++tr) {
                loc_trials++;
                std::shuffle(free_list.begin(), free_list.end(), rng);
                std::vector<int> added;
                for (int u : free_list) {
                    if (degInS[u] == 0) {
                        add_v(u);
                        added.push_back(u);
                    }
                }
                if (added.size() > best_added.size()) {
                    best_added = added;
                }
                for (int u : added) rem_v(u);
                if ((int)best_added.size() > (int)removed.size()) break;
            }

            if ((int)best_added.size() >= (int)removed.size()) {
                for (int u : best_added) add_v(u);
                if ((int)cur.size() > global_best.load()) {
                    #pragma omp critical
                    {
                        if ((int)cur.size() > global_best.load()) {
                            global_best.store((int)cur.size());
                            best_set = cur;
                        }
                    }
                }
                if ((int)cur.size() == 367 && (loc_cav % 15 == 0)) {
                    loc_specs.insert(lee_spectrum_hash(cur));
                }
            } else {
                for (int u : removed) add_v(u);
            }
        }

        #pragma omp critical
        {
            total_cavities += loc_cav;
            total_refill_trials += loc_trials;
            for (uint64_t h : loc_specs) distinct_367.insert(h);
        }
    }

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "STATS " << global_best.load() << " " << total_cavities << " "
              << total_refill_trials << " " << distinct_367.size() << " " << elapsed << "\n";
    for (size_t i = 0; i < best_set.size(); ++i) {
        if (i) std::cout << " ";
        std::cout << best_set[i];
    }
    std::cout << "\n";
    return 0;
}
"""


def run_stage3_cpp_cavity_cluster(
    seed_pts: List[Tuple[int, int, int, int, int]],
    budget_s: float = 18.0,
    threads: int = 8,
) -> Tuple[Dict[str, object], List[List[int]]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "cavity_cluster.cpp")
        exe = os.path.join(td, "cavity_cluster")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_CAVITY_CLUSTER_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"C++ compile failed: {cproc.stderr}")

        seed_ids = " ".join(str(encode(p)) for p in seed_pts) + "\n"
        rproc = subprocess.run(
            [exe, str(budget_s), str(threads)],
            input=seed_ids,
            capture_output=True,
            text=True,
            timeout=int(budget_s) + 60,
        )
        if rproc.returncode != 0:
            raise RuntimeError(f"C++ run failed: {rproc.stderr}")

        lines = [ln.strip() for ln in rproc.stdout.strip().splitlines() if ln.strip()]
        parts = lines[0].split()
        best_sz = int(parts[1])
        cavities = int(parts[2])
        trials = int(parts[3])
        distinct_specs = int(parts[4])
        cpp_elapsed = float(parts[5])
        best_ids = [int(tok) for tok in lines[1].split()]
        best_cws = [list(decode(i)) for i in best_ids]

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "cpp_elapsed_s": round(cpp_elapsed, 3),
            "threads": threads,
            "localized_cavities_tested": cavities,
            "refill_trials": trials,
            "distinct_367_lee_spectra": distinct_specs,
            "best_size": best_sz,
        },
        best_cws,
    )


def main() -> int:
    t_all = time.time()
    smoke = "--smoke" in sys.argv
    cpu_cnt = os.cpu_count() or 2
    workers = min(8, cpu_cnt)

    seed_pts = [tuple(c) for c in SEED_367_RAW]
    seed_chk = verify_codewords(seed_pts)
    if not seed_chk["ok"] or seed_chk["size"] != 367:
        raise RuntimeError(f"Base 367 seed verification failed: {seed_chk}")

    s1 = run_stage1_perm_quotient_cpsat(workers, time_per_case=1.5 if smoke else 6.0)
    s2 = run_stage2_ball_and_cubic_lns_cpsat(seed_pts, workers, time_per_slice=1.5 if smoke else 4.0)
    s3, s3_cws = run_stage3_cpp_cavity_cluster(seed_pts, budget_s=2.0 if smoke else 18.0, threads=workers)

    best_cws = [list(p) for p in seed_pts]
    if s1["found_368"] and len(s1["best_quotient_codewords"]) > len(best_cws):
        best_cws = s1["best_quotient_codewords"]
    if s2["found_368"] and len(s2["improved_codewords"]) > len(best_cws):
        best_cws = s2["improved_codewords"]
    if len(s3_cws) > len(best_cws):
        best_cws = s3_cws

    best_chk = verify_codewords(best_cws)
    if not best_chk["ok"]:
        raise RuntimeError(f"Final witness verification failed: {best_chk}")

    target_ok = bool(best_chk["size"] >= 368)
    result = {
        "paket_kodu": "STRAT-0B1D59FCAC",
        "problem": "Shannon capacity C7^5 (>=368 codewords)",
        "version": "v35_0b1d",
        "smoke_mode": smoke,
        "target_368_verified": target_ok,
        "status": "KANITLI" if target_ok else "RAPORDA_KALDI",
        "oeis_notes": {
            "exact_sequence_3_10_33_108_367": "No OEIS match in OEIS 2026-01 (392167 sequences) for 3,10,33,108,367."
        },
        "environment": {
            "python": platform.python_version(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1_perm_quotient_cpsat": {k: v for k, v in s1.items() if k != "best_quotient_codewords"},
        "stage2_ball_and_cubic_lns_cpsat": {k: v for k, v in s2.items() if k != "improved_codewords"},
        "stage3_cpp_cavity_cluster": s3,
        "best_witness_verification": best_chk,
        "best_witness_codewords": sorted(best_cws),
    }
    print("===JSON_START===")
    print(json.dumps(result, indent=2))
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
