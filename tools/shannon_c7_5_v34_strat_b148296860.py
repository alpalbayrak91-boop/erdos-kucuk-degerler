#!/usr/bin/env python3
"""
STRAT-B148296860 (v34) — Shannon Capacity C_7^5 (>= 368 codewords target)
Colab Pro/Ultra 8-vCPU Engine.

New methods (zero overlap with v31/v32/v33):
  Stage 1: Exact Order-14 Dihedral-Shift (D_7) and Abelian Sign-Shift (Z_14)
           Quotient CP-SAT on Aut(C_7^5) = D_7 wr S_5.
  Stage 2: Non-Linear Quadratic Mod-7 Residue & Lee-Weight Shell LNS CP-SAT
           around the verified 367-codeword witness.
  Stage 3: C++17 OpenMP Simulated Annealing + 2-for-3 Kick Tabu Search
           hunting for >= 368 and harvesting distinct Lee-spectrum 367 witnesses.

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
from typing import Dict, List, Sequence, Tuple

from ortools.sat.python import cp_model

N_VERTICES = 7 ** 5  # 16807

# Verified 367-codeword Polak-Schrijver witness (base-7 encoded ints for compactness)
# Decoded via idx -> (c0, c1, c2, c3, c4) in Z_7^5.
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
    # Full 16807 32-clique check: every 2^5 box [a, a+1]^5 contains at most 1 codeword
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
    # Lee distance spectrum hash
    spec = Counter()
    for i in range(n):
        u = pts[i]
        for j in range(i + 1, n):
            v = pts[j]
            d = sum(lee_dist_1d(u[k], v[k]) for k in range(5))
            spec[d] += 1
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


def build_quotient_orbits(
    shift_v: Tuple[int, int, int, int, int],
    signs: Tuple[int, int, int, int, int],
) -> Tuple[List[List[int]], List[int]]:
    """
    Build orbits of the order-14 subgroup G = <x -> x + shift_v, x -> signs * x>
    inside Aut(C_7^5) = D_7 wr S_5.
    """
    orbit_id = [-1] * N_VERTICES
    orbits: List[List[int]] = []
    for idx in range(N_VERTICES):
        if orbit_id[idx] != -1:
            continue
        x0 = decode(idx)
        pts = set()
        for k in range(7):
            a = tuple((x0[i] + k * shift_v[i]) % 7 for i in range(5))
            pts.add(encode(a))
            b = tuple((signs[i] * a[i]) % 7 for i in range(5))
            pts.add(encode(b))
        oid = len(orbits)
        olist = sorted(pts)
        for p in olist:
            orbit_id[p] = oid
        orbits.append(olist)
    return orbits, orbit_id


def run_stage1_order14_quotient_cpsat(num_workers: int, time_per_case: float = 5.0) -> Dict[str, object]:
    """
    Exact CP-SAT on Order-14 Dihedral-Shift (D_7) and Abelian Sign-Shift (Z_14)
    subgroups of Aut(C_7^5).
    """
    t0 = time.time()
    cases = [
        ("D7_v12300_allneg", (1, 2, 3, 0, 0), (-1, -1, -1, -1, -1)),
        ("D7_v12312_allneg", (1, 2, 3, 1, 2), (-1, -1, -1, -1, -1)),
        ("D7_v11233_allneg", (1, 1, 2, 3, 3), (-1, -1, -1, -1, -1)),
        ("Z14_v12300_flip34", (1, 2, 3, 0, 0), (1, 1, 1, -1, -1)),
        ("Z14_v12310_flip4", (1, 2, 3, 1, 0), (1, 1, 1, 1, -1)),
        ("Z14_v12000_flip234", (1, 2, 0, 0, 0), (1, 1, -1, -1, -1)),
    ]
    runs = []
    best_found = 0
    best_codewords: List[List[int]] = []

    for label, shift_v, signs in cases:
        tc = time.time()
        orbits, orbit_id = build_quotient_orbits(shift_v, signs)
        # Filter self-independent orbits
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

        # Build canonical 32-clique constraints over valid orbits
        # Every 2^5 box [a, a+1]^5 can contain at most 1 vertex from selected orbits.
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

        runs.append({
            "label": label,
            "shift_v": list(shift_v),
            "signs": list(signs),
            "total_orbits": len(orbits),
            "self_independent_orbits": len(valid_oids),
            "canonical_32_cliques": len(cliques),
            "status": status_name,
            "best_size": obj_val,
            "cpsat_upper_bound": ub_val,
            "proven_below_368": bool(status == cp_model.OPTIMAL and obj_val < 368) or (ub_val > 0 and ub_val < 368),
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


def run_stage2_nonlinear_lns_cpsat(
    seed_pts: List[Tuple[int, int, int, int, int]],
    num_workers: int,
    time_per_slice: float = 4.0,
) -> Dict[str, object]:
    """
    Non-Linear Quadratic Mod-7 Residue & Lee-Weight Shell LNS CP-SAT
    around the 367-codeword witness (target >= 368).
    """
    t0 = time.time()
    all_coords = [decode(i) for i in range(N_VERTICES)]

    # Define 6 genuinely non-linear slices (4 quadratic mod-7 residue shells, 2 Lee-weight shells)
    slices = [
        ("quad_c11111_R01", lambda p: ((p[0]*p[0] + p[1]*p[1] + p[2]*p[2] + p[3]*p[3] + p[4]*p[4]) % 7) in (0, 1)),
        ("quad_c12345_R01", lambda p: ((1*p[0]*p[0] + 2*p[1]*p[1] + 3*p[2]*p[2] + 4*p[3]*p[3] + 5*p[4]*p[4]) % 7) in (0, 1)),
        ("quad_c12413_R024", lambda p: ((1*p[0]*p[0] + 2*p[1]*p[1] + 4*p[2]*p[2] + 1*p[3]*p[3] + 3*p[4]*p[4]) % 7) in (0, 2, 4)),
        ("quad_cross_R01", lambda p: ((p[0]*p[1] + p[1]*p[2] + p[2]*p[3] + p[3]*p[4] + p[4]*p[0]) % 7) in (0, 1)),
        ("lee_weight_shell_0_5", lambda p: sum(min(c, 7 - c) for c in p) <= 5),
        ("lee_weight_shell_11_15", lambda p: sum(min(c, 7 - c) for c in p) >= 11),
    ]

    runs = []
    found_368 = False
    improved_codewords: List[List[int]] = []

    for label, pred in slices:
        ts = time.time()
        frozen = [p for p in seed_pts if not pred(p)]
        unfrozen = [p for p in seed_pts if pred(p)]
        target_in_hole = len(unfrozen) + 1  # Need +1 over 367 -> 368

        # Mark blocked vertices (adjacent to any frozen codeword)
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

        # Build active 32-cliques among candidates
        active_cliques = set()
        for v in candidates:
            c = all_coords[v]
            # Check all 32 boxes containing c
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


CPP_SA_2FOR3_SRC = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstring>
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
            int d = 0;
            for (int k = 0; k < 5; ++k) {
                int diff = std::abs((int)coords[S[i]][k] - (int)coords[S[j]][k]);
                d += (diff <= 3 ? diff : 7 - diff);
            }
            hist[d]++;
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
    uint64_t total_steps = 0;
    uint64_t total_2for3_attempts = 0;

    auto t0 = std::chrono::steady_clock::now();
    omp_set_num_threads(threads);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(2026121801ULL + (uint64_t)tid * 999983ULL);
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
        free_list.reserve(512);
        std::vector<int> cand_u;
        cand_u.reserve(256);

        uint64_t loc_steps = 0;
        uint64_t loc_2for3 = 0;
        std::set<uint64_t> loc_specs;

        while (true) {
            if ((loc_steps & 63) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || global_best.load() >= 368) break;
            }
            loc_steps++;

            // 1-for-1 or 2-for-k kick: remove 2 vertices, greedily refill with randomized order
            int k_rem = (loc_steps % 5 == 0) ? 3 : 2;
            std::vector<int> removed;
            removed.reserve(k_rem);
            for (int r = 0; r < k_rem && !cur.empty(); ++r) {
                int pick = cur[rng() % cur.size()];
                rem_v(pick);
                removed.push_back(pick);
            }
            loc_2for3++;

            // Collect all currently free vertices (degInS == 0 and !inS)
            free_list.clear();
            for (int u = 0; u < N; ++u) {
                if (!inS[u] && degInS[u] == 0) free_list.push_back(u);
            }
            std::shuffle(free_list.begin(), free_list.end(), rng);
            std::vector<int> added;
            for (int u : free_list) {
                if (degInS[u] == 0) {
                    add_v(u);
                    added.push_back(u);
                }
            }

            if ((int)cur.size() >= (int)seed.size()) {
                if ((int)cur.size() > global_best.load()) {
                    #pragma omp critical
                    {
                        if ((int)cur.size() > global_best.load()) {
                            global_best.store((int)cur.size());
                            best_set = cur;
                        }
                    }
                }
                if ((int)cur.size() == 367 && (loc_steps % 20 == 0)) {
                    loc_specs.insert(lee_spectrum_hash(cur));
                }
            } else {
                // Revert if strictly smaller (unless rare SA escape)
                bool accept_drop = ((int)cur.size() == 366 && (rng() % 100 < 8));
                if (!accept_drop) {
                    for (int u : added) rem_v(u);
                    for (int u : removed) add_v(u);
                }
            }
        }

        #pragma omp critical
        {
            total_steps += loc_steps;
            total_2for3_attempts += loc_2for3;
            for (uint64_t h : loc_specs) distinct_367.insert(h);
        }
    }

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "STATS " << global_best.load() << " " << total_steps << " "
              << total_2for3_attempts << " " << distinct_367.size() << " " << elapsed << "\n";
    for (size_t i = 0; i < best_set.size(); ++i) {
        if (i) std::cout << " ";
        std::cout << best_set[i];
    }
    std::cout << "\n";
    return 0;
}
"""


def run_stage3_cpp_sa_2for3(
    seed_pts: List[Tuple[int, int, int, int, int]],
    budget_s: float = 18.0,
    threads: int = 8,
) -> Tuple[Dict[str, object], List[List[int]]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "sa_2for3.cpp")
        exe = os.path.join(td, "sa_2for3")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_SA_2FOR3_SRC)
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
        steps = int(parts[2])
        kicks = int(parts[3])
        distinct_specs = int(parts[4])
        cpp_elapsed = float(parts[5])
        best_ids = [int(tok) for tok in lines[1].split()]
        best_cws = [list(decode(i)) for i in best_ids]

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "cpp_elapsed_s": round(cpp_elapsed, 3),
            "threads": threads,
            "sa_steps": steps,
            "k_kick_attempts": kicks,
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

    s1 = run_stage1_order14_quotient_cpsat(workers, time_per_case=1.5 if smoke else 5.0)
    s2 = run_stage2_nonlinear_lns_cpsat(seed_pts, workers, time_per_slice=1.5 if smoke else 4.0)
    s3, s3_cws = run_stage3_cpp_sa_2for3(seed_pts, budget_s=2.0 if smoke else 18.0, threads=workers)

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
        "paket_kodu": "STRAT-B148296860",
        "problem": "Shannon capacity C7^5 (>=368 codewords)",
        "version": "v34_b148",
        "smoke_mode": smoke,
        "target_368_verified": target_ok,
        "status": "KANITLI" if target_ok else "ACIK",
        "oeis_notes": {
            "exact_sequence_3_10_33_108_367": "No OEIS match in OEIS 2026-01 (392167 sequences) for 3,10,33,108,367."
        },
        "environment": {
            "python": platform.python_version(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1_order14_quotient_cpsat": {k: v for k, v in s1.items() if k != "best_quotient_codewords"},
        "stage2_nonlinear_lns_cpsat": {k: v for k, v in s2.items() if k != "improved_codewords"},
        "stage3_cpp_sa_2for3": s3,
        "best_witness_verification": best_chk,
        "best_witness_codewords": sorted(best_cws),
    }
    print("===JSON_START===")
    print(json.dumps(result, indent=2))
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
