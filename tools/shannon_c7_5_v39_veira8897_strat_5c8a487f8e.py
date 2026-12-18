#!/usr/bin/env python3
"""
STRAT-5C8A487F8E (v39, veira8897) -- Shannon Capacity C_7^5 (>= 368 codewords target)
Colab Pro/Ultra Engine.

New methods (zero overlap with v31..v38):
  Stage 1: Six Symmetry Subgroups of Aut(C_7^5) = D_7 wr S_5:
           - D7_x_Z2_palin_order28_shift12321 (reopened from v38 12s timeout with 28s budget)
           - D7_x_S3_x_Z2_order168_shift11122
           - Z7_x_S3_x_Z2_order84_shift11122
           - D7_x_Z3_order42_shift22213
           - D7_x_Z2_x_Z2_order28_shift11223
           - D7_shift12300_x_D2_neg34_swap34_order56
  Stage 2: Six NEW LNS CP-SAT slices around verified 367 witness:
           - hamming_weight_le2
           - mod7_weighted_13264_eq01
           - min_coord_ge3
           - distinct_coords_le2
           - lee_ball_r4_center_33333
           - alt_sum_mod7_eq03
  Stage 3: C++17 OpenMP 3-Swap + 4-Swap Cavity ILS (20s, deterministic seed 2026121839)
           with distinct-367 witness harvesting.

Rules compliance: zero assert, zero ASCII 36, deterministic seed, explicit error log
(ACIK_HATA_KAYDI instead of RAPORDA_KALDI), independent verification.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import resource
import subprocess
import tempfile
import time
from collections import Counter
from typing import Callable, Dict, List, Sequence, Tuple

from ortools.sat.python import cp_model

N_VERTICES = 7 ** 5
SEED = 2026121839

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
    spec_hash = hashlib.sha256(json.dumps(sorted(spec.items())).encode("utf-8")).hexdigest()[:16]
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


def run_stage1_v39_quotients(
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]]]:
    t0 = time.time()
    neg = lambda p: ((-p[0]) % 7, (-p[1]) % 7, (-p[2]) % 7, (-p[3]) % 7, (-p[4]) % 7)
    swap01 = lambda p: (p[1], p[0], p[2], p[3], p[4])
    swap23 = lambda p: (p[0], p[1], p[3], p[2], p[4])
    swap34 = lambda p: (p[0], p[1], p[2], p[4], p[3])
    cyc012 = lambda p: (p[1], p[2], p[0], p[3], p[4])
    palin = lambda p: (p[4], p[3], p[2], p[1], p[0])
    neg34 = lambda p: (p[0], p[1], p[2], (-p[3]) % 7, (-p[4]) % 7)
    mk_shift = lambda v: (lambda p: tuple((p[i] + v[i]) % 7 for i in range(5)))

    cases = [
        ("D7_x_S3_x_Z2_order168_shift11122", 168, [mk_shift((1, 1, 1, 2, 2)), neg, swap01, cyc012, swap34], 2.0 if smoke else 10.0),
        ("Z7_x_S3_x_Z2_order84_shift11122", 84, [mk_shift((1, 1, 1, 2, 2)), swap01, cyc012, swap34], 2.0 if smoke else 10.0),
        ("D7_shift12300_x_D2_neg34_swap34_order56", 56, [mk_shift((1, 2, 3, 0, 0)), neg, neg34, swap34], 2.0 if smoke else 12.0),
        ("D7_x_Z3_order42_shift22213", 42, [mk_shift((2, 2, 2, 1, 3)), neg, cyc012], 2.0 if smoke else 15.0),
        ("D7_x_Z2_x_Z2_order28_shift11223", 28, [mk_shift((1, 1, 2, 2, 3)), neg, swap01, swap23], 2.0 if smoke else 20.0),
        ("D7_x_Z2_palin_order28_shift12321_reopen", 28, [mk_shift((1, 2, 3, 2, 1)), neg, palin], 2.0 if smoke else 28.0),
    ]

    runs = []
    error_logs: List[Dict[str, object]] = []
    best_found = 0
    best_codewords: List[List[int]] = []

    for label, g_order, gens, t_lim in cases:
        tc = time.time()
        orbits, orbit_id = build_group_orbits(gens)
        hist = Counter(len(o) for o in orbits)
        orbit_sum = sum(k * v for k, v in hist.items())
        if orbit_sum != N_VERTICES:
            raise RuntimeError(f"Orbit partition sum mismatch for {label}: {orbit_sum}")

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
        solver.parameters.max_time_in_seconds = t_lim
        solver.parameters.random_seed = SEED
        status = solver.Solve(model)
        status_name = solver.StatusName(status)

        obj_val = 0
        ub_val = int(solver.BestObjectiveBound() + 1e-9) if status in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 0
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            obj_val = int(round(solver.ObjectiveValue()))
            if obj_val > best_found:
                cws = [list(decode(p)) for oid in valid_oids if solver.Value(x[oid]) == 1 for p in orbits[oid]]
                vchk = verify_codewords(cws)
                if not vchk["ok"]:
                    raise RuntimeError(f"Quotient witness invalid for {label}")
                best_found = obj_val
                best_codewords = cws

        proven = bool(status == cp_model.OPTIMAL and obj_val < 368) or (ub_val > 0 and ub_val < 368)
        wall_s = round(time.time() - tc, 3)
        claim_status = "KANITLI" if proven else "ACIK_HATA_KAYDI"
        if not proven:
            error_logs.append({
                "component": "shannon_stage1_quotient",
                "label": label,
                "error_type": "TIMEOUT_UPPER_BOUND_OPEN",
                "status": status_name,
                "best_size": obj_val,
                "cpsat_upper_bound": ub_val,
                "time_limit_s": t_lim,
                "wall_s": wall_s,
                "reason": f"CP-SAT upper bound {ub_val} remained >= 368 within {t_lim}s.",
            })

        runs.append({
            "label": label,
            "group_order": g_order,
            "total_orbits": len(orbits),
            "orbit_size_histogram": {str(k): int(v) for k, v in sorted(hist.items())},
            "self_independent_orbits": len(valid_oids),
            "canonical_32_cliques": len(cliques),
            "status": status_name,
            "best_size": obj_val,
            "cpsat_upper_bound": ub_val,
            "proven_below_368": proven,
            "claim_status": claim_status,
            "time_limit_s": t_lim,
            "wall_s": wall_s,
        })

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "cases_tested": len(runs),
            "proven_below_368_count": sum(1 for r in runs if r["proven_below_368"]),
            "best_quotient_size": best_found,
            "found_368": best_found >= 368,
            "runs": runs,
            "best_quotient_codewords": best_codewords if best_found >= 368 else [],
        },
        error_logs,
    )


def run_stage2_v39_lns_slices(
    seed_pts: List[Tuple[int, int, int, int, int]],
    num_workers: int,
    time_per_slice: float = 6.0,
) -> Tuple[Dict[str, object], List[Dict[str, object]]]:
    t0 = time.time()
    all_coords = [decode(i) for i in range(N_VERTICES)]
    slices = [
        ("hamming_weight_le2", lambda p: sum(1 for x in p if x != 0) <= 2),
        ("mod7_weighted_13264_eq01", lambda p: ((p[0] + 3 * p[1] + 2 * p[2] + 6 * p[3] + 4 * p[4]) % 7) in (0, 1)),
        ("min_coord_ge3", lambda p: min(p) >= 3),
        ("distinct_coords_le2", lambda p: len(set(p)) <= 2),
        ("lee_ball_r4_center_33333", lambda p: lee_dist_5d(p, (3, 3, 3, 3, 3)) <= 4),
        ("alt_sum_mod7_eq03", lambda p: ((p[0] - p[1] + p[2] - p[3] + p[4]) % 7) in (0, 3)),
    ]

    runs = []
    error_logs: List[Dict[str, object]] = []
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
        solver.parameters.random_seed = SEED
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

        wall_s = round(time.time() - ts, 3)
        claim_status = "KANITLI" if (status_name == "INFEASIBLE" or slice_found) else "ACIK_HATA_KAYDI"
        if claim_status != "KANITLI":
            error_logs.append({
                "component": "shannon_stage2_lns",
                "label": label,
                "error_type": "TIMEOUT_LNS_UNKNOWN",
                "status": status_name,
                "candidates": len(candidates),
                "active_32_cliques": len(active_cliques),
                "time_limit_s": time_per_slice,
                "wall_s": wall_s,
                "reason": f"CP-SAT LNS slice {label} returned {status_name} at {time_per_slice}s.",
            })

        runs.append({
            "label": label,
            "status": status_name,
            "claim_status": claim_status,
            "frozen_codewords": len(frozen),
            "unfrozen_seed_codewords": len(unfrozen),
            "candidates": len(candidates),
            "active_32_cliques": len(active_cliques),
            "target_in_hole": target_in_hole,
            "time_limit_s": time_per_slice,
            "wall_s": wall_s,
            "found_368": slice_found,
        })

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "slices_tested": len(runs),
            "infeasible_count": sum(1 for r in runs if r["status"] == "INFEASIBLE"),
            "timeout_count": sum(1 for r in runs if r["status"] == "UNKNOWN"),
            "found_368": found_368,
            "runs": runs,
            "improved_codewords": improved_codewords,
        },
        error_logs,
    )


CPP_34SWAP_ILS_SRC = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <omp.h>
#include <random>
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
            adj[idx][cnt++] = enc((coords[idx][0]+d0+7)%7, (coords[idx][1]+d1+7)%7,
                                  (coords[idx][2]+d2+7)%7, (coords[idx][3]+d3+7)%7,
                                  (coords[idx][4]+d4+7)%7);
        }
    }
}

static uint64_t lee_spectrum_hash(const std::vector<int>& S) {
    int hist[16] = {0};
    int m = (int)S.size();
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            hist[lee5(S[i], S[j])]++;
    uint64_t h = 1469598103934665603ULL;
    for (int k = 0; k < 16; ++k) { h ^= (uint64_t)hist[k]; h *= 1099511628211ULL; }
    return h;
}

int main(int argc, char** argv) {
    double budget_s = (argc > 1) ? std::atof(argv[1]) : 20.0;
    int threads = (argc > 2) ? std::atoi(argv[2]) : 8;
    uint64_t base_seed = (argc > 3) ? std::strtoull(argv[3], nullptr, 10) : 2026121839ULL;
    init_graph();

    std::vector<int> seed;
    int v;
    while (std::cin >> v) seed.push_back(v);

    std::atomic<int> global_best((int)seed.size());
    std::vector<int> best_set = seed;
    std::map<uint64_t, std::vector<int>> harvested_367;
    uint64_t seed_spec = lee_spectrum_hash(seed);
    uint64_t total_moves = 0;

    auto t0 = std::chrono::steady_clock::now();
    omp_set_num_threads(threads);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 1000039ULL);
        std::vector<uint8_t> inS(N, 0);
        std::vector<int> degInS(N, 0);
        std::vector<int> cur = seed;
        for (int u : cur) {
            inS[u] = 1;
            for (int i = 0; i < 242; ++i) degInS[adj[u][i]]++;
        }
        auto add_v = [&](int u) {
            inS[u] = 1; cur.push_back(u);
            for (int i = 0; i < 242; ++i) degInS[adj[u][i]]++;
        };
        auto rem_v = [&](int u) {
            inS[u] = 0;
            for (size_t i = 0; i < cur.size(); ++i)
                if (cur[i] == u) { cur[i] = cur.back(); cur.pop_back(); break; }
            for (int i = 0; i < 242; ++i) degInS[adj[u][i]]--;
        };

        std::vector<int> free_list;
        free_list.reserve(1024);
        uint64_t loc_moves = 0;
        std::map<uint64_t, std::vector<int>> loc_harvest;

        while (true) {
            if ((loc_moves & 63) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || global_best.load() >= 368) break;
            }
            loc_moves++;
            int mod = (int)(loc_moves % 5);
            int k_rem = (mod == 0) ? 4 : ((mod <= 2) ? 3 : 2);
            std::vector<int> removed;
            removed.reserve(4);
            while ((int)removed.size() < k_rem) {
                int cand = cur[rng() % cur.size()];
                bool dup = false;
                for (int r : removed) if (r == cand) { dup = true; break; }
                if (!dup) removed.push_back(cand);
            }
            for (int r : removed) rem_v(r);

            free_list.clear();
            for (int r : removed) {
                for (int i = 0; i < 242; ++i) {
                    int u = adj[r][i];
                    if (!inS[u] && degInS[u] == 0) free_list.push_back(u);
                }
            }
            std::sort(free_list.begin(), free_list.end());
            free_list.erase(std::unique(free_list.begin(), free_list.end()), free_list.end());
            std::shuffle(free_list.begin(), free_list.end(), rng);
            std::vector<int> added;
            for (int u : free_list) {
                if (degInS[u] == 0) { add_v(u); added.push_back(u); }
            }
            if ((int)added.size() >= k_rem) {
                if ((int)cur.size() > global_best.load()) {
                    #pragma omp critical
                    {
                        if ((int)cur.size() > global_best.load()) {
                            global_best.store((int)cur.size());
                            best_set = cur;
                        }
                    }
                }
                if ((int)cur.size() == 367 && (loc_moves % 35 == 0) && loc_harvest.size() < 4) {
                    uint64_t h = lee_spectrum_hash(cur);
                    if (h != seed_spec && loc_harvest.find(h) == loc_harvest.end()) {
                        std::vector<int> snap = cur;
                        std::sort(snap.begin(), snap.end());
                        loc_harvest[h] = std::move(snap);
                    }
                }
            } else {
                for (int u : added) rem_v(u);
                for (int r : removed) add_v(r);
            }
        }
        #pragma omp critical
        {
            total_moves += loc_moves;
            for (auto& kv : loc_harvest) {
                if (harvested_367.size() < 5 && harvested_367.find(kv.first) == harvested_367.end()) {
                    harvested_367[kv.first] = std::move(kv.second);
                }
            }
        }
    }

    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "STATS " << global_best.load() << " " << total_moves << " "
              << harvested_367.size() << " " << el << "\n";
    std::sort(best_set.begin(), best_set.end());
    for (size_t i = 0; i < best_set.size(); ++i) {
        if (i) std::cout << " ";
        std::cout << best_set[i];
    }
    std::cout << "\n";
    for (const auto& kv : harvested_367) {
        std::cout << "HARVEST " << kv.first;
        for (int id : kv.second) std::cout << " " << id;
        std::cout << "\n";
    }
    return 0;
}
"""


def run_stage3_cpp_34swap_ils(
    seed_pts: List[Tuple[int, int, int, int, int]],
    budget_s: float = 20.0,
    threads: int = 8,
) -> Tuple[Dict[str, object], List[List[int]], List[Dict[str, object]]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ils_34swap_v39.cpp")
        exe = os.path.join(td, "ils_34swap_v39")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_34SWAP_ILS_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"C++ compile failed: {cproc.stderr}")
        seed_ids = " ".join(str(encode(p)) for p in seed_pts) + "\n"
        rproc = subprocess.run(
            [exe, str(budget_s), str(threads), str(SEED)],
            input=seed_ids,
            capture_output=True,
            text=True,
            timeout=int(budget_s) + 60,
        )
        if rproc.returncode != 0:
            raise RuntimeError(f"C++ run failed: {rproc.stderr}")
        lines = [ln.strip() for ln in rproc.stdout.strip().splitlines() if ln.strip()]
        p = lines[0].split()
        best_cws = [list(decode(int(tok))) for tok in lines[1].split()]
        harvested: List[Dict[str, object]] = []
        for ln in lines[2:]:
            if not ln.startswith("HARVEST "):
                continue
            toks = ln.split()
            ids = [int(t) for t in toks[2:]]
            cws = [list(decode(idx)) for idx in ids]
            vchk = verify_codewords(cws)
            if vchk["ok"] and vchk["size"] == 367:
                harvested.append({
                    "claim_status": "KANITLI",
                    "size": 367,
                    "lee_spectrum_hash": vchk["lee_spectrum_hash"],
                    "codewords_sha256": vchk["codewords_sha256"],
                    "encoded_ids": ids,
                })
    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "cpp_elapsed_s": round(float(p[4]), 3),
            "time_limit_s": budget_s,
            "seed": SEED,
            "threads": threads,
            "moves_tested": int(p[2]),
            "harvested_distinct_367_count": len(harvested),
            "best_size": int(p[1]),
        },
        best_cws,
        harvested,
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--out", type=str, default="")
    args = parser.parse_known_args()[0]

    t_all = time.time()
    smoke = bool(args.smoke)
    cpu_cnt = os.cpu_count() or 2
    workers = min(8, cpu_cnt)

    seed_pts = [tuple(c) for c in SEED_367_RAW]
    seed_chk = verify_codewords(seed_pts)
    if not seed_chk["ok"] or seed_chk["size"] != 367:
        raise RuntimeError(f"Base 367 seed failed verification: {seed_chk}")

    s1, err1 = run_stage1_v39_quotients(workers, smoke=smoke)
    s2, err2 = run_stage2_v39_lns_slices(seed_pts, workers, time_per_slice=1.5 if smoke else 6.0)
    s3, s3_cws, harvested_367 = run_stage3_cpp_34swap_ils(seed_pts, budget_s=2.0 if smoke else 20.0, threads=workers)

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
    acik_hata_kayitlari = list(err1) + list(err2)
    if not target_ok:
        acik_hata_kayitlari.append({
            "component": "shannon_c7_5_global_target",
            "error_type": "TARGET_NOT_REACHED",
            "target": 368,
            "best_found": int(best_chk["size"]),
            "seed": SEED,
            "reason": "368-codeword witness was not found within the bounded Colab v39 CP-SAT/LNS/ILS run; verified best remains 367.",
        })

    ru = resource.getrusage(resource.RUSAGE_SELF)
    max_rss_mb = round(ru.ru_maxrss / 1024.0, 2)

    result = {
        "paket_kodu": "STRAT-5C8A487F8E",
        "problem": "Shannon capacity C7^5 (>=368 codewords)",
        "version": "v39_veira8897",
        "hesap": "veira8897",
        "seed": SEED,
        "smoke_mode": smoke,
        "target_368_verified": target_ok,
        "target_368_status": "KANITLI" if target_ok else "ACIK_HATA_KAYDI",
        "environment": {
            "python": platform.python_version(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "max_rss_mb": max_rss_mb,
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1_v39_quotients": {k: v for k, v in s1.items() if k != "best_quotient_codewords"},
        "stage2_v39_lns_slices": {k: v for k, v in s2.items() if k != "improved_codewords"},
        "stage3_cpp_34swap_ils": s3,
        "best_witness_verification": best_chk,
        "best_witness_codewords": sorted(best_cws),
        "harvested_distinct_367_witnesses_kanitli": harvested_367,
        "acik_hata_kayitlari": acik_hata_kayitlari,
    }
    blob = json.dumps(result, indent=2)
    if args.out:
        with open(args.out, "w", encoding="utf-8") as f:
            f.write(blob + "\n")
    print("===JSON_START===")
    print(blob)
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    main()
