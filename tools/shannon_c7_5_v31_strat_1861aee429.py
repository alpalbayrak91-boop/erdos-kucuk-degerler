#!/usr/bin/env python3
"""
STRAT-1861AEE429 (v31) — Shannon Capacity C7^5 (>=368 codewords) Colab Pro/Ultra Live Search
New methods in v31 (building on v29/v30):
  Stage 1: Z_5 Cyclic Coordinate-Rotation Quotient (C_7^5 / C_5) Exact CP-SAT.
           368 = 5*73 + 3 is natively compatible with Z_5 symmetry (3 fixed points + 73 orbits)!
           Quotient graph has 3,262 self-independent size-5 orbits, 7 fixed points, and 3,367
           canonical 32-clique constraints.
  Stage 2: Oblique 5-Coordinate Affine Hyperplane LNS CP-SAT ((w . x) mod 7 in S, |S|=2..3)
           cutting diagonally across all 5 coordinates simultaneously.
  Stage 3: 8-thread C++17 OpenMP Guided Local Search + Ejection-Chain (1-for-2) with
           vertex-age diversification from perturbed 367 basins.
"""

import argparse
import hashlib
import json
import os
import platform
import subprocess
import tempfile
import time
from ortools.sat.python import cp_model

SEED_367_CODEWORDS: list[list[int]] = [[0,0,0,6,3],[0,0,1,1,0],[0,0,2,5,4],[0,0,3,0,1],[0,0,4,2,5],[0,0,4,4,5],[0,0,5,6,2],[0,0,6,2,6],[0,1,0,4,2],[0,1,1,1,5],[0,1,1,6,6],[0,1,2,3,2],[0,1,3,5,0],[0,1,4,2,3],[0,1,5,4,1],[0,1,6,2,4],[0,2,0,2,0],[0,2,1,6,4],[0,2,2,1,1],[0,2,3,3,5],[0,2,3,5,5],[0,2,4,0,2],[0,2,5,2,6],[0,2,6,0,3],[0,3,0,0,6],[0,3,0,2,5],[0,3,1,4,3],[0,3,2,6,0],[0,3,3,3,3],[0,3,4,5,1],[0,3,5,2,4],[0,3,6,5,2],[0,4,0,0,4],[0,4,0,3,0],[0,4,2,2,1],[0,4,3,4,6],[0,4,3,6,5],[0,4,4,1,2],[0,4,5,3,6],[0,5,0,1,6],[0,5,0,3,5],[0,5,1,5,3],[0,5,2,0,0],[0,5,3,4,4],[0,5,4,6,1],[0,5,5,3,4],[0,5,6,6,2],[0,6,0,1,4],[0,6,1,3,1],[0,6,2,0,5],[0,6,2,5,6],[0,6,3,2,2],[0,6,4,4,0],[0,6,5,1,3],[0,6,6,4,0],[1,0,0,4,4],[1,0,1,6,1],[1,0,2,3,4],[1,0,3,5,2],[1,0,4,0,6],[1,0,5,4,3],[1,0,6,0,0],[1,1,0,2,2],[1,1,1,4,0],[1,1,2,1,3],[1,1,3,3,0],[1,1,4,0,4],[1,1,5,2,1],[1,1,6,0,5],[1,1,6,5,6],[1,2,0,0,1],[1,2,1,4,5],[1,2,2,6,2],[1,2,3,1,6],[1,2,4,5,3],[1,2,5,0,0],[1,2,6,5,4],[1,3,0,5,0],[1,3,1,2,3],[1,3,2,4,1],[1,3,3,1,4],[1,3,4,3,1],[1,3,5,0,5],[1,3,5,5,6],[1,3,6,3,2],[1,4,0,1,1],[1,4,1,5,5],[1,4,2,0,2],[1,4,3,2,6],[1,4,4,6,3],[1,4,5,1,0],[1,4,6,5,4],[1,5,0,6,0],[1,5,1,3,3],[1,5,2,5,1],[1,5,3,2,4],[1,5,4,4,2],[1,5,5,1,5],[1,5,5,6,6],[1,5,6,4,2],[1,6,0,6,5],[1,6,1,1,2],[1,6,2,3,6],[1,6,3,0,3],[1,6,4,2,0],[1,6,5,6,4],[1,6,6,2,1],[2,0,0,2,4],[2,0,1,4,2],[2,0,2,1,5],[2,0,2,6,6],[2,0,3,3,2],[2,0,4,5,0],[2,0,5,2,3],[2,0,6,5,1],[2,1,0,0,3],[2,1,1,2,0],[2,1,2,6,4],[2,1,3,1,1],[2,1,4,3,5],[2,1,4,5,5],[2,1,5,0,2],[2,1,6,3,6],[2,2,0,5,2],[2,2,1,0,6],[2,2,1,2,5],[2,2,2,4,3],[2,2,3,6,0],[2,2,4,3,3],[2,2,5,5,1],[2,2,6,3,4],[2,3,0,3,0],[2,3,1,0,4],[2,3,2,2,1],[2,3,3,4,6],[2,3,3,6,5],[2,3,4,1,2],[2,3,6,1,3],[2,4,0,6,2],[2,4,1,1,6],[2,4,1,3,5],[2,4,2,5,3],[2,4,3,0,0],[2,4,4,4,4],[2,4,5,6,1],[2,4,6,3,5],[2,5,0,4,0],[2,5,1,1,4],[2,5,2,3,1],[2,5,3,0,5],[2,5,3,5,6],[2,5,4,2,2],[2,5,5,4,0],[2,5,6,2,3],[2,6,0,2,6],[2,6,1,6,3],[2,6,2,1,0],[2,6,3,5,4],[2,6,4,0,1],[2,6,5,4,5],[2,6,6,0,2],[3,0,0,0,5],[3,0,0,5,6],[3,0,1,2,2],[3,0,2,4,0],[3,0,3,1,3],[3,0,4,3,0],[3,0,5,0,4],[3,0,6,3,1],[3,1,0,5,4],[3,1,1,0,1],[3,1,2,4,5],[3,1,3,6,2],[3,1,4,1,6],[3,1,5,5,3],[3,1,6,1,0],[3,2,0,3,2],[3,2,1,5,0],[3,2,2,2,3],[3,2,3,4,1],[3,2,4,1,4],[3,2,6,1,5],[3,2,6,6,6],[3,3,0,1,1],[3,3,1,5,5],[3,3,2,0,2],[3,3,3,2,6],[3,3,4,6,3],[3,3,5,2,0],[3,3,6,6,4],[3,4,0,4,3],[3,4,1,6,0],[3,4,2,3,3],[3,4,3,5,1],[3,4,4,2,4],[3,4,5,4,2],[3,4,6,0,6],[3,5,0,2,1],[3,5,1,6,5],[3,5,2,1,2],[3,5,3,3,6],[3,5,4,0,3],[3,5,5,2,0],[3,5,6,0,4],[3,6,0,0,0],[3,6,1,4,4],[3,6,2,6,1],[3,6,3,3,4],[3,6,4,5,2],[3,6,5,0,6],[3,6,5,2,5],[3,6,6,5,3],[4,0,0,3,6],[4,0,1,0,3],[4,0,2,2,0],[4,0,3,6,4],[4,0,4,1,1],[4,0,5,5,5],[4,0,6,1,2],[4,1,0,3,4],[4,1,1,5,2],[4,1,2,0,6],[4,1,2,2,5],[4,1,3,4,3],[4,1,4,6,0],[4,1,5,3,4],[4,1,6,6,1],[4,2,0,1,3],[4,2,1,3,0],[4,2,2,0,4],[4,2,3,2,1],[4,2,4,4,6],[4,2,4,6,5],[4,2,5,2,2],[4,2,6,4,0],[4,3,0,6,2],[4,3,1,1,6],[4,3,1,3,5],[4,3,2,5,3],[4,3,3,0,0],[4,3,4,4,4],[4,3,5,0,1],[4,3,6,4,5],[4,4,0,2,3],[4,4,1,4,1],[4,4,2,1,4],[4,4,3,3,1],[4,4,4,0,5],[4,4,4,5,6],[4,4,5,2,2],[4,4,6,5,0],[4,5,0,0,2],[4,5,1,2,6],[4,5,1,4,6],[4,5,2,6,3],[4,5,3,1,0],[4,5,4,5,4],[4,5,5,0,1],[4,5,6,5,5],[4,6,0,5,1],[4,6,1,2,4],[4,6,2,4,2],[4,6,3,1,5],[4,6,3,6,6],[4,6,4,3,2],[4,6,5,5,0],[4,6,6,3,3],[5,0,0,1,0],[5,0,1,5,4],[5,0,1,5,6],[5,0,2,0,1],[5,0,3,4,5],[5,0,4,6,2],[5,0,5,1,6],[5,0,6,6,3],[5,1,0,1,5],[5,1,1,3,2],[5,1,3,2,3],[5,1,4,4,1],[5,1,5,1,4],[5,1,6,4,2],[5,2,0,6,4],[5,2,0,6,6],[5,2,1,1,1],[5,2,2,5,0],[5,2,2,5,5],[5,2,3,0,2],[5,2,4,2,6],[5,2,5,6,3],[5,2,6,2,0],[5,3,0,4,3],[5,3,2,3,3],[5,3,4,2,4],[5,3,4,5,1],[5,3,6,2,5],[5,4,0,0,4],[5,4,1,2,1],[5,4,2,6,5],[5,4,3,1,2],[5,4,4,3,6],[5,4,5,0,3],[5,4,6,0,6],[5,4,6,3,0],[5,5,0,5,3],[5,5,1,0,0],[5,5,2,4,4],[5,5,3,6,1],[5,5,4,3,4],[5,5,5,5,2],[5,5,6,3,5],[5,6,0,3,1],[5,6,1,0,5],[5,6,2,2,2],[5,6,3,4,0],[5,6,4,1,3],[5,6,5,3,0],[5,6,6,1,4],[6,0,0,1,2],[6,0,1,3,6],[6,0,2,0,3],[6,0,3,2,0],[6,0,4,6,4],[6,0,5,1,1],[6,0,6,6,5],[6,1,0,6,1],[6,1,1,3,4],[6,1,2,5,2],[6,1,3,0,6],[6,1,4,4,3],[6,1,5,6,0],[6,1,6,4,4],[6,2,0,4,0],[6,2,1,1,3],[6,2,2,3,0],[6,2,3,0,4],[6,2,4,2,1],[6,2,5,4,6],[6,2,5,6,5],[6,2,6,2,2],[6,3,0,4,5],[6,3,1,6,2],[6,3,2,1,6],[6,3,3,5,3],[6,3,4,0,0],[6,3,5,4,4],[6,3,6,0,1],[6,4,0,2,3],[6,4,0,5,0],[6,4,2,1,4],[6,4,2,4,1],[6,4,4,3,1],[6,4,5,5,6],[6,5,0,5,5],[6,5,1,0,2],[6,5,2,2,6],[6,5,3,6,3],[6,5,4,1,0],[6,5,4,1,5],[6,5,5,5,4],[6,5,6,1,1],[6,6,0,3,3],[6,6,1,5,1],[6,6,2,2,4],[6,6,3,4,2],[6,6,4,6,6],[6,6,5,3,2],[6,6,6,6,0]]

DELTAS_32 = [
    (d0, d1, d2, d3, d4)
    for d0 in (0, 1) for d1 in (0, 1) for d2 in (0, 1)
    for d3 in (0, 1) for d4 in (0, 1)
]


def idx_of(t: tuple[int, int, int, int, int]) -> int:
    return ((((t[0] * 7 + t[1]) * 7 + t[2]) * 7 + t[3]) * 7 + t[4])


def tuple_of(v: int) -> tuple[int, int, int, int, int]:
    a4 = v % 7; v //= 7
    a3 = v % 7; v //= 7
    a2 = v % 7; v //= 7
    a1 = v % 7; v //= 7
    a0 = v
    return (a0, a1, a2, a3, a4)


def adj_c7_5(a: tuple[int, ...], b: tuple[int, ...]) -> bool:
    for x, y in zip(a, b):
        d = abs(x - y)
        if d > 3:
            d = 7 - d
        if d > 1:
            return False
    return True


def verify_codewords(codewords: list[list[int]]) -> dict:
    pts = sorted({tuple(cw) for cw in codewords})
    n = len(pts)
    conflicts = 0
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            if adj_c7_5(a, pts[j]):
                conflicts += 1
    box = bytearray(16807)
    for a0, a1, a2, a3, a4 in pts:
        for d0, d1, d2, d3, d4 in DELTAS_32:
            b = (((((a0 - d0) % 7) * 7 + (a1 - d1) % 7) * 7 + (a2 - d2) % 7) * 7 + (a3 - d3) % 7) * 7 + (a4 - d4) % 7
            box[b] += 1
    clique_viol = sum(1 for c in box if c > 1)
    lee_hist = [0] * 16
    for i in range(n):
        a = pts[i]
        for j in range(i + 1, n):
            b = pts[j]
            s = 0
            for k in range(5):
                d = abs(a[k] - b[k])
                s += d if d <= 3 else (7 - d)
            lee_hist[s] += 1
    lee_hash = hashlib.sha256(json.dumps(lee_hist).encode()).hexdigest()[:16]
    canon = json.dumps([list(p) for p in pts], separators=(",", ":")).encode("utf-8")
    return {
        "ok": (conflicts == 0 and clique_viol == 0),
        "size": n,
        "conflicts": conflicts,
        "clique_violations_out_of_16807": clique_viol,
        "theta_lb": round(n ** 0.2, 8),
        "lee_spectrum_hash": lee_hash,
        "codewords_sha256": hashlib.sha256(canon).hexdigest(),
    }


def run_stage1_z5_quotient_cpsat(workers: int, time_limit_s: float) -> dict:
    t0 = time.time()
    seen = [False] * 16807
    v_to_var = [-1] * 16807
    weights: list[int] = []
    orbits: list[list[tuple[int, int, int, int, int]]] = []
    fixed_count = 0
    self_indep_5 = 0
    self_conf_5 = 0

    for v in range(16807):
        if seen[v]:
            continue
        t = tuple_of(v)
        orb = []
        cur = t
        for _ in range(5):
            if cur not in orb:
                orb.append(cur)
            cur = (cur[1], cur[2], cur[3], cur[4], cur[0])
        for u in orb:
            seen[idx_of(u)] = True
        if len(orb) == 1:
            var_id = len(weights)
            weights.append(1)
            orbits.append(orb)
            v_to_var[idx_of(orb[0])] = var_id
            fixed_count += 1
        else:
            ok = True
            for i in range(5):
                for j in range(i + 1, 5):
                    if adj_c7_5(orb[i], orb[j]):
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                var_id = len(weights)
                weights.append(5)
                orbits.append(orb)
                for u in orb:
                    v_to_var[idx_of(u)] = var_id
                self_indep_5 += 1
            else:
                self_conf_5 += 1

    box_seen = [False] * 16807
    cliques: list[list[int]] = []
    for c_idx in range(16807):
        if box_seen[c_idx]:
            continue
        ct = tuple_of(c_idx)
        cur = ct
        for _ in range(5):
            box_seen[idx_of(cur)] = True
            cur = (cur[1], cur[2], cur[3], cur[4], cur[0])
        c0, c1, c2, c3, c4 = ct
        vars_in_box = set()
        for d0, d1, d2, d3, d4 in DELTAS_32:
            u_idx = (((((c0 + d0) % 7) * 7 + (c1 + d1) % 7) * 7 + (c2 + d2) % 7) * 7 + (c3 + d3) % 7) * 7 + (c4 + d4) % 7
            vid = v_to_var[u_idx]
            if vid >= 0:
                vars_in_box.add(vid)
        if len(vars_in_box) >= 2:
            cliques.append(sorted(vars_in_box))

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"o_{i}") for i in range(len(weights))]
    for clq in cliques:
        model.Add(sum(x[i] for i in clq) <= 1)

    model.Add(x[v_to_var[0]] == 1)
    model.Maximize(sum(weights[i] * x[i] for i in range(len(weights))))

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = workers
    solver.parameters.max_time_in_seconds = time_limit_s
    st = solver.Solve(model)

    best_code: list[list[int]] = []
    best_size = 0
    upper_bound = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        for i in range(len(weights)):
            if solver.Value(x[i]):
                for u in orbits[i]:
                    best_code.append(list(u))
        best_size = len(best_code)
        upper_bound = int(round(solver.BestObjectiveBound()))
    else:
        upper_bound = int(round(solver.BestObjectiveBound())) if solver.BestObjectiveBound() < 1e9 else None

    ver = verify_codewords(best_code) if best_code else {"ok": False, "size": 0}
    return {
        "elapsed_s": round(time.time() - t0, 3),
        "fixed_points": fixed_count,
        "self_independent_5orbits": self_indep_5,
        "self_conflicting_5orbits": self_conf_5,
        "canonical_32_clique_constraints": len(cliques),
        "solver_status": solver.StatusName(st),
        "best_z5_symmetric_size": best_size,
        "cpsat_upper_bound": upper_bound,
        "verified_ok": bool(ver.get("ok", False)),
        "found_368": bool(ver.get("ok", False) and best_size >= 368),
        "best_z5_codewords": best_code,
    }


def run_stage2_oblique_hyperplane_lns(
    seed_codewords: list[list[int]],
    workers: int,
    time_per_slice_s: float,
    smoke: bool,
) -> dict:
    t0 = time.time()
    if len(seed_codewords) < 367:
        return {"elapsed_s": 0.0, "skipped": True, "reason": "seed_len_lt_367", "runs": []}

    seed_tuples = [tuple(cw) for cw in seed_codewords]
    slices = [
        ("oblique_w12312_S01", (1, 2, 3, 1, 2), {0, 1}),
        ("oblique_w12312_S23", (1, 2, 3, 1, 2), {2, 3}),
        ("oblique_w11111_S01", (1, 1, 1, 1, 1), {0, 1}),
        ("oblique_w12413_S012", (1, 2, 4, 1, 3), {0, 1, 2}),
        ("oblique_w13254_S012", (1, 3, 2, 5, 4), {0, 1, 2}),
        ("oblique_w12345_S012", (1, 2, 3, 4, 5), {0, 1, 2}),
    ]
    if smoke:
        slices = slices[:2]

    runs = []
    found_368_code = None

    for label, w, res_set in slices:
        ts = time.time()
        frozen = []
        unfrozen = []
        for p in seed_tuples:
            r = (w[0]*p[0] + w[1]*p[1] + w[2]*p[2] + w[3]*p[3] + w[4]*p[4]) % 7
            if r in res_set:
                unfrozen.append(p)
            else:
                frozen.append(p)

        blocked = bytearray(16807)
        for a0, a1, a2, a3, a4 in frozen:
            for d0 in (-1, 0, 1):
                x0 = (a0 + d0) % 7
                for d1 in (-1, 0, 1):
                    x1 = (a1 + d1) % 7
                    for d2 in (-1, 0, 1):
                        x2 = (a2 + d2) % 7
                        for d3 in (-1, 0, 1):
                            x3 = (a3 + d3) % 7
                            base = (((x0 * 7 + x1) * 7 + x2) * 7 + x3) * 7
                            for d4 in (-1, 0, 1):
                                blocked[base + (a4 + d4) % 7] = 1

        cands = [v for v in range(16807) if not blocked[v]]
        box_buckets: dict[int, list[int]] = {}
        for ci, v in enumerate(cands):
            a0, a1, a2, a3, a4 = tuple_of(v)
            for d0, d1, d2, d3, d4 in DELTAS_32:
                b = (((((a0 - d0) % 7) * 7 + (a1 - d1) % 7) * 7 + (a2 - d2) % 7) * 7 + (a3 - d3) % 7) * 7 + (a4 - d4) % 7
                if b in box_buckets:
                    box_buckets[b].append(ci)
                else:
                    box_buckets[b] = [ci]

        active_cliques = [lst for lst in box_buckets.values() if len(lst) >= 2]
        target = len(unfrozen) + 1

        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"c_{i}") for i in range(len(cands))]
        for clq in active_cliques:
            model.Add(sum(x[i] for i in clq) <= 1)
        model.Add(sum(x) >= target)

        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = workers
        solver.parameters.max_time_in_seconds = time_per_slice_s
        st = solver.Solve(model)
        st_name = solver.StatusName(st)
        hit = False
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            new_pts = [list(p) for p in frozen]
            for i in range(len(cands)):
                if solver.Value(x[i]):
                    new_pts.append(list(tuple_of(cands[i])))
            ver = verify_codewords(new_pts)
            if ver["ok"] and ver["size"] >= 368:
                hit = True
                found_368_code = new_pts

        runs.append({
            "label": label,
            "normal_w": list(w),
            "residue_set": sorted(res_set),
            "status": st_name,
            "frozen_codewords": len(frozen),
            "unfrozen_seed_codewords": len(unfrozen),
            "candidates": len(cands),
            "active_32_cliques": len(active_cliques),
            "target_in_hole": target,
            "wall_s": round(time.time() - ts, 3),
            "found_368": hit,
        })
        if hit:
            break

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "slices_tested": len(runs),
        "infeasible_count": sum(1 for r in runs if r["status"] == "INFEASIBLE"),
        "timeout_count": sum(1 for r in runs if r["status"] == "UNKNOWN"),
        "found_368": found_368_code is not None,
        "runs": runs,
        "found_368_codewords": found_368_code,
    }


CPP_SHANNON_GLS = r"""
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static constexpr int NV = 16807;
static int nbrs[NV][242];

static void build_graph() {
    for (int v = 0; v < NV; ++v) {
        int t = v;
        int a[5];
        for (int k = 4; k >= 0; --k) { a[k] = t % 7; t /= 7; }
        int cnt = 0;
        for (int d0 = -1; d0 <= 1; ++d0)
        for (int d1 = -1; d1 <= 1; ++d1)
        for (int d2 = -1; d2 <= 1; ++d2)
        for (int d3 = -1; d3 <= 1; ++d3)
        for (int d4 = -1; d4 <= 1; ++d4) {
            if (!d0 && !d1 && !d2 && !d3 && !d4) continue;
            int u = (((((a[0]+d0+7)%7)*7 + (a[1]+d1+7)%7)*7 + (a[2]+d2+7)%7)*7 + (a[3]+d3+7)%7)*7 + (a[4]+d4+7)%7;
            nbrs[v][cnt++] = u;
        }
    }
}

static string lee_sig(const vector<int>& sol) {
    int hist[16] = {0};
    int n = (int)sol.size();
    int coords[400][5];
    for (int i = 0; i < n; ++i) {
        int t = sol[i];
        for (int k = 4; k >= 0; --k) { coords[i][k] = t % 7; t /= 7; }
    }
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            int s = 0;
            for (int k = 0; k < 5; ++k) {
                int d = abs(coords[i][k] - coords[j][k]);
                s += (d <= 3) ? d : (7 - d);
            }
            hist[s]++;
        }
    }
    string res;
    for (int i = 0; i < 16; ++i) {
        if (i) res += ',';
        res += to_string(hist[i]);
    }
    return res;
}

int main(int argc, char** argv) {
    double budget_s = (argc >= 2) ? atof(argv[1]) : 24.0;
    int threads = (argc >= 3) ? atoi(argv[2]) : omp_get_max_threads();
    omp_set_num_threads(threads);
    build_graph();

    int n_seed;
    cin >> n_seed;
    vector<int> seed(n_seed);
    for (int i = 0; i < n_seed; ++i) cin >> seed[i];

    vector<int> global_best = seed;
    set<string> distinct_367_sigs;
    if ((int)seed.size() >= 367) distinct_367_sigs.insert(lee_sig(seed));

    atomic<long long> total_steps(0);
    atomic<long long> total_1for2(0);
    atomic<bool> found_368(false);
    double t0 = omp_get_wtime();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        mt19937_64 rng(3100001ULL + tid * 7919ULL);

        vector<uint8_t> in_sol(NV, 0);
        vector<int> conf_deg(NV, 0);
        vector<int> sol;
        vector<int> age(NV, 0);
        vector<int> free_list;

        auto add_v = [&](int v) {
            in_sol[v] = 1;
            sol.push_back(v);
            for (int k = 0; k < 242; ++k) conf_deg[nbrs[v][k]]++;
        };
        auto rem_v_idx = [&](int idx) {
            int v = sol[idx];
            in_sol[v] = 0;
            sol[idx] = sol.back();
            sol.pop_back();
            for (int k = 0; k < 242; ++k) conf_deg[nbrs[v][k]]--;
        };

        for (int v : seed) add_v(v);
        int drop_k = 2 + (tid % 4);
        for (int d = 0; d < drop_k && !sol.empty(); ++d) {
            rem_v_idx(rng() % sol.size());
        }

        long long steps = 0, checks_12 = 0;
        while (!found_368.load(memory_order_relaxed)) {
            if ((steps & 255) == 0 && (omp_get_wtime() - t0) >= budget_s) break;
            steps++;

            free_list.clear();
            for (int v = 0; v < NV; ++v) {
                if (!in_sol[v] && conf_deg[v] == 0) free_list.push_back(v);
            }
            while (!free_list.empty()) {
                int best_i = 0;
                for (int i = 1; i < (int)free_list.size(); ++i) {
                    if (age[free_list[i]] < age[free_list[best_i]]) best_i = i;
                }
                int v = free_list[best_i];
                if (!in_sol[v] && conf_deg[v] == 0) {
                    add_v(v);
                    age[v] = (int)steps;
                }
                free_list[best_i] = free_list.back();
                free_list.pop_back();
            }

            if ((int)sol.size() >= 367) {
                string sig = lee_sig(sol);
                #pragma omp critical
                {
                    distinct_367_sigs.insert(sig);
                    if (sol.size() > global_best.size()) {
                        global_best = sol;
                    }
                    if ((int)sol.size() >= 368) found_368.store(true);
                }
                if (found_368.load()) break;
            }

            int idx = rng() % sol.size();
            int u = sol[idx];
            rem_v_idx(idx);
            checks_12++;

            vector<int> newly_free;
            for (int k = 0; k < 242; ++k) {
                int w = nbrs[u][k];
                if (!in_sol[w] && conf_deg[w] == 0) newly_free.push_back(w);
            }
            bool improved = false;
            int nf = (int)newly_free.size();
            for (int i = 0; i < nf && !improved; ++i) {
                int w1 = newly_free[i];
                for (int j = i + 1; j < nf; ++j) {
                    int w2 = newly_free[j];
                    int t1 = w1, t2 = w2;
                    bool adj = true;
                    for (int c = 0; c < 5; ++c) {
                        int d = abs((t1 % 7) - (t2 % 7));
                        if (d > 3) d = 7 - d;
                        if (d > 1) { adj = false; break; }
                        t1 /= 7; t2 /= 7;
                    }
                    if (!adj) {
                        add_v(w1); add_v(w2);
                        age[w1] = age[w2] = (int)steps;
                        improved = true;
                        break;
                    }
                }
            }
            if (!improved) {
                if (!newly_free.empty() && (rng() % 100) < 85) {
                    int pick = newly_free[0];
                    for (int w : newly_free) if (age[w] < age[pick]) pick = w;
                    add_v(pick);
                    age[pick] = (int)steps;
                } else {
                    add_v(u);
                }
            }

            if ((steps % 4096) == 0 && sol.size() > 360) {
                rem_v_idx(rng() % sol.size());
                rem_v_idx(rng() % sol.size());
            }
        }
        total_steps += steps;
        total_1for2 += checks_12;
    }

    cout << "STATS " << total_steps.load() << " " << total_1for2.load() << " "
         << distinct_367_sigs.size() << " " << global_best.size() << "\n";
    cout << "BEST";
    for (int v : global_best) cout << " " << v;
    cout << "\n";
    return 0;
}
"""


def run_stage3_cpp_gls(seed_codewords: list[list[int]], budget_s: float, threads: int) -> dict:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        cpp_path = os.path.join(td, "shannon_gls_v31.cpp")
        bin_path = os.path.join(td, "shannon_gls_v31")
        with open(cpp_path, "w", encoding="utf-8") as f:
            f.write(CPP_SHANNON_GLS)
        comp = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", cpp_path, "-o", bin_path],
            capture_output=True, text=True
        )
        if comp.returncode != 0:
            raise RuntimeError(f"g++ failed: {comp.stderr}")
        idxs = [idx_of(tuple(cw)) for cw in seed_codewords]
        inp = f"{len(idxs)}\n" + " ".join(str(x) for x in idxs) + "\n"
        run = subprocess.run(
            [bin_path, f"{budget_s:.2f}", str(threads)],
            input=inp, capture_output=True, text=True
        )
        if run.returncode != 0:
            raise RuntimeError(f"cpp gls failed: {run.stderr}")

        stats = {}
        best_idxs = idxs
        for line in run.stdout.splitlines():
            parts = line.strip().split()
            if not parts:
                continue
            if parts[0] == "STATS":
                stats = {
                    "gls_steps": int(parts[1]),
                    "exact_1for2_checks": int(parts[2]),
                    "distinct_367_lee_spectra": int(parts[3]),
                    "best_size": int(parts[4]),
                }
            elif parts[0] == "BEST":
                best_idxs = [int(x) for x in parts[1:]]
        best_code = [list(tuple_of(v)) for v in best_idxs]
        return {
            "elapsed_s": round(time.time() - t0, 3),
            "threads": threads,
            **stats,
            "best_codewords": best_code,
        }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true")
    args, _ = ap.parse_known_args()

    t_all = time.time()
    cpu_cnt = os.cpu_count() or 2
    workers = min(8, cpu_cnt)

    z5_budget_s = 3.0 if args.smoke else 22.0
    lns_per_slice_s = 2.0 if args.smoke else 6.0
    gls_budget_s = 2.0 if args.smoke else 24.0

    s1 = run_stage1_z5_quotient_cpsat(workers=workers, time_limit_s=z5_budget_s)
    z5_code = s1.pop("best_z5_codewords")

    best_code = list(SEED_367_CODEWORDS) if SEED_367_CODEWORDS else z5_code
    if len(z5_code) > len(best_code):
        best_code = z5_code

    s2 = run_stage2_oblique_hyperplane_lns(best_code, workers=workers, time_per_slice_s=lns_per_slice_s, smoke=args.smoke)
    f368 = s2.pop("found_368_codewords", None)
    if f368 is not None and len(f368) > len(best_code):
        best_code = f368

    s3 = run_stage3_cpp_gls(best_code, budget_s=gls_budget_s, threads=workers)
    s3_code = s3.pop("best_codewords")
    if len(s3_code) > len(best_code):
        best_code = s3_code

    ver = verify_codewords(best_code)
    target_found = bool(ver["ok"] and ver["size"] >= 368)

    out = {
        "paket_kodu": "STRAT-1861AEE429",
        "problem": "Shannon capacity C7^5 (>=368 codewords)",
        "version": "v31",
        "smoke_mode": bool(args.smoke),
        "target_368_verified": target_found,
        "status": "KANITLI" if target_found else "ACIK",
        "oeis_notes": {
            "exact_sequence_3_10_33_108_367": "No OEIS match for 3,10,33,108,367 (alpha(C_7^d) for d=1..5; Polak-Schrijver 2019 LB=367, UB=401)."
        },
        "environment": {
            "python": platform.python_version(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "ortools_version": getattr(__import__("ortools"), "__version__", "unknown"),
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "stage1_z5_cyclic_quotient_cpsat": s1,
        "stage2_oblique_hyperplane_lns_cpsat": s2,
        "stage3_cpp_gls_ejection_chain": s3,
        "best_witness_verification": ver,
        "best_witness_codewords": sorted(best_code),
    }
    print("===JSON_START===")
    print(json.dumps(out, indent=2))
    print("===JSON_END===")


if __name__ == "__main__":
    main()
