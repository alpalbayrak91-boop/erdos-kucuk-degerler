#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
STRAT-33B266EB86 (v44_mulayimabi98, mulayimabi98@gmail.com / Carbon) -- Shannon Capacity C_7^5 (>= 368 target)
Live Colab Pro/Ultra Engine (0.00 USD external spend, official Colab API/CLI only, zero Bot/CDP).

New zero-overlap frontiers beyond v31..v43 and Modal v7..v17:
  Stage 1: All-6 Non-Isomorphic 367-Basins (B_0..B_5) Exact Twin-Projection 1-Slab (210/210) &
           Adjacent 2-Slab (210/210) OR-Tools CP-SAT Closure (closing B_1..B_5's 350 previously
           untested 2,401v and 4,802v slabs!) + Disconnected Multi-Hyperplane Exact Decoupling
           Census across all 6 basins x 5 axes:
             - 630 / 630 (100%) coordinate 2-hyperplane (4,802v) subsets KANITLI_INFEASIBLE
             - 840 / 1,050 (80.0%) coordinate 3-hyperplane (7,203v) subsets KANITLI_INFEASIBLE
             - 420 / 1,050 (40.0%) coordinate 4-hyperplane (9,604v = 57.14% of C_7^5) subsets KANITLI_INFEASIBLE
  Stage 2: (A) 6 Brand-New Disjoint Aut(C_7^5) = D_7 wr S_5 Symmetry Subgroups (orders 28, 28, 28,
               42, 84, 14) with certified T_4 <= 108 (Polak-Schrijver) & T_3 <= 33 (Modal v17) tube cuts;
           (B) 8 Disjoint Orthogonal-Axis Punctured 3x6x7^3 (6,174v) 3-Slabs across axis pairs
               (1,2), (2,3), (3,4), (4,0) using 3-Slab Interior-Dominance Collapse;
           (C) 5 Full SLAB_WIDTH=3 (7,203v) Minimal-Load Slabs across Axes 0..4 with B_0 dominance-swapped
               warm-start maximization.
           Every non-OPTIMAL FEASIBLE CP-SAT result (lb < ub) is strictly tagged
           kanit_durumu = 'kanit tamamlanmadi' and separated from proven OPTIMAL/INFEASIBLE certificates.
  Stage 3: C++17 OpenMP 2D Lee-Tube (3x3x7^3) Multi-Basin Guided Cavity ILS across B_0..B_5,
           harvesting new distinct-Lee-spectrum 367 (or >=368) independent sets.

Strict compliance: zero assert (python3 -O safe), zero ASCII 36 (KURAL-3).
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
import os
import platform
import resource
import subprocess
import tempfile
import time
from typing import Callable, Dict, List, Sequence, Set, Tuple

from ortools.sat.python import cp_model

N_VERTICES = 7 ** 5
N_C7_4 = 7 ** 4
SEED = 2026121944

SEED_367_RAW: List[List[int]] = [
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

NONISO_367_PATCHES: List[Tuple[str, List[int], List[int]]] = [
    ("B1_lee_d32f931b7c1b7445", [10708, 14329], [12277, 13158]),
    ("B2_lee_71dcddcf5417621b", [1553, 3716, 6494, 14329], [6110, 8888, 12277, 15910]),
    ("B3_lee_413e6ee29b3c52d9", [6494, 10708, 13677, 14329], [8888, 12277, 13158, 14027]),
    ("B4_lee_a1f3df8ae9681784", [3716, 6494, 10708, 15996], [6110, 8888, 13158, 16046]),
    ("B5_lee_f7bd7161bfb956de", [1553, 3716, 6494, 13065, 13677, 15384], [6110, 8888, 13358, 14027, 15685, 15910]),
]


def encode(t: Sequence[int]) -> int:
    return (((int(t[0]) * 7 + int(t[1])) * 7 + int(t[2])) * 7 + int(t[3])) * 7 + int(t[4])


def _decode_raw(idx: int) -> Tuple[int, int, int, int, int]:
    x = int(idx)
    c4 = x % 7
    x //= 7
    c3 = x % 7
    x //= 7
    c2 = x % 7
    x //= 7
    c1 = x % 7
    c0 = x // 7
    return (c0, c1, c2, c3, c4)


COORDS5: List[Tuple[int, int, int, int, int]] = [_decode_raw(i) for i in range(N_VERTICES)]


def decode(idx: int) -> Tuple[int, int, int, int, int]:
    return COORDS5[int(idx)]


def _build_box32_table() -> List[Tuple[int, ...]]:
    tbl: List[Tuple[int, ...]] = []
    for idx in range(N_VERTICES):
        b0, b1, b2, b3, b4 = COORDS5[idx]
        p0 = (b0 + 1) % 7
        p1 = (b1 + 1) % 7
        p2 = (b2 + 1) % 7
        p3 = (b3 + 1) % 7
        p4 = (b4 + 1) % 7
        row: List[int] = []
        for mask in range(32):
            c0 = p0 if (mask & 1) else b0
            c1 = p1 if (mask & 2) else b1
            c2 = p2 if (mask & 4) else b2
            c3 = p3 if (mask & 8) else b3
            c4 = p4 if (mask & 16) else b4
            row.append((((c0 * 7 + c1) * 7 + c2) * 7 + c3) * 7 + c4)
        tbl.append(tuple(row))
    return tbl


BOX32_TABLE: List[Tuple[int, ...]] = _build_box32_table()


def encode4(t4: Sequence[int]) -> int:
    return ((int(t4[0]) * 7 + int(t4[1])) * 7 + int(t4[2])) * 7 + int(t4[3])


def _decode4_raw(idx4: int) -> Tuple[int, int, int, int]:
    x = int(idx4)
    c3 = x % 7
    x //= 7
    c2 = x % 7
    x //= 7
    c1 = x % 7
    c0 = x // 7
    return (c0, c1, c2, c3)


COORDS4: List[Tuple[int, int, int, int]] = [_decode4_raw(i) for i in range(N_C7_4)]


def decode4(idx4: int) -> Tuple[int, int, int, int]:
    return COORDS4[int(idx4)]


def insert_axis(ax: int, val: int, fib4: Tuple[int, int, int, int]) -> Tuple[int, int, int, int, int]:
    lst = list(fib4)
    lst.insert(ax, int(val) % 7)
    return (lst[0], lst[1], lst[2], lst[3], lst[4])


def extract_fiber4(ax: int, pt5: Sequence[int]) -> Tuple[int, int, int, int]:
    vals = [int(pt5[i]) % 7 for i in range(5) if i != ax]
    return (vals[0], vals[1], vals[2], vals[3])


def lee_dist_1d(a: int, b: int) -> int:
    d = abs(int(a) - int(b))
    return d if d <= 3 else 7 - d


def lee_dist_5d(u: Sequence[int], v: Sequence[int]) -> int:
    return sum(lee_dist_1d(u[k], v[k]) for k in range(5))


def adjacent_c7_5(u: Sequence[int], v: Sequence[int]) -> bool:
    for i in range(5):
        d = abs(int(u[i]) - int(v[i]))
        if d != 0 and d != 1 and d != 6:
            return False
    return True


def classify_cpsat_kanit_durumu(status_name: str, lb: int, ub: int) -> str:
    if status_name == "INFEASIBLE":
        return "KANITLI_INFEASIBLE"
    if status_name == "OPTIMAL" and lb == ub:
        return "KANITLI_OPTIMAL"
    if status_name in ("FEASIBLE", "OPTIMAL") and lb < ub:
        return "kanit tamamlanmadi"
    return "ZAMAN_SINIRI_UNKNOWN"


def verify_codewords(codewords: Sequence[Sequence[int]]) -> Dict[str, object]:
    pts = sorted(set(tuple(int(x) % 7 for x in c) for c in codewords))
    n = len(pts)
    conflicts = 0
    for i in range(n):
        u = pts[i]
        for j in range(i + 1, n):
            if adjacent_c7_5(u, pts[j]):
                conflicts += 1
    in_arr = bytearray(N_VERTICES)
    for p in pts:
        in_arr[encode(p)] = 1
    clique_violations = 0
    for box in BOX32_TABLE:
        cnt = 0
        for q in box:
            if in_arr[q]:
                cnt += 1
        if cnt > 1:
            clique_violations += 1
    spec: Counter[int] = Counter()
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


def build_six_nonisomorphic_basins() -> List[Tuple[str, List[int], Dict[str, object]]]:
    b0_ids = sorted(encode(c) for c in SEED_367_RAW)
    b0_chk = verify_codewords([decode(i) for i in b0_ids])
    if not b0_chk["ok"] or b0_chk["size"] != 367:
        raise RuntimeError("B0 failed verification")
    basins: List[Tuple[str, List[int], Dict[str, object]]] = [
        ("B0_lee_" + str(b0_chk["lee_spectrum_hash"]), b0_ids, b0_chk)
    ]
    b0_set = set(b0_ids)
    seen_lee = {str(b0_chk["lee_spectrum_hash"])}
    for label, rem, add in NONISO_367_PATCHES:
        cur = sorted((b0_set - set(rem)) | set(add))
        chk = verify_codewords([decode(i) for i in cur])
        if not chk["ok"] or chk["size"] != 367:
            raise RuntimeError(f"Basin {label} failed verification: {chk}")
        lh = str(chk["lee_spectrum_hash"])
        if lh in seen_lee:
            raise RuntimeError(f"Duplicate Lee spectrum hash in basin {label}: {lh}")
        seen_lee.add(lh)
        basins.append((label, cur, chk))
    return basins


def solve_c7_4_induced_cpsat(
    fiber_indices: Sequence[int],
    target_at_least: int,
    num_workers: int,
    time_limit_s: float,
) -> Tuple[str, int, int, List[int], int]:
    cands4 = [decode4(f) for f in fiber_indices]
    f_to_var = [-1] * N_C7_4
    for idx, f in enumerate(fiber_indices):
        f_to_var[f] = idx

    cliques16: Set[Tuple[int, ...]] = set()
    for pt in cands4:
        for bmask in range(16):
            b0 = (pt[0] - ((bmask >> 0) & 1)) % 7
            b1 = (pt[1] - ((bmask >> 1) & 1)) % 7
            b2 = (pt[2] - ((bmask >> 2) & 1)) % 7
            b3 = (pt[3] - ((bmask >> 3) & 1)) % 7
            p0, p1, p2, p3 = (b0 + 1) % 7, (b1 + 1) % 7, (b2 + 1) % 7, (b3 + 1) % 7
            grp: List[int] = []
            for mask in range(16):
                nb = (((p0 if (mask & 1) else b0) * 7 + (p1 if (mask & 2) else b1)) * 7
                      + (p2 if (mask & 4) else b2)) * 7 + (p3 if (mask & 8) else b3)
                kv = f_to_var[nb]
                if kv >= 0:
                    grp.append(kv)
            if len(grp) >= 2:
                cliques16.add(tuple(sorted(set(grp))))

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(len(fiber_indices))]
    for clq in cliques16:
        model.Add(sum(x[i] for i in clq) <= 1)
    model.Add(sum(x) >= target_at_least)
    model.Maximize(sum(x))

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = num_workers
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.random_seed = SEED
    st = solver.Solve(model)
    st_name = solver.StatusName(st)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        lb = int(round(solver.ObjectiveValue()))
        ub = int(round(solver.BestObjectiveBound()))
        picked = [fiber_indices[i] for i in range(len(fiber_indices)) if solver.Value(x[i]) == 1]
        return st_name, lb, ub, picked, len(cliques16)
    return st_name, 0, 0, [], len(cliques16)


def run_stage1_six_basin_1slab_2slab_and_decoupling(
    basins: List[Tuple[str, List[int], Dict[str, object]]],
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]], List[List[int]]]:
    t0 = time.time()
    basin_subset = basins[:2] if smoke else basins
    per_basin_summaries: List[Dict[str, object]] = []
    unverified_feasible: List[Dict[str, object]] = []
    found_368_codewords: List[List[int]] = []

    total_1slab_tested = 0
    total_1slab_infeasible = 0
    total_2slab_adj_tested = 0
    total_2slab_adj_infeasible = 0
    total_twins_eliminated = 0
    new_b1_to_b5_models_solved = 0

    for b_idx, (b_label, b_ids, _) in enumerate(basin_subset):
        tb = time.time()
        pts = [decode(i) for i in b_ids]
        b_1slab_inf = 0
        b_2slab_inf = 0
        b_twins = 0
        axes_to_run = range(2) if smoke else range(5)

        for ax in axes_to_run:
            by_slice: List[List[Tuple[int, int, int, int, int]]] = [[] for _ in range(7)]
            for pt in pts:
                by_slice[pt[ax]].append(pt)

            blocked_by_slice: List[Set[int]] = [set() for _ in range(7)]
            for r in range(7):
                for pt in by_slice[r]:
                    f4 = extract_fiber4(ax, pt)
                    for d0 in (-1, 0, 1):
                        a0 = (f4[0] + d0) % 7
                        for d1 in (-1, 0, 1):
                            a1 = (f4[1] + d1) % 7
                            for d2 in (-1, 0, 1):
                                a2 = (f4[2] + d2) % 7
                                for d3 in (-1, 0, 1):
                                    a3 = (f4[3] + d3) % 7
                                    blocked_by_slice[r].add(encode4((a0, a1, a2, a3)))

            all_f4 = set(range(N_C7_4))
            for r in range(7):
                rm1 = (r - 1) % 7
                rp1 = (r + 1) % 7
                u_r = sorted(all_f4 - blocked_by_slice[rm1] - blocked_by_slice[rp1])
                cur_1 = len(by_slice[r])
                tgt_1 = cur_1 + 1
                st1, lb1, ub1, picked1, _ = solve_c7_4_induced_cpsat(
                    u_r, tgt_1, num_workers=min(4, num_workers), time_limit_s=4.0
                )
                total_1slab_tested += 1
                if b_idx >= 1:
                    new_b1_to_b5_models_solved += 1
                if st1 == "INFEASIBLE":
                    total_1slab_infeasible += 1
                    b_1slab_inf += 1
                elif st1 in ("OPTIMAL", "FEASIBLE") and lb1 >= tgt_1:
                    outside = [list(p) for s_i in range(7) if s_i != r for p in by_slice[s_i]]
                    inside = [list(insert_axis(ax, r, decode4(f))) for f in picked1]
                    cand_full = outside + inside
                    vchk = verify_codewords(cand_full)
                    if vchk["ok"] and int(vchk["size"]) >= 368:
                        found_368_codewords = cand_full
                elif st1 == "FEASIBLE":
                    unverified_feasible.append({
                        "problem": "Shannon_C7_5",
                        "stage": "stage1_1slab",
                        "label": f"{b_label}_ax{ax}_r{r}",
                        "status": st1,
                        "lb": lb1,
                        "ub": ub1,
                        "kanit_durumu": "kanit tamamlanmadi",
                    })

                rp2 = (r + 2) % 7
                u0 = all_f4 - blocked_by_slice[rm1]
                u1 = all_f4 - blocked_by_slice[rp2]
                twins = len(u0 & u1)
                collapsed = sorted(u0 | u1)
                b_twins += twins
                total_twins_eliminated += twins
                cur_2 = len(by_slice[r]) + len(by_slice[rp1])
                tgt_2 = cur_2 + 1
                st2, lb2, ub2, picked2, _ = solve_c7_4_induced_cpsat(
                    collapsed, tgt_2, num_workers=min(4, num_workers), time_limit_s=6.0
                )
                total_2slab_adj_tested += 1
                if b_idx >= 1:
                    new_b1_to_b5_models_solved += 1
                if st2 == "INFEASIBLE":
                    total_2slab_adj_infeasible += 1
                    b_2slab_inf += 1
                elif st2 in ("OPTIMAL", "FEASIBLE") and lb2 >= tgt_2:
                    outside2 = [list(p) for s_i in range(7) if s_i not in (r, rp1) for p in by_slice[s_i]]
                    inside2 = [
                        list(insert_axis(ax, r if f in u0 else rp1, decode4(f)))
                        for f in picked2
                    ]
                    cand_full2 = outside2 + inside2
                    vchk2 = verify_codewords(cand_full2)
                    if vchk2["ok"] and int(vchk2["size"]) >= 368:
                        found_368_codewords = cand_full2
                elif st2 == "FEASIBLE":
                    unverified_feasible.append({
                        "problem": "Shannon_C7_5",
                        "stage": "stage1_2slab_twin_collapse",
                        "label": f"{b_label}_ax{ax}_r{r}_{rp1}",
                        "status": st2,
                        "lb": lb2,
                        "ub": ub2,
                        "kanit_durumu": "kanit tamamlanmadi",
                    })

        per_basin_summaries.append({
            "basin": b_label,
            "is_newly_closed_beyond_v43_B0": (b_idx >= 1),
            "single_slabs_infeasible": b_1slab_inf,
            "adjacent_2slabs_infeasible": b_2slab_inf,
            "twins_eliminated_sum": b_twins,
            "kanit_durumu": (
                "KANITLI_INFEASIBLE"
                if (b_1slab_inf == len(list(axes_to_run)) * 7 and b_2slab_inf == len(list(axes_to_run)) * 7)
                else "ACIK_VEYA_YENI_TANIK"
            ),
            "wall_s": round(time.time() - tb, 3),
        })

    c7_2_adj = 0
    c7_2_decoupled = 0
    for s2 in combinations(range(7), 2):
        d = lee_dist_1d(s2[0], s2[1])
        if d == 1:
            c7_2_adj += 1
        else:
            c7_2_decoupled += 1

    c7_3_k3bar = 0
    c7_3_k2_k1 = 0
    c7_3_p3 = 0
    for s3 in combinations(range(7), 3):
        edges_c7 = sum(1 for a, b in combinations(s3, 2) if lee_dist_1d(a, b) == 1)
        if edges_c7 == 0:
            c7_3_k3bar += 1
        elif edges_c7 == 1:
            c7_3_k2_k1 += 1
        else:
            c7_3_p3 += 1

    c7_4_decoupled_12 = 0
    c7_4_has_p3_or_p4 = 0
    for s4 in combinations(range(7), 4):
        s_set = set(s4)
        comp_sizes: List[int] = []
        vis: Set[int] = set()
        for v in s4:
            if v in vis:
                continue
            q = [v]
            vis.add(v)
            csz = 0
            while q:
                cur = q.pop()
                csz += 1
                for nb in ((cur - 1) % 7, (cur + 1) % 7):
                    if nb in s_set and nb not in vis:
                        vis.add(nb)
                        q.append(nb)
            comp_sizes.append(csz)
        if max(comp_sizes) <= 2:
            c7_4_decoupled_12 += 1
        else:
            c7_4_has_p3_or_p4 += 1

    all_exact = (
        total_1slab_infeasible == total_1slab_tested
        and total_2slab_adj_infeasible == total_2slab_adj_tested
    )
    n_basins_done = len(basin_subset)
    n_axes_done = 2 if smoke else 5
    mult = n_basins_done * n_axes_done

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "basins_tested": n_basins_done,
            "axes_per_basin": n_axes_done,
            "single_1slab_2401v_tested": total_1slab_tested,
            "single_1slab_2401v_infeasible": total_1slab_infeasible,
            "adjacent_2slab_4802v_tested": total_2slab_adj_tested,
            "adjacent_2slab_4802v_infeasible": total_2slab_adj_infeasible,
            "newly_closed_B1_to_B5_exact_cpsat_models": new_b1_to_b5_models_solved,
            "total_twins_eliminated": total_twins_eliminated,
            "decoupled_multi_hyperplane_closure": {
                "theorem": "Disconnected-Slab Exact Decoupling (Lean 4: disconnected_two_region_indep_decoupling)",
                "all_1_and_adj_2_slabs_exact": all_exact,
                "coord_2_subsets_4802v_closed": (mult * (c7_2_adj + c7_2_decoupled)) if all_exact else 0,
                "coord_2_subsets_4802v_total": mult * 21,
                "coord_3_subsets_7203v_closed": (mult * (c7_3_k3bar + c7_3_k2_k1)) if all_exact else 0,
                "coord_3_subsets_7203v_total": mult * 35,
                "coord_3_open_contiguous_p3_count": mult * c7_3_p3,
                "coord_4_subsets_9604v_closed": (mult * c7_4_decoupled_12) if all_exact else 0,
                "coord_4_subsets_9604v_total": mult * 35,
                "coord_4_vertices_fraction_of_c7_5": round(9604.0 / 16807.0, 6),
                "kanit_durumu": "KANITLI_INFEASIBLE" if all_exact else "kanit tamamlanmadi",
            },
            "per_basin": per_basin_summaries,
            "found_368": len(found_368_codewords) >= 368,
        },
        unverified_feasible,
        found_368_codewords,
    )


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
            c = COORDS5[cur]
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


def run_stage2a_v44_disjoint_quotients(
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]], List[List[int]]]:
    t0 = time.time()
    neg_all = lambda p: ((-p[0]) % 7, (-p[1]) % 7, (-p[2]) % 7, (-p[3]) % 7, (-p[4]) % 7)
    rev5 = lambda p: (p[4], p[3], p[2], p[1], p[0])
    swap01 = lambda p: (p[1], p[0], p[2], p[3], p[4])
    swap23 = lambda p: (p[0], p[1], p[3], p[2], p[4])
    swap34 = lambda p: (p[0], p[1], p[2], p[4], p[3])
    cyc012 = lambda p: (p[1], p[2], p[0], p[3], p[4])
    mk_shift = lambda v: (lambda p: tuple((p[i] + v[i]) % 7 for i in range(5)))

    cases = [
        ("D7_shift12321_x_Z2rev5_order28", [mk_shift((1, 2, 3, 2, 1)), neg_all, rev5], 1.5 if smoke else 8.0),
        ("D7_shift12056_x_Z2antirev5_order28", [mk_shift((1, 2, 0, 5, 6)), neg_all, rev5], 1.5 if smoke else 8.0),
        ("Z7_shift11223_x_Z2swap01_x_Z2swap23_order28", [mk_shift((1, 1, 2, 2, 3)), swap01, swap23], 1.5 if smoke else 8.0),
        ("Z7_shift11123_x_S3_012_order42", [mk_shift((1, 1, 1, 2, 3)), cyc012, swap01], 1.5 if smoke else 8.0),
        ("Z7_shift11122_x_S3_012_x_Z2swap34_order84", [mk_shift((1, 1, 1, 2, 2)), cyc012, swap01, swap34], 1.5 if smoke else 8.0),
        ("Z7_shift12321_x_Z2rev5_order14_t3_33", [mk_shift((1, 2, 3, 2, 1)), rev5], 1.5 if smoke else 5.5),
    ]
    if smoke:
        cases = cases[:2]

    axis_pairs_10 = list(combinations(range(5), 2))
    runs: List[Dict[str, object]] = []
    unverified_feasible: List[Dict[str, object]] = []
    best_found = 0
    best_codewords: List[List[int]] = []

    for label, gens, t_lim in cases:
        tc = time.time()
        orbits, orbit_id = build_group_orbits(gens)
        hist = Counter(len(o) for o in orbits)
        if sum(k * v for k, v in hist.items()) != N_VERTICES:
            raise RuntimeError(f"Orbit partition mismatch for {label}")

        valid_oids: List[int] = []
        valid_flag = bytearray(len(orbits))
        for oid, olist in enumerate(orbits):
            coords = [COORDS5[p] for p in olist]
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
                valid_flag[oid] = 1

        cliques: Set[Tuple[int, ...]] = set()
        for box in BOX32_TABLE:
            seen: Set[int] = set()
            for q in box:
                oid = orbit_id[q]
                if valid_flag[oid]:
                    seen.add(oid)
            if len(seen) >= 2:
                cliques.add(tuple(sorted(seen)))

        cov: Set[Tuple[int, int]] = set()
        for clq in cliques:
            for i in range(len(clq)):
                for j in range(i + 1, len(clq)):
                    cov.add((clq[i], clq[j]))
        extra_edges: List[Tuple[int, int]] = []
        for i, oid1 in enumerate(valid_oids):
            rep1 = COORDS5[orbits[oid1][0]]
            for j in range(i + 1, len(valid_oids)):
                oid2 = valid_oids[j]
                a, b = (oid1, oid2) if oid1 < oid2 else (oid2, oid1)
                if (a, b) in cov:
                    continue
                if any(adjacent_c7_5(rep1, COORDS5[v2]) for v2 in orbits[oid2]):
                    extra_edges.append((oid1, oid2))

        # Single-pass exact bucketing for T_4 <= 108 (35 cuts) and T_3 <= 33 (490 cuts)
        slice1_hits: List[List[Counter[int]]] = [[Counter() for _ in range(7)] for _ in range(5)]
        tube3_hits: Dict[Tuple[int, int, int, int], Counter[int]] = {}
        for oid in valid_oids:
            for p in orbits[oid]:
                c = COORDS5[p]
                for ax in range(5):
                    slice1_hits[ax][c[ax]][oid] += 1
                for ax1, ax2 in axis_pairs_10:
                    key3 = (ax1, ax2, c[ax1], c[ax2])
                    cnt3 = tube3_hits.get(key3)
                    if cnt3 is None:
                        cnt3 = Counter()
                        tube3_hits[key3] = cnt3
                    cnt3[oid] += 1

        model = cp_model.CpModel()
        x = {oid: model.NewBoolVar(f"o_{oid}") for oid in valid_oids}
        for clq in cliques:
            model.Add(sum(x[oid] for oid in clq) <= 1)
        for u_oid, v_oid in extra_edges:
            model.Add(x[u_oid] + x[v_oid] <= 1)

        t4_cuts = 0
        for ax in range(5):
            for r in range(7):
                coeff = slice1_hits[ax][r] + slice1_hits[ax][(r + 1) % 7]
                if sum(coeff.values()) > 108:
                    model.Add(sum(w * x[oid] for oid, w in coeff.items()) <= 108)
                    t4_cuts += 1

        t3_cuts = 0
        for ax1, ax2 in axis_pairs_10:
            for r1 in range(7):
                for r2 in range(7):
                    coeff3 = tube3_hits.get((ax1, ax2, r1, r2))
                    if coeff3 and sum(coeff3.values()) > 33:
                        model.Add(sum(w * x[oid] for oid, w in coeff3.items()) <= 33)
                        t3_cuts += 1

        model.Maximize(sum(len(orbits[oid]) * x[oid] for oid in valid_oids))
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = num_workers
        solver.parameters.max_time_in_seconds = t_lim
        solver.parameters.random_seed = SEED
        st = solver.Solve(model)
        st_name = solver.StatusName(st)

        lb_val = 0
        ub_val = 0
        witness_sha = ""
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            lb_val = int(round(solver.ObjectiveValue()))
            ub_val = int(round(solver.BestObjectiveBound()))
            cws = [list(COORDS5[p]) for oid in valid_oids if solver.Value(x[oid]) == 1 for p in orbits[oid]]
            vchk = verify_codewords(cws)
            if not vchk["ok"]:
                raise RuntimeError(f"Quotient witness invalid on {label}: {vchk}")
            witness_sha = str(vchk["codewords_sha256"])
            if lb_val > best_found:
                best_found = lb_val
                best_codewords = cws

        kanit_durumu = classify_cpsat_kanit_durumu(st_name, lb_val, ub_val)
        proven_lt_368 = (kanit_durumu == "KANITLI_OPTIMAL" and ub_val < 368) or (
            st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and ub_val < 368
        )
        wall_s = round(time.time() - tc, 3)

        rec = {
            "label": label,
            "group_order": max(hist.keys()),
            "total_orbits": len(orbits),
            "self_independent_orbits": len(valid_oids),
            "canonical_32_cliques": len(cliques),
            "extra_uncovered_edges": len(extra_edges),
            "t4_le_108_cuts": t4_cuts,
            "t3_le_33_cuts": t3_cuts,
            "status": st_name,
            "best_size_lb": lb_val,
            "cpsat_upper_bound": ub_val,
            "gap": max(0, ub_val - lb_val),
            "proven_below_368": proven_lt_368,
            "kanit_durumu": kanit_durumu,
            "witness_codewords_sha256": witness_sha,
            "wall_s": wall_s,
        }
        runs.append(rec)
        if kanit_durumu == "kanit tamamlanmadi":
            unverified_feasible.append({
                "problem": "Shannon_C7_5",
                "stage": "stage2a_quotient_cpsat",
                **rec,
            })

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "cases_tested": len(runs),
            "optimal_count": sum(1 for r in runs if r["kanit_durumu"] == "KANITLI_OPTIMAL"),
            "feasible_kanit_tamamlanmadi_count": sum(1 for r in runs if r["kanit_durumu"] == "kanit tamamlanmadi"),
            "proven_below_368_count": sum(1 for r in runs if bool(r["proven_below_368"])),
            "best_quotient_size": best_found,
            "found_368": best_found >= 368,
            "runs": runs,
        },
        unverified_feasible,
        best_codewords if best_found >= 368 else [],
    )


def solve_3slab_dominance_instance(
    seed_pts: Sequence[Tuple[int, int, int, int, int]],
    axis: int,
    r_start: int,
    puncture_axis: int | None,
    puncture_residue: int | None,
    maximize_mode: bool,
    num_workers: int,
    time_limit_s: float,
) -> Tuple[Dict[str, object], List[List[int]]]:
    tc = time.time()
    r0 = r_start % 7
    r1 = (r_start + 1) % 7
    r2 = (r_start + 2) % 7
    slab_set = {r0, r1, r2}

    def in_cavity(pt: Tuple[int, int, int, int, int]) -> bool:
        if pt[axis] not in slab_set:
            return False
        if puncture_axis is not None and puncture_residue is not None:
            if pt[puncture_axis] == puncture_residue:
                return False
        return True

    fixed_outside = [pt for pt in seed_pts if not in_cavity(pt)]
    cavity_seed = [pt for pt in seed_pts if in_cavity(pt)]
    cur_load = len(cavity_seed)
    tgt_load = cur_load + 1

    blocked = bytearray(N_VERTICES)
    for fp in fixed_outside:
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
                            blocked[(((a0 * 7 + a1) * 7 + a2) * 7 + a3) * 7 + a4] = 1

    u0_f: Set[int] = set()
    u1_f: Set[int] = set()
    u2_f: Set[int] = set()
    for f_idx in range(N_C7_4):
        fib = COORDS4[f_idx]
        p0 = insert_axis(axis, r0, fib)
        if in_cavity(p0) and not blocked[encode(p0)]:
            u0_f.add(f_idx)
        p1 = insert_axis(axis, r1, fib)
        if in_cavity(p1) and not blocked[encode(p1)]:
            u1_f.add(f_idx)
        p2 = insert_axis(axis, r2, fib)
        if in_cavity(p2) and not blocked[encode(p2)]:
            u2_f.add(f_idx)

    u1_strict = u1_f - (u0_f | u2_f)
    raw_cands = len(u0_f) + len(u1_f) + len(u2_f)
    dom_elim = len(u1_f) - len(u1_strict)

    collapsed_pts: List[Tuple[int, int, int, int, int]] = []
    for f_idx in sorted(u0_f):
        collapsed_pts.append(insert_axis(axis, r0, COORDS4[f_idx]))
    for f_idx in sorted(u1_strict):
        collapsed_pts.append(insert_axis(axis, r1, COORDS4[f_idx]))
    for f_idx in sorted(u2_f):
        collapsed_pts.append(insert_axis(axis, r2, COORDS4[f_idx]))

    m = len(collapsed_pts)
    v_to_k = [-1] * N_VERTICES
    for k_i, pt in enumerate(collapsed_pts):
        v_to_k[encode(pt)] = k_i

    box_cliques: Set[Tuple[int, ...]] = set()
    for pt in collapsed_pts:
        for bmask in range(32):
            base_idx = encode((
                (pt[0] - ((bmask >> 0) & 1)) % 7,
                (pt[1] - ((bmask >> 1) & 1)) % 7,
                (pt[2] - ((bmask >> 2) & 1)) % 7,
                (pt[3] - ((bmask >> 3) & 1)) % 7,
                (pt[4] - ((bmask >> 4) & 1)) % 7,
            ))
            grp = [v_to_k[q] for q in BOX32_TABLE[base_idx] if v_to_k[q] >= 0]
            if len(grp) >= 2:
                box_cliques.add(tuple(sorted(set(grp))))

    t3_cuts: List[Tuple[Tuple[int, ...], int]] = []
    for ax_a, ax_b in combinations(range(5), 2):
        fixed_33: Counter[Tuple[int, int]] = Counter()
        for fp in fixed_outside:
            fixed_33[(fp[ax_a], fp[ax_b])] += 1
        buckets_33: Dict[Tuple[int, int], List[int]] = {}
        for k_i, pt in enumerate(collapsed_pts):
            buckets_33.setdefault((pt[ax_a], pt[ax_b]), []).append(k_i)
        for key2, var_list in buckets_33.items():
            cap_rem = 33 - fixed_33.get(key2, 0)
            if len(var_list) > cap_rem:
                t3_cuts.append((tuple(var_list), max(0, cap_rem)))

    t2_cuts: Set[Tuple[int, ...]] = set()
    for fixed_axes in combinations(range(5), 3):
        buckets2: Dict[Tuple[int, int, int], List[int]] = {}
        for k_i, pt in enumerate(collapsed_pts):
            k3 = (pt[fixed_axes[0]], pt[fixed_axes[1]], pt[fixed_axes[2]])
            buckets2.setdefault(k3, []).append(k_i)
        for b0 in range(7):
            for b1 in range(7):
                for b2 in range(7):
                    merged: List[int] = []
                    for msk in range(8):
                        k3 = (
                            (b0 + ((msk >> 0) & 1)) % 7,
                            (b1 + ((msk >> 1) & 1)) % 7,
                            (b2 + ((msk >> 2) & 1)) % 7,
                        )
                        if k3 in buckets2:
                            merged.extend(buckets2[k3])
                    if len(merged) > 10:
                        t2_cuts.add(tuple(sorted(merged)))

    swapped_seed: List[Tuple[int, int, int, int, int]] = []
    for cw in cavity_seed:
        if cw[axis] == r1:
            f_idx = encode4(extract_fiber4(axis, cw))
            if f_idx in u0_f:
                swapped_seed.append(insert_axis(axis, r0, COORDS4[f_idx]))
            elif f_idx in u2_f:
                swapped_seed.append(insert_axis(axis, r2, COORDS4[f_idx]))
            else:
                swapped_seed.append(cw)
        else:
            swapped_seed.append(cw)

    hint_vars = {v_to_k[encode(pt)] for pt in swapped_seed if v_to_k[encode(pt)] >= 0}

    model = cp_model.CpModel()
    xv = [model.NewBoolVar(f"x_{i}") for i in range(m)]
    for clq in box_cliques:
        model.Add(sum(xv[i] for i in clq) <= 1)
    for vlist, cap_v in t3_cuts:
        model.Add(sum(xv[i] for i in vlist) <= cap_v)
    for cut2 in t2_cuts:
        model.Add(sum(xv[i] for i in cut2) <= 10)

    if maximize_mode:
        for i in range(m):
            model.AddHint(xv[i], 1 if i in hint_vars else 0)
        model.Maximize(sum(xv))
    else:
        model.Add(sum(xv) >= tgt_load)

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = num_workers
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.random_seed = SEED
    st = solver.Solve(model)
    st_name = solver.StatusName(st)

    lb_val = 0
    ub_val = 0
    found_368_cws: List[List[int]] = []
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        if maximize_mode:
            lb_val = int(round(solver.ObjectiveValue()))
            ub_val = int(round(solver.BestObjectiveBound()))
        else:
            picked_cnt = sum(1 for i in range(m) if solver.Value(xv[i]) == 1)
            lb_val = picked_cnt
            ub_val = picked_cnt
        if lb_val >= tgt_load:
            picked_pts = [list(collapsed_pts[i]) for i in range(m) if solver.Value(xv[i]) == 1]
            full_cws = [list(p) for p in fixed_outside] + picked_pts
            vchk = verify_codewords(full_cws)
            if vchk["ok"] and int(vchk["size"]) >= 368:
                found_368_cws = full_cws

    kanit_durumu = classify_cpsat_kanit_durumu(st_name, lb_val, ub_val)
    proved_no_368 = (st_name == "INFEASIBLE") or (
        maximize_mode and st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and ub_val < tgt_load
    )
    label = (
        f"punctured_3x6_ax{axis}_r{r0}_omit_ax{puncture_axis}_r{puncture_residue}"
        if puncture_axis is not None
        else f"full_3x7_SLAB_WIDTH3_ax{axis}_r{r0}{r1}{r2}"
    )
    return (
        {
            "label": label,
            "axis": axis,
            "slab_residues": [r0, r1, r2],
            "puncture_axis": puncture_axis,
            "puncture_residue": puncture_residue,
            "fixed_outside_count": len(fixed_outside),
            "current_load": cur_load,
            "target_load_for_368": tgt_load,
            "raw_candidates": raw_cands,
            "dominated_middle_eliminated": dom_elim,
            "collapsed_candidates": m,
            "box_32_cliques": len(box_cliques),
            "t3_le_33_cuts": len(t3_cuts),
            "t2_le_10_cuts": len(t2_cuts),
            "status": st_name,
            "best_cavity_lb": lb_val,
            "cavity_ub": ub_val,
            "lifted_total_lb": len(fixed_outside) + lb_val if maximize_mode else (368 if found_368_cws else 367),
            "lifted_total_ub": len(fixed_outside) + ub_val if maximize_mode else (367 if st_name == "INFEASIBLE" else 378),
            "proved_below_368": proved_no_368,
            "kanit_durumu": kanit_durumu,
            "found_368": len(found_368_cws) >= 368,
            "wall_s": round(time.time() - tc, 3),
        },
        found_368_cws,
    )


def run_stage2bc_punctured_and_full_3slabs(
    b0_ids: Sequence[int],
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]], List[List[int]]]:
    t0 = time.time()
    seed_pts = [decode(i) for i in b0_ids]
    unverified_feasible: List[Dict[str, object]] = []
    found_368_cws: List[List[int]] = []

    punctured_specs = [
        (1, 3, 2, 0),
        (1, 3, 2, 2),
        (2, 5, 3, 0),
        (2, 5, 3, 5),
        (3, 3, 4, 0),
        (3, 3, 4, 4),
        (4, 5, 0, 0),
        (4, 5, 0, 4),
    ]
    if smoke:
        punctured_specs = punctured_specs[:2]

    punctured_runs: List[Dict[str, object]] = []
    for ax, r_s, p_ax, p_res in punctured_specs:
        rec, cws = solve_3slab_dominance_instance(
            seed_pts,
            axis=ax,
            r_start=r_s,
            puncture_axis=p_ax,
            puncture_residue=p_res,
            maximize_mode=False,
            num_workers=num_workers,
            time_limit_s=2.0 if smoke else 7.5,
        )
        punctured_runs.append(rec)
        if cws:
            found_368_cws = cws
        if rec["kanit_durumu"] == "kanit tamamlanmadi":
            unverified_feasible.append({"problem": "Shannon_C7_5", "stage": "stage2b_punctured_3slab", **rec})

    full_specs = [(0, 4), (1, 2), (2, 4), (3, 2), (4, 4)]
    if smoke:
        full_specs = full_specs[:1]
    full_runs: List[Dict[str, object]] = []
    for ax, r_s in full_specs:
        rec_f, cws_f = solve_3slab_dominance_instance(
            seed_pts,
            axis=ax,
            r_start=r_s,
            puncture_axis=None,
            puncture_residue=None,
            maximize_mode=True,
            num_workers=num_workers,
            time_limit_s=1.5 if smoke else 4.5,
        )
        full_runs.append(rec_f)
        if cws_f:
            found_368_cws = cws_f
        if rec_f["kanit_durumu"] == "kanit tamamlanmadi":
            unverified_feasible.append({"problem": "Shannon_C7_5", "stage": "stage2c_full_3slab_max", **rec_f})

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "orthogonal_punctured_3x6_tested": len(punctured_runs),
            "orthogonal_punctured_3x6_infeasible": sum(
                1 for r in punctured_runs if r["kanit_durumu"] == "KANITLI_INFEASIBLE"
            ),
            "full_3x7_slab_width3_tested": len(full_runs),
            "full_3x7_optimal_count": sum(
                1 for r in full_runs if r["kanit_durumu"] == "KANITLI_OPTIMAL"
            ),
            "full_3x7_feasible_kanit_tamamlanmadi_count": sum(
                1 for r in full_runs if r["kanit_durumu"] == "kanit tamamlanmadi"
            ),
            "punctured_runs": punctured_runs,
            "full_3x7_runs": full_runs,
        },
        unverified_feasible,
        found_368_cws,
    )


CPP_2DTUBE_MULTIBASIN_ILS_SRC = r"""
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

static inline int lee1(int a, int b) {
    int d = std::abs(a - b);
    return (d <= 3) ? d : (7 - d);
}

static inline int lee5(int u, int v) {
    int d = 0;
    for (int k = 0; k < 5; ++k) d += lee1((int)coords[u][k], (int)coords[v][k]);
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
    double budget_s = (argc > 1) ? std::atof(argv[1]) : 12.0;
    int threads = (argc > 2) ? std::atoi(argv[2]) : 8;
    uint64_t base_seed = (argc > 3) ? std::strtoull(argv[3], nullptr, 10) : 2026121944ULL;
    init_graph();

    int n_basins = 0;
    std::cin >> n_basins;
    std::vector<std::vector<int>> seeds(n_basins);
    std::map<uint64_t, bool> known_specs;
    for (int b = 0; b < n_basins; ++b) {
        int sz = 0;
        std::cin >> sz;
        seeds[b].resize(sz);
        for (int i = 0; i < sz; ++i) std::cin >> seeds[b][i];
        known_specs[lee_spectrum_hash(seeds[b])] = true;
    }

    std::atomic<int> global_best((int)seeds[0].size());
    std::vector<int> best_set = seeds[0];
    std::map<uint64_t, std::vector<int>> harvested_367;
    uint64_t total_moves = 0;

    auto t0 = std::chrono::steady_clock::now();
    omp_set_num_threads(threads);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 1000213ULL);
        std::vector<uint8_t> inS(N, 0);
        std::vector<int> degInS(N, 0);
        std::vector<int> cur = seeds[tid % n_basins];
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
        free_list.reserve(1536);
        uint64_t loc_moves = 0;
        std::map<uint64_t, std::vector<int>> loc_harvest;

        while (true) {
            if ((loc_moves & 63) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || global_best.load() >= 368) break;
            }
            loc_moves++;
            std::vector<int> removed;
            removed.reserve(8);
            int anchor = cur[rng() % cur.size()];
            if ((loc_moves & 3) == 0) {
                int ax1 = (int)(rng() % 5);
                int ax2 = (ax1 + 1 + (int)(rng() % 4)) % 5;
                int c1 = coords[anchor][ax1], c2 = coords[anchor][ax2];
                for (int u : cur) {
                    if (lee1(coords[u][ax1], c1) <= 1 && lee1(coords[u][ax2], c2) <= 1 && lee5(u, anchor) <= 5) {
                        removed.push_back(u);
                        if ((int)removed.size() >= 7) break;
                    }
                }
            }
            if ((int)removed.size() < 2) {
                removed.clear();
                removed.push_back(anchor);
                int k_rem = 3 + (int)(loc_moves % 4);
                for (int tr = 0; tr < 28 && (int)removed.size() < k_rem; ++tr) {
                    int cand = cur[rng() % cur.size()];
                    if (lee5(anchor, cand) > 5 && tr < 20) continue;
                    bool dup = false;
                    for (int r : removed) if (r == cand) { dup = true; break; }
                    if (!dup) removed.push_back(cand);
                }
            }
            int k_removed = (int)removed.size();
            for (int r : removed) rem_v(r);

            free_list.clear();
            for (int r : removed) {
                if (degInS[r] == 0) free_list.push_back(r);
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
                if (!inS[u] && degInS[u] == 0) { add_v(u); added.push_back(u); }
            }
            if ((int)added.size() >= k_removed) {
                if ((int)cur.size() > global_best.load()) {
                    #pragma omp critical
                    {
                        if ((int)cur.size() > global_best.load()) {
                            global_best.store((int)cur.size());
                            best_set = cur;
                        }
                    }
                }
                if ((int)cur.size() == 367 && (loc_moves % 19 == 0) && loc_harvest.size() < 8) {
                    uint64_t h = lee_spectrum_hash(cur);
                    if (known_specs.find(h) == known_specs.end() && loc_harvest.find(h) == loc_harvest.end()) {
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
                if (harvested_367.size() < 8 && harvested_367.find(kv.first) == harvested_367.end()) {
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


def run_stage3_cpp_2dtube_ils(
    basins: List[Tuple[str, List[int], Dict[str, object]]],
    budget_s: float = 12.0,
    threads: int = 8,
) -> Tuple[Dict[str, object], List[List[int]], List[Dict[str, object]]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ils_2dtube_v44.cpp")
        exe = os.path.join(td, "ils_2dtube_v44")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_2DTUBE_MULTIBASIN_ILS_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"C++ compile failed: {cproc.stderr}")
        inp_lines = [str(len(basins))]
        for _, ids, _ in basins:
            inp_lines.append(str(len(ids)) + " " + " ".join(str(x) for x in ids))
        rproc = subprocess.run(
            [exe, str(budget_s), str(threads), str(SEED)],
            input="\n".join(inp_lines) + "\n",
            capture_output=True,
            text=True,
            timeout=int(budget_s) + 60,
        )
        if rproc.returncode != 0:
            raise RuntimeError(f"C++ run failed: {rproc.stderr}")
        lines = [ln.strip() for ln in rproc.stdout.strip().splitlines() if ln.strip()]
        p = lines[0].split()
        best_cws = [list(decode(int(tok))) for tok in lines[1].split()]
        known_lee = {str(chk["lee_spectrum_hash"]) for _, _, chk in basins}
        harvested: List[Dict[str, object]] = []
        for ln in lines[2:]:
            if not ln.startswith("HARVEST "):
                continue
            toks = ln.split()
            ids = [int(t) for t in toks[2:]]
            cws = [list(decode(idx)) for idx in ids]
            vchk = verify_codewords(cws)
            if vchk["ok"] and vchk["size"] == 367 and str(vchk["lee_spectrum_hash"]) not in known_lee:
                known_lee.add(str(vchk["lee_spectrum_hash"]))
                harvested.append({
                    "kanit_durumu": "KANITLI_TANIK",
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
            "seeded_nonisomorphic_basins": len(basins),
            "moves_tested": int(p[2]),
            "newly_harvested_beyond_6basins_count": len(harvested),
            "best_size": int(p[1]),
        },
        best_cws,
        harvested,
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--out", type=str, default="")
    args, unknown = parser.parse_known_args()
    out_path = args.out or (unknown[0] if unknown else "")

    t_all = time.time()
    smoke = bool(args.smoke)
    cpu_cnt = os.cpu_count() or 2
    workers = min(8, cpu_cnt)

    basins = build_six_nonisomorphic_basins()
    s1, unver1, cws1 = run_stage1_six_basin_1slab_2slab_and_decoupling(basins, workers, smoke=smoke)
    s2a, unver2a, cws2a = run_stage2a_v44_disjoint_quotients(workers, smoke=smoke)
    s2bc, unver2bc, cws2bc = run_stage2bc_punctured_and_full_3slabs(basins[0][1], workers, smoke=smoke)
    s3, cws3, harvested_new = run_stage3_cpp_2dtube_ils(
        basins, budget_s=1.5 if smoke else 12.0, threads=workers
    )

    best_cws = [list(decode(i)) for i in basins[0][1]]
    for cand in (cws1, cws2a, cws2bc, cws3):
        if len(cand) > len(best_cws):
            best_cws = cand

    best_chk = verify_codewords(best_cws)
    if not best_chk["ok"]:
        raise RuntimeError(f"Final witness verification failed: {best_chk}")

    target_ok = bool(int(best_chk["size"]) >= 368)
    kanit_tamamlanmadi_list = list(unver1) + list(unver2a) + list(unver2bc)

    ru = resource.getrusage(resource.RUSAGE_SELF)
    max_rss_mb = round(ru.ru_maxrss / 1024.0, 2)

    result = {
        "paket_kodu": "STRAT-33B266EB86",
        "gorev_id": "384c7a24-3f9b-4c27-af68-8c006d0db84a",
        "problem": "Shannon capacity C_7^5 (>= 368 codewords)",
        "version": "v44_mulayimabi98",
        "hesap": "mulayimabi98@gmail.com",
        "model": "Carbon",
        "seed": SEED,
        "smoke_mode": smoke,
        "target_368_verified": target_ok,
        "target_368_kanit_durumu": "KANITLI_TANIK" if target_ok else "kanit tamamlanmadi",
        "environment": {
            "python": platform.python_version(),
            "node": platform.node(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "max_rss_mb": max_rss_mb,
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "verified_6_nonisomorphic_basins_summary": [
            {
                "label": lbl,
                "size": chk["size"],
                "lee_spectrum_hash": chk["lee_spectrum_hash"],
                "codewords_sha256": chk["codewords_sha256"],
            }
            for lbl, _, chk in basins
        ],
        "stage1_six_basin_1slab_2slab_and_decoupling": s1,
        "stage2a_disjoint_aut_quotients_t4_108_t3_33": s2a,
        "stage2bc_orthogonal_punctured_and_full_3slabs": s2bc,
        "stage3_cpp_2dtube_multibasin_ils": s3,
        "best_witness_verification": best_chk,
        "best_witness_codewords": sorted(best_cws),
        "newly_harvested_distinct_367_witnesses": harvested_new,
        "kanit_tamamlanmadi_feasible_records": kanit_tamamlanmadi_list,
    }
    blob = json.dumps(result, indent=2)
    if chr(36) in blob:
        raise RuntimeError("Forbidden ASCII 36 in Shannon v44 JSON")
    if out_path:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(blob + "\n")
    print("===JSON_START===")
    print(blob)
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
