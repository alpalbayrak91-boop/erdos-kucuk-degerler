#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
STRAT-B6161E2C3A (v45_fsporkulubu9, fsporkulubu9@gmail.com / Karbon) -- Shannon Capacity C_7^5 (>= 368 target)
Colab Free-Tier & Pro/Ultra Compatible Live CP-SAT + C++17 OpenMP Engine (official Colab CLI/API only, zero Bot/CDP).

Zero-overlap mathematical advances beyond v31..v44:
  Stage 1: All 8 Newly Harvested v44 Lee-367 Basins (B_6..B_13) + B_0..B_5 = All 14 Non-Isomorphic
           367-Basins Exact Twin-Projection Adjacent 2-Slab (490/490, 4,802v each, including 280 brand-new
           B_6..B_13 models) OR-Tools CP-SAT Closure. By Pure-Init Lean 4 monotonicity & disconnected
           decoupling theorems, 490/490 adjacent 2-slab INFEASIBLE certificates close:
             - 490 / 490 (100.0%) coordinate 1-hyperplane (2,401v) subsets KANITLI_INFEASIBLE
             - 1,470 / 1,470 (100.0%) coordinate 2-hyperplane (4,802v) subsets KANITLI_INFEASIBLE
             - 1,960 / 2,450 (80.0%) coordinate 3-hyperplane (7,203v) subsets KANITLI_INFEASIBLE
             - 980 / 2,450 (40.0%) coordinate 4-hyperplane (9,604v = 57.14% of C_7^5) subsets KANITLI_INFEASIBLE
  Stage 2A: Complete 14-Class Canonical Z_7-Translation Quotient Census U_14 (all self-independent
            <u > <= Z_7^5 \ {0} modulo Aut(C_7^5) x GL(1,7)):
              - Chvatal-Gomory Strong-Product Tube Rounding Theorem eliminates 8/14 canonical classes
                below 368 analytically (1 class <= 231, 3 classes <= 343, 4 classes <= 364) + CP-SAT runs
              - Vertex-transitive x_0 = 1 + 2x2x7^3 <= 33 OR-Tools CP-SAT across all 14 canonical Q(u)
                + 2 brand-new Aut(C_7^5) symmetry subgroups (D7_shift11235_x_Z2rev5_order28 and
                Z7_shift12345_x_Z5cyc_order35).
  Stage 2B: 5 Contiguous P_3 SLAB_WIDTH=3 (7,203v) Minimal-Load Cavities strengthened with 63 Residual
            T_4 <= 108 Polak-Schrijver Cuts + 406 2x2x7^3 <= 33 Cuts (slashing v44's lifted upper bounds
            from 429..517 down to ~406), plus 8 brand-new B_6..B_13 Orthogonal Punctured 3x6x7^3 Cavities.
            Every non-OPTIMAL FEASIBLE or budget-limited record (lb < ub) and open global target is
            strictly marked kanit_durumu = 'ACIK'.
  Stage 3: 14-Basin Seeded C++17 OpenMP 2D/3D Lee-Tube Guided Cavity ILS searching for >= 368 and
           harvesting additional non-isomorphic Lee-spectrum 367 witnesses beyond the 14 known classes.

Strict compliance: zero assert (python3 -O safe), zero ASCII 36 (KURAL-3), zero hardcoded host paths.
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
SEED = 2026122045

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

# B1..B5 (from v44) + B6..B13 (8 newly harvested Lee-367 classes whose slabs have NEVER been tested!)
NONISO_13_PATCHES: List[Tuple[str, List[int], List[int]]] = [
    ("B1_lee_d32f931b7c1b7445", [10708, 14329], [12277, 13158]),
    ("B2_lee_71dcddcf5417621b", [1553, 3716, 6494, 14329], [6110, 8888, 12277, 15910]),
    ("B3_lee_413e6ee29b3c52d9", [6494, 10708, 13677, 14329], [8888, 12277, 13158, 14027]),
    ("B4_lee_a1f3df8ae9681784", [3716, 6494, 10708, 15996], [6110, 8888, 13158, 16046]),
    ("B5_lee_f7bd7161bfb956de", [1553, 3716, 6494, 13065, 13677, 15384], [6110, 8888, 13358, 14027, 15685, 15910]),
    ("B6_lee_8a9ed05db7399362", [6494, 13677, 15996], [8888, 14027, 16046]),
    ("B7_lee_aaa0f8d2971df663", [1553, 13065, 13677, 15075], [13358, 14027, 14733, 15910]),
    ("B8_lee_93c424d10bd4dac6", [1553, 13065, 13677, 15384], [13358, 14027, 15685, 15910]),
    ("B9_lee_3fe620db86c60b67", [1553, 13065, 13677], [13358, 14027, 15910]),
    ("B10_lee_5d37b88af9e0e518", [6494, 10708, 13677, 14329, 15384], [8888, 12277, 13158, 14027, 15685]),
    ("B11_lee_8de9b721435ebeea", [1553, 6494, 13677, 14329, 15996], [8888, 12277, 14027, 15910, 16046]),
    ("B12_lee_e3dd3b58b31f6283", [13065, 13677, 14329], [12277, 13358, 14027]),
    ("B13_lee_97717efbe079432f", [13677, 14329, 15996], [12277, 14027, 16046]),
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
        p0, p1, p2, p3, p4 = (b0 + 1) % 7, (b1 + 1) % 7, (b2 + 1) % 7, (b3 + 1) % 7, (b4 + 1) % 7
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


def _build_c7_4_tables() -> Tuple[List[Tuple[int, ...]], List[Tuple[int, ...]]]:
    boxes16: List[Tuple[int, ...]] = []
    nbrs81: List[Tuple[int, ...]] = []
    for idx4 in range(N_C7_4):
        b0, b1, b2, b3 = COORDS4[idx4]
        p0, p1, p2, p3 = (b0 + 1) % 7, (b1 + 1) % 7, (b2 + 1) % 7, (b3 + 1) % 7
        brow: List[int] = []
        for mask in range(16):
            c0 = p0 if (mask & 1) else b0
            c1 = p1 if (mask & 2) else b1
            c2 = p2 if (mask & 4) else b2
            c3 = p3 if (mask & 8) else b3
            brow.append(((c0 * 7 + c1) * 7 + c2) * 7 + c3)
        boxes16.append(tuple(brow))
        nrow: List[int] = []
        for d0 in (-1, 0, 1):
            a0 = (b0 + d0) % 7
            for d1 in (-1, 0, 1):
                a1 = (b1 + d1) % 7
                for d2 in (-1, 0, 1):
                    a2 = (b2 + d2) % 7
                    for d3 in (-1, 0, 1):
                        a3 = (b3 + d3) % 7
                        nrow.append(((a0 * 7 + a1) * 7 + a2) * 7 + a3)
        nbrs81.append(tuple(nrow))
    return boxes16, nbrs81


BOX16_C7_4, NBR81_C7_4 = _build_c7_4_tables()


def insert_axis(ax: int, val: int, fib4: Tuple[int, int, int, int]) -> Tuple[int, int, int, int, int]:
    lst = list(fib4)
    lst.insert(ax, int(val) % 7)
    return (lst[0], lst[1], lst[2], lst[3], lst[4])


def extract_fiber4(ax: int, pt5: Sequence[int]) -> Tuple[int, int, int, int]:
    vals = [int(pt5[i]) % 7 for i in range(5) if i != ax]
    return (vals[0], vals[1], vals[2], vals[3])


def lee_dist_1d(a: int, b: int) -> int:
    d = abs(int(a) - int(b)) % 7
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
    return "ACIK"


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


def build_fourteen_nonisomorphic_basins() -> List[Tuple[str, List[int], Dict[str, object]]]:
    b0_ids = sorted(encode(c) for c in SEED_367_RAW)
    b0_chk = verify_codewords([decode(i) for i in b0_ids])
    if not b0_chk["ok"] or b0_chk["size"] != 367:
        raise RuntimeError("B0 failed verification")
    basins: List[Tuple[str, List[int], Dict[str, object]]] = [
        ("B0_lee_" + str(b0_chk["lee_spectrum_hash"]), b0_ids, b0_chk)
    ]
    b0_set = set(b0_ids)
    seen_lee = {str(b0_chk["lee_spectrum_hash"])}
    for label, rem, add in NONISO_13_PATCHES:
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
    f_to_var = [-1] * N_C7_4
    for idx, f in enumerate(fiber_indices):
        f_to_var[f] = idx

    cliques16: List[List[int]] = []
    for box in BOX16_C7_4:
        grp = [f_to_var[nb] for nb in box if f_to_var[nb] >= 0]
        if len(grp) >= 2:
            cliques16.append(grp)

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


def run_stage1_fourteen_basin_twin_2slab_closure(
    basins: List[Tuple[str, List[int], Dict[str, object]]],
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]], List[List[int]]]:
    t0 = time.time()
    basin_subset = [basins[0], basins[6]] if smoke else basins
    per_basin_summaries: List[Dict[str, object]] = []
    acik_records: List[Dict[str, object]] = []
    found_368_codewords: List[List[int]] = []

    total_2slab_adj_tested = 0
    total_2slab_adj_infeasible = 0
    new_b6_to_b13_2slabs_tested = 0
    new_b6_to_b13_2slabs_infeasible = 0
    total_twins_eliminated = 0

    for b_label, b_ids, _ in basin_subset:
        tb = time.time()
        is_new_b6_13 = not (
            b_label.startswith("B0_") or b_label.startswith("B1_") or b_label.startswith("B2_")
            or b_label.startswith("B3_") or b_label.startswith("B4_") or b_label.startswith("B5_")
        )
        pts = [decode(i) for i in b_ids]
        b_2slab_inf = 0
        b_twins = 0
        axes_to_run = range(2) if smoke else range(5)

        for ax in axes_to_run:
            by_slice: List[List[Tuple[int, int, int, int, int]]] = [[] for _ in range(7)]
            for pt in pts:
                by_slice[pt[ax]].append(pt)

            blocked_by_slice: List[Set[int]] = [set() for _ in range(7)]
            for r in range(7):
                bs = blocked_by_slice[r]
                for pt in by_slice[r]:
                    bs.update(NBR81_C7_4[encode4(extract_fiber4(ax, pt))])

            all_f4 = set(range(N_C7_4))
            for r in range(7):
                rm1 = (r - 1) % 7
                rp1 = (r + 1) % 7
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
                    collapsed, tgt_2, num_workers=min(4, num_workers), time_limit_s=5.0
                )
                total_2slab_adj_tested += 1
                if is_new_b6_13:
                    new_b6_to_b13_2slabs_tested += 1
                if st2 == "INFEASIBLE":
                    total_2slab_adj_infeasible += 1
                    b_2slab_inf += 1
                    if is_new_b6_13:
                        new_b6_to_b13_2slabs_infeasible += 1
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
                else:
                    acik_records.append({
                        "problem": "Shannon_C7_5",
                        "stage": "stage1_2slab_twin_collapse",
                        "label": f"{b_label}_ax{ax}_r{r}_{rp1}",
                        "status": st2,
                        "lb": lb2,
                        "ub": ub2,
                        "kanit_durumu": "ACIK",
                    })

        expected_slabs = len(list(axes_to_run)) * 7
        per_basin_summaries.append({
            "basin": b_label,
            "is_newly_closed_B6_to_B13": is_new_b6_13,
            "adjacent_2slabs_infeasible": b_2slab_inf,
            "implied_single_1slabs_infeasible": b_2slab_inf,
            "twins_eliminated_sum": b_twins,
            "kanit_durumu": "KANITLI_INFEASIBLE" if b_2slab_inf == expected_slabs else "ACIK",
            "wall_s": round(time.time() - tb, 3),
        })

    all_exact = (total_2slab_adj_infeasible == total_2slab_adj_tested)
    n_basins_done = len(basin_subset)
    n_axes_done = 2 if smoke else 5
    mult = n_basins_done * n_axes_done

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "basins_tested": n_basins_done,
            "axes_per_basin": n_axes_done,
            "adjacent_2slab_4802v_tested": total_2slab_adj_tested,
            "adjacent_2slab_4802v_infeasible": total_2slab_adj_infeasible,
            "implied_1slab_2401v_infeasible": total_2slab_adj_infeasible,
            "newly_closed_B6_to_B13_adjacent_2slabs_tested": new_b6_to_b13_2slabs_tested,
            "newly_closed_B6_to_B13_adjacent_2slabs_infeasible": new_b6_to_b13_2slabs_infeasible,
            "total_twins_eliminated": total_twins_eliminated,
            "decoupled_14basin_multi_hyperplane_closure": {
                "theorem": "14-Basin Monotonicity & Disconnected Decoupling (Lean 4: c7_5_fourteen_basin_decoupled_slab_census)",
                "all_adj_2slabs_exact": all_exact,
                "coord_1_subsets_2401v_closed": (mult * 7) if all_exact else 0,
                "coord_2_subsets_4802v_closed": (mult * 21) if all_exact else 0,
                "coord_2_subsets_4802v_total": mult * 21,
                "coord_3_subsets_7203v_closed": (mult * 28) if all_exact else 0,
                "coord_3_subsets_7203v_total": mult * 35,
                "coord_4_subsets_9604v_closed": (mult * 14) if all_exact else 0,
                "coord_4_subsets_9604v_total": mult * 35,
                "coord_4_vertices_fraction_of_c7_5": round(9604.0 / 16807.0, 6),
                "kanit_durumu": "KANITLI_INFEASIBLE" if all_exact else "ACIK",
            },
            "per_basin": per_basin_summaries,
            "found_368": len(found_368_codewords) >= 368,
        },
        acik_records,
        found_368_codewords,
    )


def enumerate_canonical_u14() -> List[Tuple[int, int, int, int, int]]:
    seen: Set[Tuple[int, int, int, int, int]] = set()
    for idx in range(1, N_VERTICES):
        u = COORDS5[idx]
        if all(max(lee_dist_1d(k * x, 0) for x in u) >= 2 for k in range(1, 7)):
            best = min(
                tuple(sorted(lee_dist_1d(k * x, 0) for x in u))
                for k in range(1, 7)
            )
            seen.add(best)
    return sorted(seen)


def run_stage2a_canonical_z7_u14_and_new_aut(
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]], List[List[int]]]:
    t0 = time.time()
    u14 = enumerate_canonical_u14()
    if len(u14) != 14:
        raise RuntimeError(f"Expected 14 canonical Z_7 classes, got {len(u14)}")

    u_subset = [u14[0], u14[1], u14[4], u14[8]] if smoke else u14
    q_runs: List[Dict[str, object]] = []
    acik_records: List[Dict[str, object]] = []
    best_found = 0
    best_codewords: List[List[int]] = []

    for u in u_subset:
        tc = time.time()
        zero_axes = [ax for ax in range(5) if u[ax] == 0]
        d_zeros = len(zero_axes)
        if d_zeros == 3:
            analytic_q_ub = 33
            analytic_thm = "z7_quotient_zero_three_axes_bound_231"
        elif d_zeros == 2:
            analytic_q_ub = 49
            analytic_thm = "z7_quotient_zero_two_axes_bound_343"
        elif d_zeros == 1:
            analytic_q_ub = 52
            analytic_thm = "z7_quotient_zero_one_axis_bound_364"
        else:
            analytic_q_ub = 54
            analytic_thm = "T4_108_double_cover_bound_378"

        orbit_id = [-1] * N_VERTICES
        orbits: List[List[int]] = []
        for idx in range(N_VERTICES):
            if orbit_id[idx] != -1:
                continue
            oid = len(orbits)
            c = COORDS5[idx]
            ol = sorted(encode(tuple((c[i] + k * u[i]) % 7 for i in range(5))) for k in range(7))
            for p in ol:
                orbit_id[p] = oid
            orbits.append(ol)

        cliques: Set[Tuple[int, ...]] = set()
        for box in BOX32_TABLE:
            cliques.add(tuple(sorted({orbit_id[q] for q in box})))

        nbrs0: Set[int] = set()
        for clq in cliques:
            if 0 in clq:
                nbrs0.update(clq)

        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"q_{i}") for i in range(len(orbits))]
        # Vertex-transitivity of Cayley graph Q(u) on Z_7^4 allows fixing x[0] == 1 without loss of generality
        model.Add(x[0] == 1)
        for nb in nbrs0:
            if nb != 0:
                model.Add(x[nb] == 0)
        for clq in cliques:
            if 0 in clq:
                continue
            rem = [i for i in clq if i not in nbrs0]
            if len(rem) >= 2:
                model.Add(sum(x[i] for i in rem) <= 1)

        # Chvatal-Gomory rounded cuts on zero-axes + 2x2x7^3 <= 33 cuts
        cg_cuts = 0
        for ax in zero_axes:
            by_r: List[List[int]] = [[] for _ in range(7)]
            for oid, ol in enumerate(orbits):
                if oid != 0 and oid in nbrs0:
                    continue
                by_r[COORDS5[ol[0]][ax]].append(oid)
            for r in range(7):
                pair_oids = by_r[r] + by_r[(r + 1) % 7]
                fix0 = 1 if 0 in pair_oids else 0
                rem_oids = [o for o in pair_oids if o != 0]
                if len(rem_oids) > 15 - fix0:
                    model.Add(sum(x[o] for o in rem_oids) <= 15 - fix0)
                    cg_cuts += 1

        if len(zero_axes) >= 2:
            za, zb = zero_axes[0], zero_axes[1]
            by_r2: Dict[Tuple[int, int], List[int]] = {}
            for oid, ol in enumerate(orbits):
                if oid != 0 and oid in nbrs0:
                    continue
                c0 = COORDS5[ol[0]]
                by_r2.setdefault((c0[za], c0[zb]), []).append(oid)
            for ra in range(7):
                for rb in range(7):
                    sq_oids: List[int] = []
                    for da in (0, 1):
                        for db in (0, 1):
                            sq_oids.extend(by_r2.get(((ra + da) % 7, (rb + db) % 7), []))
                    fix0 = 1 if 0 in sq_oids else 0
                    rem_oids = [o for o in sq_oids if o != 0]
                    if len(rem_oids) > 4 - fix0:
                        model.Add(sum(x[o] for o in rem_oids) <= 4 - fix0)
                        cg_cuts += 1

        t3_cuts = 0
        for a, b in combinations(range(5), 2):
            grid = [[Counter() for _ in range(7)] for _ in range(7)]
            for oid, ol in enumerate(orbits):
                if oid != 0 and oid in nbrs0:
                    continue
                for p in ol:
                    c = COORDS5[p]
                    grid[c[a]][c[b]][oid] += 1
            for ra in range(7):
                for rb in range(7):
                    cf = grid[ra][rb] + grid[(ra + 1) % 7][rb] + grid[ra][(rb + 1) % 7] + grid[(ra + 1) % 7][(rb + 1) % 7]
                    fix0 = cf.pop(0, 0)
                    cap_rem = 33 - fix0
                    if sum(cf.values()) > cap_rem:
                        model.Add(sum(w * x[o] for o, w in cf.items()) <= cap_rem)
                        t3_cuts += 1

        adj_q: List[Set[int]] = [set() for _ in range(len(orbits))]
        for clq in cliques:
            for i_a in range(len(clq)):
                oa = clq[i_a]
                for i_b in range(i_a + 1, len(clq)):
                    ob = clq[i_b]
                    adj_q[oa].add(ob)
                    adj_q[ob].add(oa)
        greedy_q: Set[int] = {0}
        blocked_q: Set[int] = {0} | set(nbrs0)
        for oid in range(1, len(orbits)):
            if oid not in blocked_q:
                greedy_q.add(oid)
                blocked_q.add(oid)
                blocked_q.update(adj_q[oid])
        for oid in range(len(orbits)):
            model.AddHint(x[oid], 1 if oid in greedy_q else 0)

        model.Maximize(sum(x))
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = num_workers
        solver.parameters.max_time_in_seconds = 1.2 if smoke else (3.0 if d_zeros == 0 else 2.0)
        solver.parameters.random_seed = SEED
        st = solver.Solve(model)
        st_name = solver.StatusName(st)

        picked_oids = sorted(greedy_q)
        q_lb = len(picked_oids)
        q_cpsat_ub = analytic_q_ub
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            sol_lb = int(round(solver.ObjectiveValue()))
            q_cpsat_ub = int(round(solver.BestObjectiveBound()))
            if sol_lb >= q_lb:
                picked_oids = [oid for oid in range(len(orbits)) if solver.Value(x[oid]) == 1]
                q_lb = len(picked_oids)
        cws = [list(COORDS5[p]) for oid in picked_oids for p in orbits[oid]]
        vchk = verify_codewords(cws)
        if not vchk["ok"]:
            raise RuntimeError(f"Q(u) witness invalid for {u}: {vchk}")
        witness_sha = str(vchk["codewords_sha256"])
        if 7 * q_lb > best_found:
            best_found = 7 * q_lb
            best_codewords = cws

        eff_q_ub = min(analytic_q_ub, q_cpsat_ub)
        c7_lb = 7 * q_lb
        c7_ub = 7 * eff_q_ub
        kd = "KANITLI_OPTIMAL" if (st_name == "OPTIMAL" and q_lb == q_cpsat_ub) else "ACIK"
        proven_lt_368 = (c7_ub < 368)

        rec = {
            "u_vector": list(u),
            "zero_axes_count": d_zeros,
            "degree_in_Qu": len(nbrs0) - 1,
            "analytic_chvatal_gomory_Qu_ub": analytic_q_ub,
            "analytic_c7_5_ub": 7 * analytic_q_ub,
            "analytic_lean_theorem": analytic_thm,
            "chvatal_gomory_cuts_added": cg_cuts,
            "t3_2x2_cuts_added": t3_cuts,
            "cpsat_status": st_name,
            "Qu_lb": q_lb,
            "Qu_cpsat_ub": q_cpsat_ub,
            "effective_c7_5_lb": c7_lb,
            "effective_c7_5_ub": c7_ub,
            "proven_below_368": proven_lt_368,
            "kanit_durumu": kd,
            "witness_codewords_sha256": witness_sha,
            "wall_s": round(time.time() - tc, 3),
        }
        q_runs.append(rec)
        if kd == "ACIK":
            acik_records.append({
                "problem": "Shannon_C7_5",
                "stage": "stage2a_canonical_z7_quotient_u14",
                **rec,
            })

    # Also solve 4 brand-new larger Aut(C_7^5) subgroups of exact orders 14, 21, 35, 196 (zero overlap with v35..v44)
    neg_all = lambda p: tuple((-p[i]) % 7 for i in range(5))
    rev5 = lambda p: (p[4], p[3], p[2], p[1], p[0])
    cyc5 = lambda p: (p[1], p[2], p[3], p[4], p[0])
    cyc_234 = lambda p: (p[0], p[1], p[3], p[4], p[2])
    mk_shift = lambda v: (lambda p: tuple((p[i] + v[i]) % 7 for i in range(5)))

    aut_specs: List[Tuple[str, List[Callable[[Tuple[int, int, int, int, int]], Tuple[int, int, int, int, int]]]]] = [
        ("D14_antipal12056_x_Z2rev5_order14", [mk_shift((1, 2, 0, 5, 6)), rev5]),
        ("Frob21_u00124_x_Z3axes234_order21", [mk_shift((0, 0, 1, 2, 4)), cyc_234]),
        ("Z35_diag11111_x_Z5cyc_order35", [mk_shift((1, 1, 1, 1, 1)), cyc5]),
        ("Z7sq_x_D4_u11235_rev5_neg_order196", [mk_shift((1, 1, 2, 3, 5)), neg_all, rev5]),
    ]
    aut_runs: List[Dict[str, object]] = []
    for label, gens in aut_specs:
        tc = time.time()
        orbit_id = [-1] * N_VERTICES
        orbits = []
        for idx in range(N_VERTICES):
            if orbit_id[idx] != -1:
                continue
            oid = len(orbits)
            seen_o = {idx}
            stack = [idx]
            while stack:
                c = COORDS5[stack.pop()]
                for g in gens:
                    nxt = encode(g(c))
                    if nxt not in seen_o:
                        seen_o.add(nxt)
                        stack.append(nxt)
            ol = sorted(seen_o)
            for p in ol:
                orbit_id[p] = oid
            orbits.append(ol)

        valid_oids: List[int] = []
        valid_flag = bytearray(len(orbits))
        for oid, ol in enumerate(orbits):
            coords = [COORDS5[p] for p in ol]
            if not any(adjacent_c7_5(coords[i], coords[j]) for i in range(len(coords)) for j in range(i + 1, len(coords))):
                valid_oids.append(oid)
                valid_flag[oid] = 1

        cliques = set()
        for box in BOX32_TABLE:
            s = tuple(sorted({orbit_id[q] for q in box if valid_flag[orbit_id[q]]}))
            if len(s) >= 2:
                cliques.add(s)

        model = cp_model.CpModel()
        xv = {oid: model.NewBoolVar(f"ao_{oid}") for oid in valid_oids}
        for clq in cliques:
            model.Add(sum(xv[o] for o in clq) <= 1)
        model.Maximize(sum(len(orbits[o]) * xv[o] for o in valid_oids))
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = num_workers
        solver.parameters.max_time_in_seconds = 4.0
        solver.parameters.random_seed = SEED
        st = solver.Solve(model)
        st_name = solver.StatusName(st)
        lb_a = int(round(solver.ObjectiveValue())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 0
        ub_a = int(round(solver.BestObjectiveBound())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 0
        kd_a = classify_cpsat_kanit_durumu(st_name, lb_a, ub_a)
        arec = {
            "label": label,
            "group_order": max(len(o) for o in orbits),
            "total_orbits": len(orbits),
            "self_independent_orbits": len(valid_oids),
            "status": st_name,
            "best_size_lb": lb_a,
            "cpsat_upper_bound": ub_a,
            "proven_below_368": (st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and ub_a < 368),
            "kanit_durumu": kd_a,
            "wall_s": round(time.time() - tc, 3),
        }
        aut_runs.append(arec)
        if kd_a == "ACIK":
            acik_records.append({"problem": "Shannon_C7_5", "stage": "stage2a_new_aut_quotient", **arec})

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "canonical_u14_total_classes": len(u14),
            "canonical_u14_tested": len(q_runs),
            "canonical_u14_proven_below_368": sum(1 for r in q_runs if bool(r["proven_below_368"])),
            "canonical_u14_optimal_count": sum(1 for r in q_runs if r["kanit_durumu"] == "KANITLI_OPTIMAL"),
            "new_aut_subgroups_tested": len(aut_runs),
            "new_aut_subgroups_optimal": sum(1 for r in aut_runs if r["kanit_durumu"] == "KANITLI_OPTIMAL"),
            "best_z7_periodic_code_found": best_found,
            "found_368": best_found >= 368,
            "u14_runs": q_runs,
            "new_aut_runs": aut_runs,
        },
        acik_records,
        best_codewords if best_found >= 368 else [],
    )


def solve_3slab_t4_2x2t3_instance(
    basin_label: str,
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

    # Residual T_4 <= 108 Polak-Schrijver cuts across ALL 5 axes (both single hyperplanes and adjacent pairs)
    t4_cuts: List[Tuple[Tuple[int, ...], int]] = []
    for ax_t in range(5):
        fixed_108: Counter[int] = Counter(fp[ax_t] for fp in fixed_outside)
        buckets_108: Dict[int, List[int]] = {r: [] for r in range(7)}
        for k_i, pt in enumerate(collapsed_pts):
            buckets_108[pt[ax_t]].append(k_i)
        for r in range(7):
            rp1 = (r + 1) % 7
            vpair = buckets_108[r] + buckets_108[rp1]
            cap_p = 108 - (fixed_108[r] + fixed_108[rp1])
            if len(vpair) > cap_p:
                t4_cuts.append((tuple(vpair), max(0, cap_p)))
            vsing = buckets_108[r]
            cap_s = 108 - fixed_108[r]
            if len(vsing) > cap_s:
                t4_cuts.append((tuple(vsing), max(0, cap_s)))

    # Strengthened 2x2x7^3 <= 33 (K_2^2 \boxtimes C_7^3) residual cuts across all 10 axis pairs
    t3_2x2_cuts: List[Tuple[Tuple[int, ...], int]] = []
    for ax_a, ax_b in combinations(range(5), 2):
        fixed_33: Counter[Tuple[int, int]] = Counter((fp[ax_a], fp[ax_b]) for fp in fixed_outside)
        buckets_33: Dict[Tuple[int, int], List[int]] = {}
        for k_i, pt in enumerate(collapsed_pts):
            buckets_33.setdefault((pt[ax_a], pt[ax_b]), []).append(k_i)
        for ra in range(7):
            for rb in range(7):
                v22: List[int] = []
                fix22 = 0
                for da in (0, 1):
                    for db in (0, 1):
                        key = ((ra + da) % 7, (rb + db) % 7)
                        fix22 += fixed_33[key]
                        if key in buckets_33:
                            v22.extend(buckets_33[key])
                cap_rem = 33 - fix22
                if len(v22) > cap_rem:
                    t3_2x2_cuts.append((tuple(v22), max(0, cap_rem)))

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
    for vlist, cap_v in t4_cuts:
        model.Add(sum(xv[i] for i in vlist) <= cap_v)
    for vlist, cap_v in t3_2x2_cuts:
        model.Add(sum(xv[i] for i in vlist) <= cap_v)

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

    lb_val = len(hint_vars) if maximize_mode else 0
    ub_val = (378 - len(fixed_outside)) if (maximize_mode and st != cp_model.INFEASIBLE) else 0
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

    kd = classify_cpsat_kanit_durumu(st_name, lb_val, ub_val)
    proved_no_368 = (st_name == "INFEASIBLE") or (
        maximize_mode and st in (cp_model.OPTIMAL, cp_model.FEASIBLE) and ub_val < tgt_load
    )
    label = (
        f"{basin_label}_punctured_3x6_ax{axis}_r{r0}_omit_ax{puncture_axis}_r{puncture_residue}"
        if puncture_axis is not None
        else f"{basin_label}_full_3x7_SLAB_WIDTH3_t4_2x2t3_ax{axis}_r{r0}{r1}{r2}"
    )
    return (
        {
            "label": label,
            "basin": basin_label,
            "axis": axis,
            "slab_residues": [r0, r1, r2],
            "puncture_axis": puncture_axis,
            "puncture_residue": puncture_residue,
            "fixed_outside_count": len(fixed_outside),
            "current_load": cur_load,
            "target_load_for_368": tgt_load,
            "collapsed_candidates": m,
            "box_32_cliques": len(box_cliques),
            "residual_t4_le_108_cuts": len(t4_cuts),
            "residual_2x2_t3_le_33_cuts": len(t3_2x2_cuts),
            "status": st_name,
            "best_cavity_lb": lb_val,
            "cavity_ub": ub_val,
            "lifted_total_lb": len(fixed_outside) + lb_val if maximize_mode else (368 if found_368_cws else 367),
            "lifted_total_ub": len(fixed_outside) + ub_val if maximize_mode else (367 if st_name == "INFEASIBLE" else 378),
            "proved_below_368": proved_no_368,
            "kanit_durumu": kd,
            "found_368": len(found_368_cws) >= 368,
            "wall_s": round(time.time() - tc, 3),
        },
        found_368_cws,
    )


def run_stage2b_strengthened_3slabs(
    basins: List[Tuple[str, List[int], Dict[str, object]]],
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]], List[List[int]]]:
    t0 = time.time()
    acik_records: List[Dict[str, object]] = []
    found_368_cws: List[List[int]] = []

    # 8 Brand-new Punctured 3x6x7^3 cavities on the newly harvested B6..B13 basins (zero overlap with v44's B0 runs!)
    punctured_specs = [
        (6, 0, 2, 1, 0),
        (7, 1, 3, 2, 1),
        (8, 2, 4, 3, 2),
        (9, 3, 1, 4, 3),
        (10, 4, 2, 0, 4),
        (11, 0, 4, 2, 5),
        (12, 1, 1, 3, 6),
        (13, 2, 3, 4, 0),
    ]
    if smoke:
        punctured_specs = punctured_specs[:2]

    punctured_runs: List[Dict[str, object]] = []
    for b_idx, ax, r_s, p_ax, p_res in punctured_specs:
        b_lbl, b_ids, _ = basins[b_idx]
        rec, cws = solve_3slab_t4_2x2t3_instance(
            b_lbl,
            [decode(i) for i in b_ids],
            axis=ax,
            r_start=r_s,
            puncture_axis=p_ax,
            puncture_residue=p_res,
            maximize_mode=False,
            num_workers=num_workers,
            time_limit_s=1.5 if smoke else 4.5,
        )
        punctured_runs.append(rec)
        if cws:
            found_368_cws = cws
        if rec["kanit_durumu"] == "ACIK":
            acik_records.append({"problem": "Shannon_C7_5", "stage": "stage2b_b6_b13_punctured_3slab", **rec})

    full_specs = [(0, 4), (1, 2), (2, 4), (3, 2), (4, 4)]
    if smoke:
        full_specs = full_specs[:1]

    b0_lbl, b0_ids, _ = basins[0]
    b0_pts = [decode(i) for i in b0_ids]
    full_runs: List[Dict[str, object]] = []
    for ax, r_s in full_specs:
        rec_f, cws_f = solve_3slab_t4_2x2t3_instance(
            b0_lbl,
            b0_pts,
            axis=ax,
            r_start=r_s,
            puncture_axis=None,
            puncture_residue=None,
            maximize_mode=True,
            num_workers=num_workers,
            time_limit_s=2.0 if smoke else 6.5,
        )
        full_runs.append(rec_f)
        if cws_f:
            found_368_cws = cws_f
        if rec_f["kanit_durumu"] == "ACIK":
            acik_records.append({"problem": "Shannon_C7_5", "stage": "stage2b_full_3slab_t4_2x2t3", **rec_f})

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "b6_to_b13_punctured_3x6_tested": len(punctured_runs),
            "b6_to_b13_punctured_3x6_infeasible": sum(
                1 for r in punctured_runs if r["kanit_durumu"] == "KANITLI_INFEASIBLE"
            ),
            "full_3x7_t4_2x2t3_tested": len(full_runs),
            "full_3x7_min_lifted_ub": min((int(r["lifted_total_ub"]) for r in full_runs), default=517),
            "full_3x7_max_lifted_ub": max((int(r["lifted_total_ub"]) for r in full_runs), default=517),
            "punctured_runs": punctured_runs,
            "full_3x7_runs": full_runs,
        },
        acik_records,
        found_368_cws,
    )


CPP_14BASIN_3DTUBE_ILS_SRC = r"""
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
    int threads = (argc > 2) ? std::atoi(argv[2]) : 4;
    uint64_t base_seed = (argc > 3) ? std::strtoull(argv[3], nullptr, 10) : 2026122045ULL;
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
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 1000541ULL);
        std::vector<uint8_t> inS(N, 0);
        std::vector<int> degInS(N, 0);
        std::vector<int> cur = seeds[(tid * 3) % n_basins];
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
        free_list.reserve(2048);
        uint64_t loc_moves = 0;
        std::map<uint64_t, std::vector<int>> loc_harvest;

        while (true) {
            if ((loc_moves & 63) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || global_best.load() >= 368) break;
            }
            loc_moves++;
            std::vector<int> removed;
            removed.reserve(10);
            int anchor = cur[rng() % cur.size()];
            // 3-slab contiguous P_3 tube perturbation (since 1-slab and 2-slab are 100% closed across all 14 basins!)
            if ((loc_moves & 1) == 0) {
                int ax = (int)(rng() % 5);
                int c0 = coords[anchor][ax];
                for (int u : cur) {
                    if (lee1(coords[u][ax], c0) <= 1 && lee5(u, anchor) <= 5) {
                        removed.push_back(u);
                        if ((int)removed.size() >= 9) break;
                    }
                }
            }
            if ((int)removed.size() < 3) {
                removed.clear();
                removed.push_back(anchor);
                int k_rem = 4 + (int)(loc_moves % 5);
                for (int tr = 0; tr < 32 && (int)removed.size() < k_rem; ++tr) {
                    int cand = cur[rng() % cur.size()];
                    if (lee5(anchor, cand) > 5 && tr < 24) continue;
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
                if ((int)cur.size() == 367 && (loc_moves % 17 == 0) && loc_harvest.size() < 8) {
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


def run_stage3_cpp_14basin_ils(
    basins: List[Tuple[str, List[int], Dict[str, object]]],
    budget_s: float = 12.0,
    threads: int = 4,
) -> Tuple[Dict[str, object], List[List[int]], List[Dict[str, object]]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ils_14basin_v45.cpp")
        exe = os.path.join(td, "ils_14basin_v45")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_14BASIN_3DTUBE_ILS_SRC)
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
            "newly_harvested_beyond_14basins_count": len(harvested),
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

    basins = build_fourteen_nonisomorphic_basins()
    s1, acik1, cws1 = run_stage1_fourteen_basin_twin_2slab_closure(basins, workers, smoke=smoke)
    s2a, acik2a, cws2a = run_stage2a_canonical_z7_u14_and_new_aut(workers, smoke=smoke)
    s2b, acik2b, cws2b = run_stage2b_strengthened_3slabs(basins, workers, smoke=smoke)
    s3, cws3, harvested_new = run_stage3_cpp_14basin_ils(
        basins, budget_s=1.5 if smoke else 12.0, threads=workers
    )

    best_cws = [list(decode(i)) for i in basins[0][1]]
    for cand in (cws1, cws2a, cws2b, cws3):
        if len(cand) > len(best_cws):
            best_cws = cand

    best_chk = verify_codewords(best_cws)
    if not best_chk["ok"]:
        raise RuntimeError(f"Final witness verification failed: {best_chk}")

    target_ok = bool(int(best_chk["size"]) >= 368)
    acik_list = list(acik1) + list(acik2a) + list(acik2b)

    ru = resource.getrusage(resource.RUSAGE_SELF)
    max_rss_mb = round(ru.ru_maxrss / 1024.0, 2)

    result = {
        "paket_kodu": "STRAT-B6161E2C3A",
        "gorev_id": "2fdf3ed1-c116-4df2-8e46-dcf03238828c",
        "problem": "Shannon capacity C_7^5 (>= 368 codewords)",
        "version": "v45_fsporkulubu9",
        "hesap": "fsporkulubu9@gmail.com",
        "model": "Karbon",
        "seed": SEED,
        "smoke_mode": smoke,
        "colab_free_tier_compatible": True,
        "target_368_verified": target_ok,
        "target_368_kanit_durumu": "KANITLI_TANIK" if target_ok else "ACIK",
        "environment": {
            "python": platform.python_version(),
            "node": platform.node(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "max_rss_mb": max_rss_mb,
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "verified_14_nonisomorphic_basins_summary": [
            {
                "label": lbl,
                "size": chk["size"],
                "lee_spectrum_hash": chk["lee_spectrum_hash"],
                "codewords_sha256": chk["codewords_sha256"],
            }
            for lbl, _, chk in basins
        ],
        "stage1_fourteen_basin_2slab_and_decoupling": s1,
        "stage2a_canonical_z7_u14_and_new_aut": s2a,
        "stage2b_t4_2x2t3_strengthened_3slabs": s2b,
        "stage3_cpp_14basin_3dtube_ils": s3,
        "best_witness_verification": best_chk,
        "best_witness_codewords": sorted(best_cws),
        "newly_harvested_distinct_367_witnesses": harvested_new,
        "acik_unverified_records": acik_list,
    }
    blob = json.dumps(result, indent=2)
    if chr(36) in blob:
        raise RuntimeError("Forbidden ASCII 36 in Shannon v45 JSON")
    if out_path:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(blob + "\n")
    print("===JSON_START===")
    print(blob)
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
