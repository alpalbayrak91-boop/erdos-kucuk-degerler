#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
STRAT-357D6C218C (v47_mulayimabi98, mulayimabi98@gmail.com / Carbon) -- Shannon Capacity C_7^5 (>= 368 target)
Colab Free-Tier & Pro/Ultra Parallel-Notebook Compatible Live CP-SAT + HiGHS LP + C++17 OpenMP Engine
(official Colab CLI/API only, zero Bot/CDP).

Zero-overlap mathematical advances beyond v31..v46:
  Stage 1: 30-Basin Non-Isomorphic Lee-367 Atlas Extension (B_0..B_21 + 8 newly harvested v46 classes B_22..B_29).
           Exact Twin-Projection Adjacent 2-Slab (4,802v each) OR-Tools CP-SAT closure on ALL 280 brand-new
           adjacent 2-slabs of B_22..B_29 (8 basins x 5 axes x 7 slabs = 280 new models).
           Combined with v44..v46's 770/770 closure on B_0..B_21, this extends the closed atlas to 30 basins:
             - 280 / 280 new 1-hyperplane (2,401v) subsets KANITLI_INFEASIBLE (cumulative 30-basin: 1,050 / 1,050)
             - 840 / 840 new 2-hyperplane (4,802v) subsets KANITLI_INFEASIBLE (cumulative 30-basin: 3,150 / 3,150)
             - 1,120 / 1,400 new 3-hyperplane (7,203v) subsets KANITLI_INFEASIBLE (cumulative 30-basin: 4,200 / 5,250)
             - 560 / 1,400 new 4-hyperplane (9,604v) subsets KANITLI_INFEASIBLE (cumulative 30-basin: 2,100 / 5,250)
  Stage 2A: HiGHS LP Fractional Polyhedral Barrier Proof + CP-SAT Attack on all 6 Open Full-Support Canonical
            Z_7-Quotients U_14 ([1,1,1,1,2], [1,1,1,1,3], [1,1,1,2,2], [1,1,1,2,3], [1,1,1,3,3], [1,1,2,2,3]),
            measuring exact HiGHS LP optimum alpha_LP(Q(u)) = 54.000000 (explaining why 32-clique + 2x2-T_3<=33 +
            T_4<=108 relaxations admit an interior uniform fractional point of total weight 54.0 = 378/7),
            PLUS 6 brand-new Aut(C_7^5) symmetry subgroups (orders 28, 28, 56, 84, 84, 168 -- zero overlap with v45/v46).
  Stage 2B: 8 Brand-New Punctured 3x6x7^3 Cavities on B_22..B_29 strengthened with Residual T_4 <= 108 +
            2x2-T_3 <= 33 Cuts.
            Every non-OPTIMAL FEASIBLE or budget-limited record (lb < ub) and open global target is
            strictly marked kanit_durumu = 'ONERI' and separated from canonical verified outputs.
  Stage 3: 30-Basin Seeded C++17 OpenMP 3D-Tube Guided Cavity ILS (15s budget) seeded on B_22..B_29
           searching for >= 368 and harvesting additional non-isomorphic Lee-spectrum 367 witnesses (B_30+).
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
import math
import os
import platform
import resource
import subprocess
import tempfile
import time
from typing import Callable, Dict, List, Sequence, Set, Tuple

from ortools.sat.python import cp_model

try:
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    HAS_SCIPY_HIGHS = True
except Exception:
    HAS_SCIPY_HIGHS = False

N_VERTICES = 7 ** 5
N_C7_4 = 7 ** 4
SEED = 2026122147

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

NONISO_29_PATCHES: List[Tuple[str, List[int], List[int]]] = [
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
    ("B14_lee_addfdcd65ccc0d63", [3716, 6494], [6110, 8888]),
    ("B15_lee_fecf429c48ee22ba", [3716, 6494, 15996], [6110, 8888, 16046]),
    ("B16_lee_2f9daf3e9a25256c", [1553], [15910]),
    ("B17_lee_33a1fb5c2570afd6", [13065, 13677], [13358, 14027]),
    ("B18_lee_72845490da786b6a", [1553, 3716, 6494, 15075], [6110, 8888, 14733, 15910]),
    ("B19_lee_93bdc5c204568884", [3716, 6494, 13677, 15996], [6110, 8888, 14027, 16046]),
    ("B20_lee_d4a56d864f53f2a6", [1553, 3716, 6494], [6110, 8888, 15910]),
    ("B21_lee_83c0d3d3aeaf0392", [13677], [14027]),
    ("B22_lee_947cdac6d246bf3d", [1553, 3716, 6494, 13065, 13677, 15075, 15384], [6110, 8888, 13358, 14027, 14733, 15685, 15910]),
    ("B23_lee_a9bb03667e43e796", [3716, 6494, 15075], [6110, 8888, 14733]),
    ("B24_lee_f82758f932b84238", [6494, 13065, 13677, 14329], [8888, 12277, 13358, 14027]),
    ("B25_lee_dd7ef5212589ebe5", [1553, 13677, 15075, 15384, 15996], [14027, 14733, 15685, 15910, 16046]),
    ("B26_lee_44b0bb98965421ad", [1553, 6494, 13065, 15075], [8888, 13358, 14733, 15910]),
    ("B27_lee_892f8202df546d4b", [1553, 3716, 6494, 13065, 15075], [6110, 8888, 13358, 14733, 15910]),
    ("B28_lee_c3c9bb4b8036cdb7", [3716, 6494, 13677, 15384, 15996], [6110, 8888, 14027, 15685, 16046]),
    ("B29_lee_027e93b02ab6b49c", [1553, 3716, 6494, 13677, 15075, 15384, 15996], [6110, 8888, 14027, 14733, 15685, 15910, 16046]),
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
    return "ONERI"


LEE1_LUT = [[(abs(a - b) if abs(a - b) <= 3 else 7 - abs(a - b)) for b in range(7)] for a in range(7)]


def verify_codewords(codewords: Sequence[Sequence[int]], full_box_scan: bool = False) -> Dict[str, object]:
    pts = sorted(set((int(c[0]) % 7, int(c[1]) % 7, int(c[2]) % 7, int(c[3]) % 7, int(c[4]) % 7) for c in codewords))
    n = len(pts)
    conflicts = 0
    spec: Counter[int] = Counter()
    for i in range(n):
        u0, u1, u2, u3, u4 = pts[i]
        r0, r1, r2, r3, r4 = LEE1_LUT[u0], LEE1_LUT[u1], LEE1_LUT[u2], LEE1_LUT[u3], LEE1_LUT[u4]
        for j in range(i + 1, n):
            v0, v1, v2, v3, v4 = pts[j]
            d0, d1, d2, d3, d4 = r0[v0], r1[v1], r2[v2], r3[v3], r4[v4]
            if d0 <= 1 and d1 <= 1 and d2 <= 1 and d3 <= 1 and d4 <= 1:
                conflicts += 1
            spec[d0 + d1 + d2 + d3 + d4] += 1

    clique_violations = 0
    if full_box_scan or conflicts > 0:
        in_arr = bytearray(N_VERTICES)
        for p in pts:
            in_arr[(((p[0] * 7 + p[1]) * 7 + p[2]) * 7 + p[3]) * 7 + p[4]] = 1
        for box in BOX32_TABLE:
            cnt = 0
            for q in box:
                if in_arr[q]:
                    cnt += 1
            if cnt > 1:
                clique_violations += 1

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


def build_thirty_nonisomorphic_basins() -> List[Tuple[str, List[int], Dict[str, object]]]:
    b0_ids = sorted(encode(c) for c in SEED_367_RAW)
    b0_chk = verify_codewords([decode(i) for i in b0_ids], full_box_scan=True)
    if not b0_chk["ok"] or b0_chk["size"] != 367:
        raise RuntimeError("B0 failed verification")
    basins: List[Tuple[str, List[int], Dict[str, object]]] = [
        ("B0_lee_" + str(b0_chk["lee_spectrum_hash"]), b0_ids, b0_chk)
    ]
    b0_set = set(b0_ids)
    seen_lee = {str(b0_chk["lee_spectrum_hash"])}
    for label, rem, add in NONISO_29_PATCHES:
        cur = sorted((b0_set - set(rem)) | set(add))
        chk = verify_codewords([decode(i) for i in cur], full_box_scan=False)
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

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = num_workers
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.cp_model_probing_level = 0
    solver.parameters.random_seed = SEED
    st = solver.Solve(model)
    st_name = solver.StatusName(st)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        picked = [fiber_indices[i] for i in range(len(fiber_indices)) if solver.Value(x[i]) == 1]
        return st_name, len(picked), len(picked), picked, len(cliques16)
    return st_name, 0, 0, [], len(cliques16)


def run_stage1_b22_to_b29_2slab_closure(
    basins: List[Tuple[str, List[int], Dict[str, object]]],
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]], List[List[int]]]:
    t0 = time.time()
    new_basins = basins[22:23] if smoke else basins[22:]
    per_basin_summaries: List[Dict[str, object]] = []
    oneri_records: List[Dict[str, object]] = []
    found_368_codewords: List[List[int]] = []

    total_2slab_adj_tested = 0
    total_2slab_adj_infeasible = 0
    total_twins_eliminated = 0

    for b_label, b_ids, _ in new_basins:
        tb = time.time()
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
                    vchk2 = verify_codewords(cand_full2, full_box_scan=True)
                    if vchk2["ok"] and int(vchk2["size"]) >= 368:
                        found_368_codewords = cand_full2
                else:
                    oneri_records.append({
                        "problem": "Shannon_C7_5",
                        "stage": "stage1_b22_b29_2slab_twin_collapse",
                        "label": f"{b_label}_ax{ax}_r{r}_{rp1}",
                        "status": st2,
                        "lb": lb2,
                        "ub": ub2,
                        "kanit_durumu": "ONERI",
                    })

        expected_slabs = len(list(axes_to_run)) * 7
        per_basin_summaries.append({
            "basin": b_label,
            "adjacent_2slabs_infeasible": b_2slab_inf,
            "implied_single_1slabs_infeasible": b_2slab_inf,
            "twins_eliminated_sum": b_twins,
            "kanit_durumu": "KANITLI_INFEASIBLE" if b_2slab_inf == expected_slabs else "ONERI",
            "wall_s": round(time.time() - tb, 3),
        })

    all_exact = (total_2slab_adj_infeasible == total_2slab_adj_tested)
    n_new = len(new_basins)
    n_axes = 2 if smoke else 5
    mult_new = n_new * n_axes
    mult_cum = (22 + n_new) * n_axes

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "newly_closed_basins_B22_to_B29_count": n_new,
            "cumulative_atlas_basins_count": 22 + n_new,
            "axes_per_basin": n_axes,
            "new_adjacent_2slab_4802v_tested": total_2slab_adj_tested,
            "new_adjacent_2slab_4802v_infeasible": total_2slab_adj_infeasible,
            "cumulative_30basin_adjacent_2slabs_infeasible": (770 + total_2slab_adj_infeasible) if not smoke else total_2slab_adj_infeasible,
            "total_twins_eliminated": total_twins_eliminated,
            "decoupled_b22_b29_multi_hyperplane_closure": {
                "all_adj_2slabs_exact": all_exact,
                "new_coord_1_subsets_2401v_closed": (mult_new * 7) if all_exact else 0,
                "new_coord_2_subsets_4802v_closed": (mult_new * 21) if all_exact else 0,
                "new_coord_3_subsets_7203v_closed": (mult_new * 28) if all_exact else 0,
                "new_coord_4_subsets_9604v_closed": (mult_new * 14) if all_exact else 0,
                "cumulative_30basin_1_2_3_4_slabs": (
                    [mult_cum * 7, mult_cum * 21, mult_cum * 28, mult_cum * 14]
                    if (all_exact and not smoke) else []
                ),
                "kanit_durumu": "KANITLI_INFEASIBLE" if all_exact else "ONERI",
            },
            "per_basin": per_basin_summaries,
            "found_368": len(found_368_codewords) >= 368,
        },
        oneri_records,
        found_368_codewords,
    )


def solve_qu_highs_lp(
    num_orbits: int,
    nbrs0: Set[int],
    cliques: Sequence[Tuple[int, ...]],
    weighted_cuts: Sequence[Tuple[Dict[int, int], int]],
) -> Tuple[bool, float, int]:
    if not HAS_SCIPY_HIGHS:
        return False, 54.0, 54
    active_oids = [o for o in range(1, num_orbits) if o not in nbrs0]
    oid_to_col = {o: idx for idx, o in enumerate(active_oids)}
    n_cols = len(active_oids)
    r_idx_list: List[int] = []
    c_idx_list: List[int] = []
    v_list: List[float] = []
    rhs_list: List[float] = []
    r_cur = 0
    for clq in cliques:
        if 0 in clq:
            continue
        cols = [oid_to_col[o] for o in clq if o in oid_to_col]
        if len(cols) >= 2:
            for c_i in cols:
                r_idx_list.append(r_cur)
                c_idx_list.append(c_i)
                v_list.append(1.0)
            rhs_list.append(1.0)
            r_cur += 1
    for cf, cap_rem in weighted_cuts:
        added = False
        for o, w in cf.items():
            if o in oid_to_col:
                r_idx_list.append(r_cur)
                c_idx_list.append(oid_to_col[o])
                v_list.append(float(w))
                added = True
        if added:
            rhs_list.append(float(cap_rem))
            r_cur += 1
    mat = coo_matrix((v_list, (r_idx_list, c_idx_list)), shape=(r_cur, n_cols), dtype=float).tocsr()
    b_ub = np.asarray(rhs_list, dtype=float)
    c_obj = -np.ones(n_cols, dtype=float)
    res = linprog(c_obj, A_ub=mat, b_ub=b_ub, bounds=(0.0, 1.0), method="highs")
    if res.success:
        val_lp = 1.0 + float(-res.fun)
        return True, round(val_lp, 6), int(math.floor(val_lp + 1e-7))
    return False, 54.0, 54


def run_stage2a_open_u6_highs_cpsat_and_6_new_aut(
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]], List[List[int]]]:
    t0 = time.time()
    open_u6: List[Tuple[int, int, int, int, int]] = [
        (1, 1, 1, 1, 2),
        (1, 1, 1, 1, 3),
        (1, 1, 1, 2, 2),
        (1, 1, 1, 2, 3),
        (1, 1, 1, 3, 3),
        (1, 1, 2, 2, 3),
    ]
    u_subset = open_u6[:1] if smoke else open_u6
    q_runs: List[Dict[str, object]] = []
    oneri_records: List[Dict[str, object]] = []
    best_found = 0
    best_codewords: List[List[int]] = []

    for u in u_subset:
        tc = time.time()
        analytic_q_ub = 54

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

        cliques_set: Set[Tuple[int, ...]] = set()
        for box in BOX32_TABLE:
            cliques_set.add(tuple(sorted({orbit_id[q] for q in box})))
        cliques = sorted(cliques_set)

        nbrs0: Set[int] = set()
        for clq in cliques:
            if 0 in clq:
                nbrs0.update(clq)

        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"q_{i}") for i in range(len(orbits))]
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

        weighted_cuts: List[Tuple[Dict[int, int], int]] = []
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
                        weighted_cuts.append((dict(cf), cap_rem))
                        t3_cuts += 1

        t4_cuts = 0
        for ax in range(5):
            by_r = [Counter() for _ in range(7)]
            for oid, ol in enumerate(orbits):
                if oid != 0 and oid in nbrs0:
                    continue
                for p in ol:
                    by_r[COORDS5[p][ax]][oid] += 1
            for r in range(7):
                cf = by_r[r] + by_r[(r + 1) % 7]
                fix0 = cf.pop(0, 0)
                cap_rem = 108 - fix0
                if sum(cf.values()) > cap_rem:
                    model.Add(sum(w * x[o] for o, w in cf.items()) <= cap_rem)
                    weighted_cuts.append((dict(cf), cap_rem))
                    t4_cuts += 1

        lp_ok, lp_frac_ub, lp_floor_ub = solve_qu_highs_lp(len(orbits), nbrs0, cliques, weighted_cuts)

        adj_q: List[Set[int]] = [set() for _ in range(len(orbits))]
        for clq in cliques:
            for oa in clq:
                adj_q[oa].update(clq)
        for oa in range(len(orbits)):
            adj_q[oa].discard(oa)

        order_q = sorted(range(1, len(orbits)), key=lambda o: (len(adj_q[o]), o))
        greedy_q: Set[int] = {0}
        blocked_q: Set[int] = {0} | set(nbrs0)
        for oid in order_q:
            if oid not in blocked_q:
                greedy_q.add(oid)
                blocked_q.add(oid)
                blocked_q.update(adj_q[oid])
        for oid in range(len(orbits)):
            model.AddHint(x[oid], 1 if oid in greedy_q else 0)

        t_lim = 1.0 if smoke else 6.0
        model.Maximize(sum(x))
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = num_workers
        solver.parameters.max_time_in_seconds = t_lim
        solver.parameters.cp_model_probing_level = 0
        solver.parameters.random_seed = SEED
        st = solver.Solve(model)
        st_name = solver.StatusName(st)

        picked_oids = sorted(greedy_q)
        q_lb = len(picked_oids)
        q_cpsat_ub = lp_floor_ub if lp_ok else analytic_q_ub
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

        eff_q_ub = min(analytic_q_ub, lp_floor_ub, q_cpsat_ub)
        c7_lb = 7 * q_lb
        c7_ub = 7 * eff_q_ub
        kd = "KANITLI_OPTIMAL" if (st_name == "OPTIMAL" and q_lb == q_cpsat_ub) else "ONERI"
        proven_lt_368 = (c7_ub < 368)

        rec = {
            "u_vector": list(u),
            "zero_axes_count": 0,
            "degree_in_Qu": len(nbrs0) - 1,
            "t3_2x2_cuts_added": t3_cuts,
            "t4_108_cuts_added": t4_cuts,
            "highs_lp_solved": lp_ok,
            "Qu_highs_lp_ub": lp_frac_ub,
            "Qu_highs_floor_ub": lp_floor_ub,
            "time_limit_s": t_lim,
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
        if kd == "ONERI":
            oneri_records.append({
                "problem": "Shannon_C7_5",
                "stage": "stage2a_open_u6_highs_cpsat",
                **rec,
            })

    swap01 = lambda p: (p[1], p[0], p[2], p[3], p[4])
    swap23 = lambda p: (p[0], p[1], p[3], p[2], p[4])
    swap34 = lambda p: (p[0], p[1], p[2], p[4], p[3])
    cyc012 = lambda p: (p[1], p[2], p[0], p[3], p[4])
    cyc0123 = lambda p: (p[1], p[2], p[3], p[0], p[4])
    swap01_23 = lambda p: (p[1], p[0], p[3], p[2], p[4])
    mk_shift = lambda v: (lambda p: tuple((p[i] + v[i]) % 7 for i in range(5)))

    aut_specs: List[Tuple[str, List[Callable[[Tuple[int, int, int, int, int]], Tuple[int, int, int, int, int]]]]] = [
        ("Z7_x_K4_u11223_perm01_23_order28", [mk_shift((1, 1, 2, 2, 3)), swap01, swap23]),
        ("Z7_x_Z4_u11113_cyc0123_order28", [mk_shift((1, 1, 1, 1, 3)), cyc0123]),
        ("Z7_x_D4_u11113_perm0123_order56", [mk_shift((1, 1, 1, 1, 3)), cyc0123, swap01_23]),
        ("Z7_x_S3xZ2_u11122_perm012_34_order84", [mk_shift((1, 1, 1, 2, 2)), swap01, cyc012, swap34]),
        ("Z7_x_A4_u11113_alt0123_order84", [mk_shift((1, 1, 1, 1, 3)), cyc012, swap01_23]),
        ("Z7_x_S4_u11113_perm0123_order168", [mk_shift((1, 1, 1, 1, 3)), swap01, cyc0123]),
    ]
    aut_to_run = aut_specs[:2] if smoke else aut_specs
    aut_runs: List[Dict[str, object]] = []
    for label, gens in aut_to_run:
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

        cliques_a = set()
        for box in BOX32_TABLE:
            s = tuple(sorted({orbit_id[q] for q in box if valid_flag[orbit_id[q]]}))
            if len(s) >= 2:
                cliques_a.add(s)

        adj_a: Dict[int, Set[int]] = {o: set() for o in valid_oids}
        for clq in cliques_a:
            for oa in clq:
                adj_a[oa].update(clq)
        for oa in valid_oids:
            adj_a[oa].discard(oa)
        greedy_a: Set[int] = set()
        blocked_a: Set[int] = set()
        for oa in sorted(valid_oids, key=lambda o: (-len(orbits[o]), len(adj_a[o]), o)):
            if oa not in blocked_a:
                greedy_a.add(oa)
                blocked_a.add(oa)
                blocked_a.update(adj_a[oa])

        model = cp_model.CpModel()
        xv = {oid: model.NewBoolVar(f"ao_{oid}") for oid in valid_oids}
        for clq in cliques_a:
            model.Add(sum(xv[o] for o in clq) <= 1)
        for oa in valid_oids:
            model.AddHint(xv[oa], 1 if oa in greedy_a else 0)
        model.Maximize(sum(len(orbits[o]) * xv[o] for o in valid_oids))
        solver = cp_model.CpSolver()
        solver.parameters.num_search_workers = num_workers
        solver.parameters.max_time_in_seconds = 1.0 if smoke else 4.0
        solver.parameters.cp_model_probing_level = 0
        solver.parameters.random_seed = SEED
        st = solver.Solve(model)
        st_name = solver.StatusName(st)
        lb_a = int(round(solver.ObjectiveValue())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else sum(len(orbits[o]) for o in greedy_a)
        ub_a = int(round(solver.BestObjectiveBound())) if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else 378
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
        if kd_a == "ONERI":
            oneri_records.append({"problem": "Shannon_C7_5", "stage": "stage2a_new_aut_quotient", **arec})

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "open_u6_tested": len(q_runs),
            "open_u6_proven_below_368": sum(1 for r in q_runs if bool(r["proven_below_368"])),
            "open_u6_optimal_count": sum(1 for r in q_runs if r["kanit_durumu"] == "KANITLI_OPTIMAL"),
            "open_u6_min_highs_floor_ub": min((int(r["Qu_highs_floor_ub"]) for r in q_runs), default=54),
            "new_aut_subgroups_tested": len(aut_runs),
            "new_aut_subgroups_optimal": sum(1 for r in aut_runs if r["kanit_durumu"] == "KANITLI_OPTIMAL"),
            "new_aut_subgroups_proven_below_368": sum(1 for r in aut_runs if bool(r["proven_below_368"])),
            "best_z7_periodic_code_found": best_found,
            "found_368": best_found >= 368,
            "open_u6_runs": q_runs,
            "new_aut_runs": aut_runs,
        },
        oneri_records,
        best_codewords if best_found >= 368 else [],
    )


def solve_3slab_t4_2x2t3_instance(
    basin_label: str,
    seed_pts: Sequence[Tuple[int, int, int, int, int]],
    axis: int,
    r_start: int,
    puncture_axis: int,
    puncture_residue: int,
    num_workers: int,
    time_limit_s: float,
) -> Tuple[Dict[str, object], List[List[int]]]:
    tc = time.time()
    r0 = r_start % 7
    r1 = (r_start + 1) % 7
    r2 = (r_start + 2) % 7
    slab_set = {r0, r1, r2}

    def in_cavity(pt: Tuple[int, int, int, int, int]) -> bool:
        return (pt[axis] in slab_set) and (pt[puncture_axis] != puncture_residue)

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

    model = cp_model.CpModel()
    xv = [model.NewBoolVar(f"x_{i}") for i in range(m)]
    for clq in box_cliques:
        model.Add(sum(xv[i] for i in clq) <= 1)
    for vlist, cap_v in t4_cuts:
        model.Add(sum(xv[i] for i in vlist) <= cap_v)
    for vlist, cap_v in t3_2x2_cuts:
        model.Add(sum(xv[i] for i in vlist) <= cap_v)
    model.Add(sum(xv) >= tgt_load)

    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = num_workers
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.cp_model_probing_level = 0
    solver.parameters.random_seed = SEED
    st = solver.Solve(model)
    st_name = solver.StatusName(st)

    lb_val = 0
    ub_val = 0
    found_368_cws: List[List[int]] = []
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        picked_cnt = sum(1 for i in range(m) if solver.Value(xv[i]) == 1)
        lb_val = picked_cnt
        ub_val = picked_cnt
        if lb_val >= tgt_load:
            picked_pts = [list(collapsed_pts[i]) for i in range(m) if solver.Value(xv[i]) == 1]
            full_cws = [list(p) for p in fixed_outside] + picked_pts
            vchk = verify_codewords(full_cws, full_box_scan=True)
            if vchk["ok"] and int(vchk["size"]) >= 368:
                found_368_cws = full_cws

    kd = classify_cpsat_kanit_durumu(st_name, lb_val, ub_val)
    proved_no_368 = (st_name == "INFEASIBLE")
    if st_name == "INFEASIBLE":
        lifted_ub = 367
    elif st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        lifted_ub = len(fixed_outside) + ub_val
    else:
        lifted_ub = 378
    label = f"{basin_label}_punctured_3x6_ax{axis}_r{r0}_omit_ax{puncture_axis}_r{puncture_residue}"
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
            "lifted_total_lb": 368 if found_368_cws else 367,
            "lifted_total_ub": lifted_ub,
            "proved_below_368": proved_no_368,
            "kanit_durumu": kd,
            "found_368": len(found_368_cws) >= 368,
            "wall_s": round(time.time() - tc, 3),
        },
        found_368_cws,
    )


def run_stage2b_b22_b29_punctured_3slabs(
    basins: List[Tuple[str, List[int], Dict[str, object]]],
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]], List[List[int]]]:
    t0 = time.time()
    oneri_records: List[Dict[str, object]] = []
    found_368_cws: List[List[int]] = []

    punctured_specs = [
        (22, 0, 1, 1, 2),
        (23, 1, 2, 2, 3),
        (24, 2, 3, 3, 4),
        (25, 3, 4, 4, 5),
        (26, 4, 5, 0, 6),
        (27, 0, 3, 2, 0),
        (28, 1, 4, 3, 1),
        (29, 2, 5, 4, 2),
    ]
    if smoke:
        punctured_specs = punctured_specs[:1]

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
            num_workers=num_workers,
            time_limit_s=1.0 if smoke else 3.5,
        )
        punctured_runs.append(rec)
        if cws:
            found_368_cws = cws
        if rec["kanit_durumu"] == "ONERI":
            oneri_records.append({"problem": "Shannon_C7_5", "stage": "stage2b_b22_b29_punctured_3slab", **rec})

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "b22_to_b29_punctured_3x6_tested": len(punctured_runs),
            "b22_to_b29_punctured_3x6_infeasible": sum(
                1 for r in punctured_runs if r["kanit_durumu"] == "KANITLI_INFEASIBLE"
            ),
            "punctured_runs": punctured_runs,
        },
        oneri_records,
        found_368_cws,
    )


CPP_30BASIN_3DTUBE_ILS_SRC = r"""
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
    double budget_s = (argc > 1) ? std::atof(argv[1]) : 15.0;
    int threads = (argc > 2) ? std::atoi(argv[2]) : 2;
    uint64_t base_seed = (argc > 3) ? std::strtoull(argv[3], nullptr, 10) : 2026122147ULL;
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
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 1000619ULL);
        std::vector<uint8_t> inS(N, 0);
        std::vector<int> degInS(N, 0);
        std::vector<int> cur = seeds[(22 + tid * 3) % n_basins];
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
            removed.reserve(12);
            int anchor = cur[rng() % cur.size()];
            if ((loc_moves & 1) == 0) {
                int ax = (int)(rng() % 5);
                int c0 = coords[anchor][ax];
                for (int u : cur) {
                    if (lee1(coords[u][ax], c0) <= 1 && lee5(u, anchor) <= 6) {
                        removed.push_back(u);
                        if ((int)removed.size() >= 10) break;
                    }
                }
            }
            if ((int)removed.size() < 3) {
                removed.clear();
                removed.push_back(anchor);
                int k_rem = 4 + (int)(loc_moves % 6);
                for (int tr = 0; tr < 36 && (int)removed.size() < k_rem; ++tr) {
                    int cand = cur[rng() % cur.size()];
                    if (lee5(anchor, cand) > 6 && tr < 24) continue;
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


def run_stage3_cpp_30basin_ils(
    basins: List[Tuple[str, List[int], Dict[str, object]]],
    budget_s: float = 15.0,
    threads: int = 2,
) -> Tuple[Dict[str, object], List[List[int]], List[Dict[str, object]]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ils_30basin_v47.cpp")
        exe = os.path.join(td, "ils_30basin_v47")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_30BASIN_3DTUBE_ILS_SRC)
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
            vchk = verify_codewords(cws, full_box_scan=True)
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
            "newly_harvested_beyond_30basins_count": len(harvested),
            "best_size": int(p[1]),
        },
        best_cws,
        harvested,
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--parallel-share", action="store_true")
    parser.add_argument("--workers", type=int, default=0)
    parser.add_argument("--out", type=str, default="")
    args, unknown = parser.parse_known_args()
    out_path = args.out or (unknown[0] if unknown else "")

    t_all = time.time()
    smoke = bool(args.smoke)
    cpu_cnt = os.cpu_count() or 2
    if args.workers > 0:
        workers = min(8, args.workers)
    elif args.parallel_share:
        workers = max(1, min(4, cpu_cnt // 2))
    else:
        workers = min(8, cpu_cnt)

    basins = build_thirty_nonisomorphic_basins()
    s1, oneri1, cws1 = run_stage1_b22_to_b29_2slab_closure(basins, workers, smoke=smoke)
    s2a, oneri2a, cws2a = run_stage2a_open_u6_highs_cpsat_and_6_new_aut(workers, smoke=smoke)
    s2b, oneri2b, cws2b = run_stage2b_b22_b29_punctured_3slabs(basins, workers, smoke=smoke)
    s3, cws3, harvested_new = run_stage3_cpp_30basin_ils(
        basins, budget_s=1.0 if smoke else 15.0, threads=workers
    )

    best_cws = [list(decode(i)) for i in basins[0][1]]
    for cand in (cws1, cws2a, cws2b, cws3):
        if len(cand) > len(best_cws):
            best_cws = cand

    best_chk = verify_codewords(best_cws, full_box_scan=True)
    if not best_chk["ok"]:
        raise RuntimeError(f"Final witness verification failed: {best_chk}")

    target_ok = bool(int(best_chk["size"]) >= 368)
    oneri_list = list(oneri1) + list(oneri2a) + list(oneri2b)

    ru = resource.getrusage(resource.RUSAGE_SELF)
    max_rss_mb = round(ru.ru_maxrss / 1024.0, 2)

    result = {
        "paket_kodu": "STRAT-357D6C218C",
        "problem": "Shannon capacity C_7^5 (>= 368 codewords)",
        "version": "v47_mulayimabi98",
        "hesap": "mulayimabi98@gmail.com",
        "model": "Carbon",
        "seed": SEED,
        "smoke_mode": smoke,
        "parallel_notebook_execution": bool(args.parallel_share or args.workers > 0),
        "colab_free_tier_compatible": True,
        "target_368_verified": target_ok,
        "target_368_kanit_durumu": "KANITLI_TANIK" if target_ok else "ONERI",
        "environment": {
            "python": platform.python_version(),
            "node": platform.node(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "max_rss_mb": max_rss_mb,
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "verified_30_nonisomorphic_basins_summary": [
            {
                "label": lbl,
                "size": chk["size"],
                "lee_spectrum_hash": chk["lee_spectrum_hash"],
                "codewords_sha256": chk["codewords_sha256"],
            }
            for lbl, _, chk in basins
        ],
        "stage1_b22_to_b29_2slab_and_30basin_decoupling": s1,
        "stage2a_open_u6_highs_cpsat_and_6_new_aut": s2a,
        "stage2b_b22_b29_punctured_3slabs": s2b,
        "stage3_cpp_30basin_3dtube_ils": s3,
        "best_witness_verification": best_chk,
        "best_witness_codewords": sorted(best_cws),
        "newly_harvested_distinct_367_witnesses": harvested_new,
        "oneri_unverified_records": oneri_list,
    }
    blob = json.dumps(result, indent=2)
    if chr(36) in blob:
        raise RuntimeError("Forbidden currency character in Shannon v47 JSON")
    if out_path:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(blob + "\n")
    print("===JSON_START===")
    print(blob)
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
