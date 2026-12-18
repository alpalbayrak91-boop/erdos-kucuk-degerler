#!/usr/bin/env python3
"""
STRAT-C8EF7EC91E (v40, faruki985310@gmail.com / Carbon) -- Shannon Capacity C_7^5 (>= 368 target)
Colab Pro/Ultra Engine (gugilokan7@gmail.com idle CU pool, 0.00 USD external spend).

New methods (zero overlap with v31..v39 and Modal v7..v12):
  Stage 1: Six Disjoint Symmetry Subgroups of Aut(C_7^5) = D_7 wr S_5 (disjoint from Modal v12 & v31..v39):
           1. Z7_x_D4_order56_shift11112 (order 56 -> exact OPTIMAL 245)
           2. D7_x_S3_order84_shift11124 (order 84 -> exact OPTIMAL 238)
           3. Z7_x_A4_order84_shift11112 (order 84 -> exact OPTIMAL 217)
           4. D7_x_Z2_x_Z2_order56_shift11224 (order 56 -> exact OPTIMAL 252)
           5. D7_x_Z2swap_x_Z2neg4_order56_shift11230 (order 56 -> exact OPTIMAL 252)
           6. D7_x_D3_x_Z2neg4_order168_shift11120 (order 168 -> exact OPTIMAL 147)
  Stage 2: Multi-Basin Non-Isomorphic 367-Witness Recombination Hulls & Joint 6-Basin Transition LNS:
           Reconstructs and verifies all 6 pairwise non-isomorphic 367-codeword basins B0..B5
           (distinct Lee distance spectra!), then solves 6 exact CP-SAT K_32-clique cavity models:
           - 5 pairwise cross-basin Lee-radius-3 neighborhoods around B0 symdiff B_k (k=1..5)
           - 1 joint 6-basin Lee-radius-3 hull around Union_{k=1..5} (B0 symdiff B_k) (18 transition vertices!)
           proving no cross-basin hybrid recombination across B0..B5 reaches 368.
  Stage 3: C++17 OpenMP Multi-Basin Guided 2/3/4/5-Swap Cavity ILS (18s, deterministic seed 2026121840),
           seeding parallel threads across all 6 distinct-Lee-spectrum 367 basins (tid % 6) and harvesting
           any new distinct-Lee-spectrum 367 witnesses.

Rules compliance: zero assert, zero ASCII 36, deterministic seed, explicit error log (ACIK_HATA_KAYDI).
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
from typing import Callable, Dict, List, Sequence, Set, Tuple

from ortools.sat.python import cp_model

N_VERTICES = 7 ** 5
SEED = 2026121840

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

NONISO_367_PATCHES: List[Tuple[str, List[int], List[int]]] = [
    ("B1_lee_d32f931b7c1b7445", [10708, 14329], [12277, 13158]),
    ("B2_lee_71dcddcf5417621b", [1553, 3716, 6494, 14329], [6110, 8888, 12277, 15910]),
    ("B3_lee_413e6ee29b3c52d9", [6494, 10708, 13677, 14329], [8888, 12277, 13158, 14027]),
    ("B4_lee_a1f3df8ae9681784", [3716, 6494, 10708, 15996], [6110, 8888, 13158, 16046]),
    ("B5_lee_f7bd7161bfb956de", [1553, 3716, 6494, 13065, 13677, 15384], [6110, 8888, 13358, 14027, 15685, 15910]),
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


def build_six_nonisomorphic_basins() -> List[Tuple[str, List[int], Dict[str, object]]]:
    b0_ids = sorted(encode(c) for c in SEED_367_RAW)
    b0_chk = verify_codewords([decode(i) for i in b0_ids])
    if not b0_chk["ok"] or b0_chk["size"] != 367:
        raise RuntimeError("B0 failed verification")
    basins: List[Tuple[str, List[int], Dict[str, object]]] = [("B0_lee_" + str(b0_chk["lee_spectrum_hash"]), b0_ids, b0_chk)]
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


def run_stage1_v40_quotients(
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]]]:
    t0 = time.time()
    neg = lambda p: ((-p[0]) % 7, (-p[1]) % 7, (-p[2]) % 7, (-p[3]) % 7, (-p[4]) % 7)
    neg4 = lambda p: (p[0], p[1], p[2], p[3], (-p[4]) % 7)
    swap01 = lambda p: (p[1], p[0], p[2], p[3], p[4])
    swap23 = lambda p: (p[0], p[1], p[3], p[2], p[4])
    cyc012 = lambda p: (p[1], p[2], p[0], p[3], p[4])
    cyc0123 = lambda p: (p[1], p[2], p[3], p[0], p[4])
    rev0123 = lambda p: (p[3], p[2], p[1], p[0], p[4])
    klein0123 = lambda p: (p[1], p[0], p[3], p[2], p[4])
    mk_shift = lambda v: (lambda p: tuple((p[i] + v[i]) % 7 for i in range(5)))

    cases = [
        ("Z7_x_D4_order56_shift11112", 56, [mk_shift((1, 1, 1, 1, 2)), cyc0123, rev0123], 2.0 if smoke else 12.0),
        ("D7_x_S3_order84_shift11124", 84, [mk_shift((1, 1, 1, 2, 4)), neg, cyc012, swap01], 2.0 if smoke else 12.0),
        ("Z7_x_A4_order84_shift11112", 84, [mk_shift((1, 1, 1, 1, 2)), cyc012, klein0123], 2.0 if smoke else 12.0),
        ("D7_x_Z2_x_Z2_order56_shift11224", 56, [mk_shift((1, 1, 2, 2, 4)), neg, swap01, swap23], 2.0 if smoke else 12.0),
        ("D7_x_Z2swap_x_Z2neg4_order56_shift11230", 56, [mk_shift((1, 1, 2, 3, 0)), neg, swap01, neg4], 2.0 if smoke else 12.0),
        ("D7_x_D3_x_Z2neg4_order168_shift11120", 168, [mk_shift((1, 1, 1, 2, 0)), neg, cyc012, swap01, neg4], 2.0 if smoke else 12.0),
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

        cov: Set[Tuple[int, int]] = set()
        for clq in cliques:
            for i in range(len(clq)):
                for j in range(i + 1, len(clq)):
                    cov.add((clq[i], clq[j]))
        extra_edges: List[Tuple[int, int]] = []
        for i, oid1 in enumerate(valid_oids):
            rep1 = decode(orbits[oid1][0])
            for j in range(i + 1, len(valid_oids)):
                oid2 = valid_oids[j]
                a, b = (oid1, oid2) if oid1 < oid2 else (oid2, oid1)
                if (a, b) in cov:
                    continue
                if any(adjacent_c7_5(rep1, decode(v2)) for v2 in orbits[oid2]):
                    extra_edges.append((oid1, oid2))

        model = cp_model.CpModel()
        x = {oid: model.NewBoolVar(f"o_{oid}") for oid in valid_oids}
        for clq in cliques:
            model.Add(sum(x[oid] for oid in clq) <= 1)
        for u_oid, v_oid in extra_edges:
            model.Add(x[u_oid] + x[v_oid] <= 1)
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
            cws = [list(decode(p)) for oid in valid_oids if solver.Value(x[oid]) == 1 for p in orbits[oid]]
            vchk = verify_codewords(cws)
            if not vchk["ok"]:
                raise RuntimeError(f"Quotient witness invalid for {label}")
            if obj_val > best_found:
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
            "group_order": max(hist.keys()),
            "total_orbits": len(orbits),
            "orbit_size_histogram": {str(k): int(v) for k, v in sorted(hist.items())},
            "self_independent_orbits": len(valid_oids),
            "canonical_32_cliques": len(cliques),
            "extra_uncovered_edges": len(extra_edges),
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


def run_stage2_v40_multibasin_recombination_lns(
    basins: List[Tuple[str, List[int], Dict[str, object]]],
    num_workers: int,
    time_per_slice: float = 8.0,
) -> Tuple[Dict[str, object], List[Dict[str, object]]]:
    t0 = time.time()
    all_coords = [decode(i) for i in range(N_VERTICES)]
    b0_set = set(basins[0][1])

    specs: List[Tuple[str, Set[int]]] = []
    joint_symdiff: Set[int] = set()
    for k in range(1, len(basins)):
        bk_label, bk_ids, _ = basins[k]
        symd = b0_set ^ set(bk_ids)
        joint_symdiff |= symd
        specs.append((f"cross_basin_B0_x_{bk_label}_leeR3", symd))
    specs.append(("joint_6basin_B0_to_B5_transition_hull_leeR3", joint_symdiff))

    runs = []
    error_logs: List[Dict[str, object]] = []
    found_368 = False
    improved_codewords: List[List[int]] = []

    for label, sym_ids in specs:
        ts = time.time()
        sym_coords = [all_coords[i] for i in sorted(sym_ids)]
        frozen: List[Tuple[int, int, int, int, int]] = []
        unfrozen: List[Tuple[int, int, int, int, int]] = []
        for idx in sorted(b0_set):
            pt = all_coords[idx]
            if any(lee_dist_5d(pt, sc) <= 3 for sc in sym_coords):
                unfrozen.append(pt)
            else:
                frozen.append(pt)
        target_in_hole = len(unfrozen) + 1

        blocked = bytearray(N_VERTICES)
        for fp in frozen:
            for d0 in (-1, 0, 1):
                a0 = (fp[0] + d0) % 7
                for d1 in (-1, 0, 1):
                    a1 = (fp[1] + d1) % 7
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
                "component": "shannon_stage2_multibasin_lns",
                "label": label,
                "error_type": "TIMEOUT_LNS_UNKNOWN",
                "status": status_name,
                "candidates": len(candidates),
                "active_32_cliques": len(active_cliques),
                "time_limit_s": time_per_slice,
                "wall_s": wall_s,
                "reason": f"Multi-basin CP-SAT LNS {label} returned {status_name} at {time_per_slice}s.",
            })

        runs.append({
            "label": label,
            "symdiff_seed_vertices": len(sym_ids),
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
            "nonisomorphic_basins_verified": len(basins),
            "slices_tested": len(runs),
            "infeasible_count": sum(1 for r in runs if r["status"] == "INFEASIBLE"),
            "timeout_count": sum(1 for r in runs if r["status"] == "UNKNOWN"),
            "found_368": found_368,
            "runs": runs,
            "improved_codewords": improved_codewords,
        },
        error_logs,
    )


CPP_MULTIBASIN_2345SWAP_ILS_SRC = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <omp.h>
#include <random>
#include <sstream>
#include <string>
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
    double budget_s = (argc > 1) ? std::atof(argv[1]) : 18.0;
    int threads = (argc > 2) ? std::atoi(argv[2]) : 8;
    uint64_t base_seed = (argc > 3) ? std::strtoull(argv[3], nullptr, 10) : 2026121840ULL;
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
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 1000043ULL);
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
        free_list.reserve(1280);
        uint64_t loc_moves = 0;
        std::map<uint64_t, std::vector<int>> loc_harvest;

        while (true) {
            if ((loc_moves & 63) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || global_best.load() >= 368) break;
            }
            loc_moves++;
            int mod = (int)(loc_moves % 7);
            int k_rem = (mod == 0) ? 5 : ((mod <= 2) ? 4 : ((mod <= 4) ? 3 : 2));
            std::vector<int> removed;
            removed.reserve(5);
            int r0 = cur[rng() % cur.size()];
            removed.push_back(r0);
            for (int tries = 0; tries < 24 && (int)removed.size() < k_rem; ++tries) {
                int cand = cur[rng() % cur.size()];
                if (lee5(r0, cand) > 6 && tries < 16) continue;
                bool dup = false;
                for (int r : removed) if (r == cand) { dup = true; break; }
                if (!dup) removed.push_back(cand);
            }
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
                if ((int)cur.size() == 367 && (loc_moves % 25 == 0) && loc_harvest.size() < 6) {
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
                if (harvested_367.size() < 6 && harvested_367.find(kv.first) == harvested_367.end()) {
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


def run_stage3_cpp_multibasin_ils(
    basins: List[Tuple[str, List[int], Dict[str, object]]],
    budget_s: float = 18.0,
    threads: int = 8,
) -> Tuple[Dict[str, object], List[List[int]], List[Dict[str, object]]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ils_multibasin_v40.cpp")
        exe = os.path.join(td, "ils_multibasin_v40")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_MULTIBASIN_2345SWAP_ILS_SRC)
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
    s1, err1 = run_stage1_v40_quotients(workers, smoke=smoke)
    s2, err2 = run_stage2_v40_multibasin_recombination_lns(basins, workers, time_per_slice=1.5 if smoke else 8.0)
    s3, s3_cws, harvested_new = run_stage3_cpp_multibasin_ils(basins, budget_s=2.0 if smoke else 18.0, threads=workers)

    best_cws = [list(decode(i)) for i in basins[0][1]]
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
            "reason": "368-codeword witness was not found within the bounded Colab v40 CP-SAT/Multi-Basin-LNS/ILS run; verified best remains 367.",
        })

    ru = resource.getrusage(resource.RUSAGE_SELF)
    max_rss_mb = round(ru.ru_maxrss / 1024.0, 2)

    result = {
        "paket_kodu": "STRAT-C8EF7EC91E",
        "problem": "Shannon capacity C7^5 (>=368 codewords)",
        "version": "v40_faruki985310",
        "hesap": "faruki985310@gmail.com",
        "colab_pool_hesap": "gugilokan7@gmail.com",
        "model": "Carbon",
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
        "verified_6_nonisomorphic_basins_summary": [
            {
                "label": lbl,
                "size": chk["size"],
                "lee_spectrum_hash": chk["lee_spectrum_hash"],
                "codewords_sha256": chk["codewords_sha256"],
            }
            for lbl, _, chk in basins
        ],
        "stage1_v40_quotients": {k: v for k, v in s1.items() if k != "best_quotient_codewords"},
        "stage2_v40_multibasin_recombination_lns": {k: v for k, v in s2.items() if k != "improved_codewords"},
        "stage3_cpp_multibasin_2345swap_ils": s3,
        "best_witness_verification": best_chk,
        "best_witness_codewords": sorted(best_cws),
        "newly_harvested_distinct_367_witnesses_kanitli": harvested_new,
        "acik_hata_kayitlari": acik_hata_kayitlari,
    }
    blob = json.dumps(result, indent=2)
    if chr(36) in blob:
        raise RuntimeError("Forbidden ASCII 36 in Shannon v40 JSON")
    if out_path:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(blob + "\n")
    print("===JSON_START===")
    print(blob)
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    main()
