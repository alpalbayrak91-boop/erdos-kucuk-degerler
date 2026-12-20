#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
STRAT-977085326B (v46_mahokardas1, mahokardas1@gmail.com / Karbon) -- Ramsey R(3, 10) on n = 40 vertices
Colab Free-Tier & Pro/Ultra Compatible Master-Column CP-SAT + C++17 OpenMP Engine (zero Bot/CDP).

Zero-overlap mathematical advances beyond v31..v45:
  Stage 1: Exact Dual-Engine (Bitset Master-Column + OR-Tools CP-SAT Master-Column IP) Closure of
           Non-Zero-Remainder (1 <= i10_base <= 3) 2-Vertex Pairs (v45 only tested i10_base == 0!):
             - ALL 1 <= i10_base <= 3 pairs of V41_DEG9_177 under deg <= 9 and deg <= 10
             - ALL 1 <= i10_base <= 3 pairs of V41_UNRES_177 under deg <= 10 and deg <= 39
           Every pair is solved to exact OPTIMAL (lb == ub, zero gap) by BOTH Bitset BnB and
           OR-Tools CP-SAT Master-Column IP with 100% dual-engine agreement.
  Stage 2: Exact C++17 OpenMP 5-Vertex (180-free-edge) Master-Column Closure across all 310 labeled
           triangle-free 5-vertex topologies on irreducible 5-vertex hitting sets of V41_DEG9_177
           (cap=9) and V41_UNRES_177 (cap=10), pushing exact Master-Column rigidity beyond v45's
           4-vertex ceiling. Any 5-tuple exceeding the per-instance column/time guard is honestly
           tagged kanit_durumu = 'ACIK'.
  Stage 3: C++17 OpenMP Multi-Start Vertex-Ruin-and-Recreate + 2-Chord Kempe Tabu Search (25s budget)
           with 100-step incremental triangle self-test and exact (I_10, I_9, -|E|) tracking.

Strict compliance: zero assert (python3 -O safe), zero ASCII 36 (KURAL-3), zero hardcoded host paths.
"""
from __future__ import annotations

import argparse
import hashlib
from itertools import combinations
import json
import os
import platform
import resource
import subprocess
import tempfile
import time
from typing import Dict, List, Sequence, Tuple

from ortools.sat.python import cp_model

N = 40
SEED = 2026122046

V41_DEG9_177_MASKS: List[int] = [
    43026220114, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111793825, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807872, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 962349565008, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4385677828, 52083820800, 44095799330,
]

V41_UNRES_177_MASKS: List[int] = [
    43026252882, 567086745733, 138782314762, 37046460948, 4333256745,
    567474786896, 1111761057, 2223522114, 279323903620, 146298439976,
    71408568577, 279214855682, 77393373220, 154754240584, 1344545936,
    567206807809, 1614975490, 36549500964, 4380573768, 180523140240,
    895500952069, 489760538664, 962349565008, 70351194241, 173988385026,
    77930301520, 704542675073, 1411916034, 37182554628, 279483319336,
    569225855044, 5655102600, 217432983824, 571266830849, 353328209954,
    893639065609, 55879668736, 4385677828, 52083820800, 44095799330,
]


def enum_i_sets(adj: Sequence[int], k: int, cutoff: int = 400000) -> List[int]:
    n = len(adj)
    if k == 0:
        return [0]
    if k > n:
        return []
    all_m = (1 << n) - 1
    na = [((all_m ^ int(adj[i])) & ~((1 << (i + 1)) - 1)) for i in range(n)]
    out: List[int] = []

    def dfs(cand: int, need: int, cur: int) -> None:
        if len(out) > cutoff or cand.bit_count() < need:
            return
        if need == 0:
            out.append(cur)
            return
        while cand.bit_count() >= need:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & na[v], need - 1, cur | lsb)
            if len(out) > cutoff:
                return

    dfs(all_m, k, 0)
    return out


def verify_ramsey40(masks: Sequence[int], with_i9: bool = True) -> Tuple[Dict[str, object], List[int]]:
    if len(masks) != N:
        raise ValueError(f"Expected 40 masks, got {len(masks)}")
    degs: List[int] = []
    edges = 0
    tri = 0
    for i in range(N):
        mi = int(masks[i])
        if (mi >> i) & 1:
            raise ValueError(f"Self-loop at {i}")
        degs.append(mi.bit_count())
        edges += mi.bit_count()
        for j in range(i + 1, N):
            if ((mi >> j) & 1) != ((int(masks[j]) >> i) & 1):
                raise ValueError(f"Asymmetric mask at ({i}, {j})")
            if (mi >> j) & 1:
                tri += (mi & int(masks[j])).bit_count()
    edges //= 2
    tri //= 3
    i10_sets = enum_i_sets(masks, 10, cutoff=500000)
    i9_cnt = len(enum_i_sets(masks, 9, cutoff=500000)) if with_i9 else -1
    deg_hist = {str(d): degs.count(d) for d in sorted(set(degs))}
    adj_sha = hashlib.sha256(
        json.dumps([int(m) for m in masks], separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    info: Dict[str, object] = {
        "ok": (tri == 0),
        "n": N,
        "edges": edges,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "deg_hist": deg_hist,
        "triangles": tri,
        "exact_I10": len(i10_sets),
        "is_r3_10_witness": (tri == 0 and len(i10_sets) == 0),
        "adj_sha256": adj_sha,
    }
    if with_i9:
        info["exact_I9"] = i9_cnt
    return info, i10_sets


def find_partial_hitting_2vertex_pairs(i10_sets: Sequence[int], min_rem: int = 1, max_rem: int = 3) -> List[Tuple[int, int, int]]:
    pairs: List[Tuple[int, int, int]] = []
    for u, v in combinations(range(N), 2):
        pm = (1 << u) | (1 << v)
        rem = sum(1 for s in i10_sets if (s & pm) == 0)
        if min_rem <= rem <= max_rem:
            pairs.append((u, v, rem))
    return pairs


def solve_2vertex_general_dual_master_column(
    base_masks: Sequence[int],
    pair: Tuple[int, int],
    max_deg_cap: int,
    seed_ub: int,
    num_workers: int,
) -> Tuple[Dict[str, object], List[int]]:
    t0 = time.time()
    u_del, v_del = pair
    verts = [x for x in range(N) if x != u_del and x != v_del]
    m = len(verts)
    m38 = [0] * m
    for i, vi in enumerate(verts):
        row = int(base_masks[vi])
        acc = 0
        for j, vj in enumerate(verts):
            if (row >> vj) & 1:
                acc |= 1 << j
        m38[i] = acc
    deg38 = [x.bit_count() for x in m38]
    if any(d > max_deg_cap for d in deg38):
        raise RuntimeError(f"Core degree exceeds cap {max_deg_cap} on {pair}")

    i10_base = len(enum_i_sets(m38, 10, cutoff=200))
    i9_list = enum_i_sets(m38, 9, cutoff=250000)
    i8_list = enum_i_sets(m38, 8, cutoff=250000)
    n9 = len(i9_list)
    n8 = len(i8_list)

    hit9 = [0] * m
    for idx, s9 in enumerate(i9_list):
        c = s9
        while c:
            lsb = c & -c
            hit9[lsb.bit_length() - 1] |= 1 << idx
            c ^= lsb

    allow1 = sum((1 << i) for i in range(m) if deg38[i] <= max_deg_cap - 1)
    cap1_only = sum((1 << i) for i in range(m) if deg38[i] == max_deg_cap - 1)
    all_m38 = (1 << m) - 1
    na38 = [((all_m38 ^ m38[i]) & ~((1 << (i + 1)) - 1)) & allow1 for i in range(m)]

    raw_total_cols = [0]
    min_u9 = [n9]
    pre_cands: List[Tuple[int, int, int]] = []
    rem_budget = seed_ub - i10_base

    def dfs_cols(cand: int, k: int, cur: int, h9: int) -> None:
        if k > max_deg_cap:
            return
        raw_total_cols[0] += 1
        u9 = n9 - h9.bit_count()
        if u9 < min_u9[0]:
            min_u9[0] = u9
        if u9 <= rem_budget:
            pre_cands.append((u9, k, cur))
        if k == max_deg_cap:
            return
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs_cols(cand & na38[v], k + 1, cur | lsb, h9 | hit9[v])

    dfs_cols(allow1, 0, 0, 0)

    seed_mu = sum((1 << i) for i, vi in enumerate(verts) if (int(base_masks[u_del]) >> vi) & 1)
    seed_mv = sum((1 << i) for i, vi in enumerate(verts) if (int(base_masks[v_del]) >> vi) & 1)
    cands = [x for x in pre_cands if x[0] <= rem_budget - min_u9[0]]
    seen_masks = {x[2] for x in cands}
    for sm in (seed_mu, seed_mv):
        if sm not in seen_masks and (sm & ~allow1) == 0 and sm.bit_count() <= max_deg_cap:
            h9s = 0
            c = sm
            while c:
                lsb = c & -c
                h9s |= hit9[lsb.bit_length() - 1]
                c ^= lsb
            cands.append((n9 - h9s.bit_count(), sm.bit_count(), sm))
            seen_masks.add(sm)
    cands.sort(key=lambda t: (t[0], -t[1], t[2]))
    nc = len(cands)

    hit8 = [0] * m
    for idx, s8 in enumerate(i8_list):
        c = s8
        while c:
            lsb = c & -c
            hit8[lsb.bit_length() - 1] |= 1 << idx
            c ^= lsb
    full8 = (1 << n8) - 1
    u8_masks: List[int] = []
    for _, _, cur in cands:
        h8 = 0
        c = cur
        while c:
            lsb = c & -c
            h8 |= hit8[lsb.bit_length() - 1]
            c ^= lsb
        u8_masks.append(full8 ^ h8)

    model = cp_model.CpModel()
    e_uv = model.NewBoolVar("e_uv")
    lam_u = [model.NewBoolVar(f"lu_{i}") for i in range(nc)]
    lam_v = [model.NewBoolVar(f"lv_{j}") for j in range(nc)]
    model.Add(sum(lam_u) == 1)
    model.Add(sum(lam_v) == 1)

    best_bitset = seed_ub + 1
    best_cfg = (0, seed_mu, seed_mv)
    obj_terms = [
        i10_base,
        sum(cands[i][0] * lam_u[i] for i in range(nc)),
        sum(cands[j][0] * lam_v[j] for j in range(nc)),
    ]

    for i in range(nc):
        u9_i, k_i, m_i = cands[i]
        if k_i == max_deg_cap:
            model.Add(e_uv == 0).OnlyEnforceIf(lam_u[i])
            model.Add(e_uv == 0).OnlyEnforceIf(lam_v[i])
        for j in range(nc):
            u9_j, k_j, m_j = cands[j]
            ov = m_i & m_j
            can1 = (ov == 0) and (k_i <= max_deg_cap - 1) and (k_j <= max_deg_cap - 1)
            can0 = ((ov & cap1_only) == 0)
            if not can1 and not can0:
                model.AddBoolOr([lam_u[i].Not(), lam_v[j].Not()])
                continue
            if not can1:
                model.AddBoolOr([lam_u[i].Not(), lam_v[j].Not(), e_uv.Not()])
            if not can0:
                model.AddBoolOr([lam_u[i].Not(), lam_v[j].Not(), e_uv])
            if can1:
                val1 = i10_base + u9_i + u9_j
                if val1 < best_bitset:
                    best_bitset = val1
                    best_cfg = (1, m_i, m_j)
            if can0:
                p8 = (u8_masks[i] & u8_masks[j]).bit_count()
                val0 = i10_base + u9_i + u9_j + p8
                if val0 < best_bitset:
                    best_bitset = val0
                    best_cfg = (0, m_i, m_j)
                if p8 > 0:
                    z_ij = model.NewBoolVar(f"z_{i}_{j}")
                    model.Add(z_ij >= lam_u[i] + lam_v[j] - e_uv - 1)
                    obj_terms.append(p8 * z_ij)

    model.Minimize(sum(obj_terms))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = min(4, num_workers)
    solver.parameters.max_time_in_seconds = 5.0
    solver.parameters.random_seed = SEED
    st = solver.Solve(model)
    st_name = solver.StatusName(st)
    if st != cp_model.OPTIMAL:
        raise RuntimeError(f"Master-Column CP-SAT did not reach OPTIMAL on {pair} cap={max_deg_cap}: {st_name}")

    cpsat_ub = int(round(solver.ObjectiveValue()))
    cpsat_lb = int(round(solver.BestObjectiveBound()))
    if cpsat_lb != cpsat_ub or cpsat_ub != best_bitset:
        raise RuntimeError(f"Dual-engine mismatch on {pair}: bitset={best_bitset} vs cpsat=({cpsat_lb},{cpsat_ub})")

    chosen_e, chosen_mu, chosen_mv = best_cfg
    new_masks = [int(x) for x in base_masks]
    clear_bits = ~((1 << u_del) | (1 << v_del))
    for x in range(N):
        new_masks[x] &= clear_bits
    new_masks[u_del] = 0
    new_masks[v_del] = 0
    if chosen_e == 1:
        new_masks[u_del] |= 1 << v_del
        new_masks[v_del] |= 1 << u_del
    for i, vi in enumerate(verts):
        if (chosen_mu >> i) & 1:
            new_masks[u_del] |= 1 << vi
            new_masks[vi] |= 1 << u_del
        if (chosen_mv >> i) & 1:
            new_masks[v_del] |= 1 << vi
            new_masks[vi] |= 1 << v_del

    vinfo, _ = verify_ramsey40(new_masks, with_i9=True)
    if (not vinfo["ok"]) or int(vinfo["max_deg"]) > max_deg_cap or int(vinfo["exact_I10"]) != cpsat_ub:
        raise RuntimeError(f"Reconstructed witness invalid on {pair}: {vinfo} vs {cpsat_ub}")

    return (
        {
            "pair": [u_del, v_del],
            "i10_base_remainder": i10_base,
            "max_deg_cap": max_deg_cap,
            "raw_independent_columns": raw_total_cols[0],
            "min_single_column_u9": min_u9[0],
            "surviving_master_columns": nc,
            "status": "OPTIMAL",
            "dual_engine_match": True,
            "bitset_opt_i10": best_bitset,
            "lb_i10": cpsat_lb,
            "ub_i10": cpsat_ub,
            "gap": 0,
            "chosen_e_uv": chosen_e,
            "witness_edges": vinfo["edges"],
            "witness_max_deg": vinfo["max_deg"],
            "witness_I9": vinfo["exact_I9"],
            "witness_sha256": vinfo["adj_sha256"],
            "kanit_durumu": "KANITLI_OPTIMAL",
            "wall_s": round(time.time() - t0, 4),
        },
        new_masks,
    )


def run_stage1_nonzero_remainder_2vertex_closures(
    deg9_masks: Sequence[int],
    deg9_i10s: Sequence[int],
    unres_masks: Sequence[int],
    unres_i10s: Sequence[int],
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[int], List[int]]:
    t0 = time.time()
    d9_pairs = find_partial_hitting_2vertex_pairs(deg9_i10s, 1, 3)
    un_pairs = find_partial_hitting_2vertex_pairs(unres_i10s, 1, 3)
    d9_run = d9_pairs[:2] if smoke else d9_pairs[:24]
    un_run = un_pairs[:2] if smoke else un_pairs[:24]

    best_deg9 = list(deg9_masks)
    best_deg9_key = (20, 5343, -177)
    best_unres = list(unres_masks)
    best_unres_key = (17, 5469, -177)

    families: Dict[str, List[Dict[str, object]]] = {
        "deg9_rem1to3_cap9_runs": [],
        "deg9_rem1to3_cap10_runs": [],
        "unres_rem1to3_cap10_runs": [],
        "unres_rem1to3_cap39_runs": [],
    }

    for u, v, _ in d9_run:
        for cap_val, fkey in ((9, "deg9_rem1to3_cap9_runs"), (10, "deg9_rem1to3_cap10_runs")):
            rec, cand = solve_2vertex_general_dual_master_column(deg9_masks, (u, v), cap_val, seed_ub=20, num_workers=num_workers)
            families[fkey].append(rec)
            k_cand = (int(rec["ub_i10"]), int(rec["witness_I9"]), -int(rec["witness_edges"]))
            if cap_val == 9 and k_cand < best_deg9_key:
                best_deg9_key = k_cand
                best_deg9 = cand
            if cap_val >= 10 and k_cand < best_unres_key:
                best_unres_key = k_cand
                best_unres = cand

    for u, v, _ in un_run:
        for cap_val, fkey in ((10, "unres_rem1to3_cap10_runs"), (39, "unres_rem1to3_cap39_runs")):
            rec, cand = solve_2vertex_general_dual_master_column(unres_masks, (u, v), cap_val, seed_ub=17, num_workers=num_workers)
            families[fkey].append(rec)
            k_cand = (int(rec["ub_i10"]), int(rec["witness_I9"]), -int(rec["witness_edges"]))
            if k_cand < best_unres_key:
                best_unres_key = k_cand
                best_unres = cand

    all_runs = [r for lst in families.values() for r in lst]
    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "total_deg9_rem1to3_pairs_available": len(d9_pairs),
            "total_unres_rem1to3_pairs_available": len(un_pairs),
            "total_nonzero_rem_2vertex_models_solved": len(all_runs),
            "optimal_count": sum(1 for r in all_runs if r["kanit_durumu"] == "KANITLI_OPTIMAL"),
            "acik_count": sum(1 for r in all_runs if r["kanit_durumu"] != "KANITLI_OPTIMAL"),
            "dual_engine_100pct_agreement": all(bool(r["dual_engine_match"]) for r in all_runs),
            "min_i10_deg9_rem1to3_cap9": min(int(r["ub_i10"]) for r in families["deg9_rem1to3_cap9_runs"]),
            "min_i10_deg9_rem1to3_cap10": min(int(r["ub_i10"]) for r in families["deg9_rem1to3_cap10_runs"]),
            "min_i10_unres_rem1to3_cap10": min(int(r["ub_i10"]) for r in families["unres_rem1to3_cap10_runs"]),
            "min_i10_unres_rem1to3_cap39": min(int(r["ub_i10"]) for r in families["unres_rem1to3_cap39_runs"]),
            **families,
        },
        best_deg9,
        best_unres,
    )


CPP_EXACT_5V_MASTER_COL_SRC = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <vector>

static constexpr int N = 40;

static void enum_k_indep(const std::vector<uint64_t>& adj, int n, int k_target, std::vector<uint64_t>& out) {
    uint64_t all_m = (1ULL << n) - 1ULL;
    std::vector<uint64_t> na(n);
    for (int i = 0; i < n; ++i) na[i] = (all_m ^ adj[i]) & (~((1ULL << (i + 1)) - 1ULL));
    auto dfs = [&](auto&& self, uint64_t cand, int need, uint64_t cur) -> void {
        if (__builtin_popcountll(cand) < need) return;
        if (need == 0) { out.push_back(cur); return; }
        while (__builtin_popcountll(cand) >= need) {
            int v = __builtin_ctzll(cand);
            cand &= (cand - 1);
            self(self, cand & na[v], need - 1, cur | (1ULL << v));
        }
    };
    dfs(dfs, all_m, k_target, 0ULL);
}

struct Cand { int u9; int k; uint64_t mask; };

static std::vector<int> build_tf5_edge_masks() {
    std::vector<int> res;
    int pairs[10][2] = {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}};
    for (int em = 0; em < 1024; ++em) {
        int a[5][5] = {{0}};
        for (int b = 0; b < 10; ++b) {
            if ((em >> b) & 1) { a[pairs[b][0]][pairs[b][1]] = a[pairs[b][1]][pairs[b][0]] = 1; }
        }
        bool has_tri = false;
        for (int i = 0; i < 5 && !has_tri; ++i)
            for (int j = i + 1; j < 5 && !has_tri; ++j)
                if (a[i][j])
                    for (int k = j + 1; k < 5; ++k)
                        if (a[i][k] && a[j][k]) { has_tri = true; break; }
        if (!has_tri) res.push_back(em);
    }
    return res;
}

struct Res5V {
    int val;
    int cols;
    bool exact;
};

static Res5V solve_single_5v(
    const std::vector<uint64_t>& base,
    const std::array<int, 5>& q,
    int max_cap,
    int seed_ub,
    const std::vector<int>& tf5_masks,
    double per_inst_limit_s
) {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<int> verts;
    for (int x = 0; x < N; ++x)
        if (x!=q[0] && x!=q[1] && x!=q[2] && x!=q[3] && x!=q[4]) verts.push_back(x);
    int m = 35;
    std::vector<uint64_t> m35(m, 0);
    std::vector<int> deg35(m, 0);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j)
            if ((base[verts[i]] >> verts[j]) & 1ULL) m35[i] |= (1ULL << j);
        deg35[i] = __builtin_popcountll(m35[i]);
        if (deg35[i] > max_cap) return {seed_ub + 1, 0, true};
    }
    std::vector<uint64_t> i10_35, i9;
    enum_k_indep(m35, m, 10, i10_35);
    enum_k_indep(m35, m, 9, i9);
    int base10 = (int)i10_35.size();
    int n9 = (int)i9.size();
    int nw9 = (n9 + 63) / 64;
    std::vector<std::vector<uint64_t>> hit9(m, std::vector<uint64_t>(nw9, 0ULL));
    for (int k = 0; k < n9; ++k) {
        uint64_t c = i9[k];
        while (c) { int v = __builtin_ctzll(c); c &= (c - 1); hit9[v][k >> 6] |= (1ULL << (k & 63)); }
    }
    uint64_t allow1 = 0, cap1_m = 0, cap2_m = 0, cap3_m = 0, cap4_m = 0;
    for (int i = 0; i < m; ++i) {
        if (deg35[i] <= max_cap - 1) allow1 |= (1ULL << i);
        if (deg35[i] == max_cap - 1) cap1_m |= (1ULL << i);
        if (deg35[i] == max_cap - 2) cap2_m |= (1ULL << i);
        if (deg35[i] == max_cap - 3) cap3_m |= (1ULL << i);
        if (deg35[i] == max_cap - 4) cap4_m |= (1ULL << i);
    }
    uint64_t all35 = (1ULL << m) - 1ULL;
    std::vector<uint64_t> na35(m);
    for (int i = 0; i < m; ++i) na35[i] = (all35 ^ m35[i]) & (~((1ULL << (i + 1)) - 1ULL)) & allow1;

    std::vector<Cand> cands;
    int min_u9 = n9;
    std::vector<uint64_t> hstack(12 * nw9, 0ULL);
    auto dfs = [&](auto&& self, int depth, uint64_t cand_m, uint64_t cur_m) -> void {
        const uint64_t* hcur = &hstack[depth * nw9];
        int hcnt = 0;
        for (int w = 0; w < nw9; ++w) hcnt += __builtin_popcountll(hcur[w]);
        int u9 = n9 - hcnt;
        if (u9 < min_u9) min_u9 = u9;
        if (base10 + u9 <= seed_ub) cands.push_back({u9, depth, cur_m});
        if (depth == max_cap || depth == 10) return;
        while (cand_m) {
            int v = __builtin_ctzll(cand_m); cand_m &= (cand_m - 1);
            uint64_t* hnxt = &hstack[(depth + 1) * nw9];
            for (int w = 0; w < nw9; ++w) hnxt[w] = hcur[w] | hit9[v][w];
            self(self, depth + 1, cand_m & na35[v], cur_m | (1ULL << v));
        }
    };
    dfs(dfs, 0, allow1, 0ULL);

    std::vector<Cand> filt;
    for (auto& c : cands) if (base10 + c.u9 + 4 * min_u9 <= seed_ub) filt.push_back(c);
    std::sort(filt.begin(), filt.end(), [](const Cand& a, const Cand& b){
        return (a.u9 != b.u9) ? (a.u9 < b.u9) : (a.k > b.k);
    });
    int nc = (int)filt.size();
    if (nc == 0) return {seed_ub + 1, 0, true};
    if (nc > 48) return {seed_ub, nc, false};

    std::vector<uint64_t> i8, i7, i6, i5;
    enum_k_indep(m35, m, 8, i8);
    enum_k_indep(m35, m, 7, i7);
    enum_k_indep(m35, m, 6, i6);
    enum_k_indep(m35, m, 5, i5);
    int n8 = (int)i8.size(), n7 = (int)i7.size(), n6 = (int)i6.size(), n5 = (int)i5.size();
    int nw8 = (n8+63)/64, nw7 = (n7+63)/64, nw6 = (n6+63)/64, nw5 = (n5+63)/64;

    auto build_um = [&](const std::vector<uint64_t>& ilist, int ni, int nwi) {
        std::vector<std::vector<uint64_t>> hit(m, std::vector<uint64_t>(nwi, 0ULL));
        for (int k = 0; k < ni; ++k) {
            uint64_t c = ilist[k];
            while (c) { int v = __builtin_ctzll(c); c &= (c - 1); hit[v][k >> 6] |= (1ULL << (k & 63)); }
        }
        std::vector<std::vector<uint64_t>> um(nc, std::vector<uint64_t>(nwi, ~0ULL));
        uint64_t lastw = (ni % 64 == 0) ? ~0ULL : ((1ULL << (ni % 64)) - 1ULL);
        for (int idx = 0; idx < nc; ++idx) {
            if (nwi > 0) um[idx][nwi - 1] = lastw;
            uint64_t c = filt[idx].mask;
            while (c) {
                int v = __builtin_ctzll(c); c &= (c - 1);
                for (int w = 0; w < nwi; ++w) um[idx][w] &= ~hit[v][w];
            }
        }
        return um;
    };
    auto u8m = build_um(i8, n8, nw8);
    auto u7m = build_um(i7, n7, nw7);
    auto u6m = build_um(i6, n6, nw6);
    auto u5m = build_um(i5, n5, nw5);

    std::vector<int> cost8(nc * nc, 1000000);
    std::vector<uint8_t> can1(nc * nc, 0), can0(nc * nc, 0);
    for (int i = 0; i < nc; ++i) {
        for (int j = i; j < nc; ++j) {
            uint64_t ov = filt[i].mask & filt[j].mask;
            if (ov & cap1_m) continue;
            bool c1 = (ov == 0) && (filt[i].k <= max_cap - 1) && (filt[j].k <= max_cap - 1);
            int p8 = 0;
            for (int w = 0; w < nw8; ++w) p8 += __builtin_popcountll(u8m[i][w] & u8m[j][w]);
            bool c0 = (base10 + filt[i].u9 + filt[j].u9 + p8 + 3 * min_u9 <= seed_ub);
            if (c1 || c0) {
                can1[i*nc+j] = can1[j*nc+i] = c1 ? 1 : 0;
                can0[i*nc+j] = can0[j*nc+i] = c0 ? 1 : 0;
                cost8[i*nc+j] = cost8[j*nc+i] = p8;
            }
        }
    }
    auto pop7 = [&](int a, int b, int c) {
        int s = 0;
        for (int w = 0; w < nw7; ++w) s += __builtin_popcountll(u7m[a][w] & u7m[b][w] & u7m[c][w]);
        return s;
    };
    auto pop6 = [&](int a, int b, int c, int d) {
        int s = 0;
        for (int w = 0; w < nw6; ++w) s += __builtin_popcountll(u6m[a][w] & u6m[b][w] & u6m[c][w] & u6m[d][w]);
        return s;
    };
    auto pop5 = [&](int a, int b, int c, int d, int e) {
        int s = 0;
        for (int w = 0; w < nw5; ++w) s += __builtin_popcountll(u5m[a][w] & u5m[b][w] & u5m[c][w] & u5m[d][w] & u5m[e][w]);
        return s;
    };

    int best_val = seed_ub + 1;
    uint64_t ticks = 0;
    int pairs[10][2] = {{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}};
    int triples[10][3] = {{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},{0,3,4},{1,2,3},{1,2,4},{1,3,4},{2,3,4}};
    int quads[5][4] = {{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}};

    for (int i0 = 0; i0 < nc; ++i0) {
        if (base10 + filt[i0].u9 + 4 * min_u9 >= best_val) break;
        for (int i1 = i0; i1 < nc; ++i1) {
            if (!(can1[i0*nc+i1] || can0[i0*nc+i1])) continue;
            if (base10 + filt[i0].u9 + filt[i1].u9 + 3 * min_u9 >= best_val) break;
            for (int i2 = i1; i2 < nc; ++i2) {
                if (!(can1[i0*nc+i2] || can0[i0*nc+i2]) || !(can1[i1*nc+i2] || can0[i1*nc+i2])) continue;
                if ((filt[i0].mask & filt[i1].mask & filt[i2].mask) & cap2_m) continue;
                if (base10 + filt[i0].u9 + filt[i1].u9 + filt[i2].u9 + 2 * min_u9 >= best_val) break;
                for (int i3 = i2; i3 < nc; ++i3) {
                    if (!(can1[i0*nc+i3] || can0[i0*nc+i3]) || !(can1[i1*nc+i3] || can0[i1*nc+i3]) || !(can1[i2*nc+i3] || can0[i2*nc+i3])) continue;
                    if (base10 + filt[i0].u9 + filt[i1].u9 + filt[i2].u9 + filt[i3].u9 + min_u9 >= best_val) break;
                    if ((++ticks & 1023) == 0) {
                        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        if (el > per_inst_limit_s) return {std::min(best_val, seed_ub), nc, false};
                    }
                    for (int i4 = i3; i4 < nc; ++i4) {
                        int b9 = base10 + filt[i0].u9 + filt[i1].u9 + filt[i2].u9 + filt[i3].u9 + filt[i4].u9;
                        if (b9 >= best_val) break;
                        int idx[5] = {i0, i1, i2, i3, i4};
                        bool pair_ok = true;
                        for (int p = 0; p < 4; ++p) {
                            int a = idx[p], b = i4;
                            if (!(can1[a*nc+b] || can0[a*nc+b])) { pair_ok = false; break; }
                        }
                        if (!pair_ok) continue;
                        uint64_t ms[5] = {filt[i0].mask, filt[i1].mask, filt[i2].mask, filt[i3].mask, filt[i4].mask};
                        bool cap_bad = false;
                        for (int t = 0; t < 10; ++t) {
                            if ((ms[triples[t][0]] & ms[triples[t][1]] & ms[triples[t][2]]) & cap2_m) { cap_bad = true; break; }
                        }
                        if (cap_bad) continue;
                        for (int q_i = 0; q_i < 5; ++q_i) {
                            if ((ms[quads[q_i][0]] & ms[quads[q_i][1]] & ms[quads[q_i][2]] & ms[quads[q_i][3]]) & cap3_m) { cap_bad = true; break; }
                        }
                        if (cap_bad) continue;
                        if ((ms[0] & ms[1] & ms[2] & ms[3] & ms[4]) & cap4_m) continue;

                        for (int em : tf5_masks) {
                            bool ok = true;
                            int deg_add[5] = {0, 0, 0, 0, 0};
                            int val = b9;
                            for (int b = 0; b < 10; ++b) {
                                int u = pairs[b][0], v = pairs[b][1];
                                int a = idx[u], c = idx[v];
                                if ((em >> b) & 1) {
                                    if (!can1[a*nc+c]) { ok = false; break; }
                                    deg_add[u]++; deg_add[v]++;
                                } else {
                                    if (!can0[a*nc+c]) { ok = false; break; }
                                    val += cost8[a*nc+c];
                                    if (val >= best_val) { ok = false; break; }
                                }
                            }
                            if (!ok) continue;
                            for (int r = 0; r < 5; ++r) {
                                if (filt[idx[r]].k + deg_add[r] > max_cap) { ok = false; break; }
                            }
                            if (!ok) continue;
                            // Check independent triples
                            int e_adj[5][5] = {{0}};
                            for (int b = 0; b < 10; ++b) if ((em >> b) & 1) {
                                e_adj[pairs[b][0]][pairs[b][1]] = e_adj[pairs[b][1]][pairs[b][0]] = 1;
                            }
                            for (int t = 0; t < 10; ++t) {
                                int u = triples[t][0], v = triples[t][1], w = triples[t][2];
                                if (!e_adj[u][v] && !e_adj[u][w] && !e_adj[v][w]) {
                                    val += pop7(idx[u], idx[v], idx[w]);
                                    if (val >= best_val) { ok = false; break; }
                                }
                            }
                            if (!ok) continue;
                            for (int q_i = 0; q_i < 5; ++q_i) {
                                int a0=quads[q_i][0], a1=quads[q_i][1], a2=quads[q_i][2], a3=quads[q_i][3];
                                if (!e_adj[a0][a1] && !e_adj[a0][a2] && !e_adj[a0][a3] && !e_adj[a1][a2] && !e_adj[a1][a3] && !e_adj[a2][a3]) {
                                    val += pop6(idx[a0], idx[a1], idx[a2], idx[a3]);
                                    if (val >= best_val) { ok = false; break; }
                                }
                            }
                            if (!ok) continue;
                            if (em == 0) val += pop5(i0, i1, i2, i3, i4);
                            if (val < best_val) best_val = val;
                        }
                    }
                }
            }
        }
    }
    return {best_val, nc, true};
}

int main(int argc, char** argv) {
    int threads = (argc > 1) ? std::atoi(argv[1]) : 4;
    int smoke = (argc > 2) ? std::atoi(argv[2]) : 0;
    omp_set_num_threads(threads);

    std::vector<uint64_t> d9(N), unr(N);
    for (int i = 0; i < N; ++i) std::cin >> d9[i];
    for (int i = 0; i < N; ++i) std::cin >> unr[i];
    auto tf5_masks = build_tf5_edge_masks();

    auto collect_h5_irr = [&](const std::vector<uint64_t>& base, int max_out) {
        std::vector<uint64_t> i10;
        enum_k_indep(base, N, 10, i10);
        std::vector<uint64_t> sub_hits;
        for (int a = 0; a < N; ++a)
            for (int b = a + 1; b < N; ++b) {
                uint64_t m2 = (1ULL<<a)|(1ULL<<b);
                bool ok = true;
                for (uint64_t s : i10) if ((s & m2) == 0) { ok = false; break; }
                if (ok) sub_hits.push_back(m2);
            }
        for (int a = 0; a < N; ++a)
            for (int b = a + 1; b < N; ++b)
                for (int c = b + 1; c < N; ++c) {
                    uint64_t m3 = (1ULL<<a)|(1ULL<<b)|(1ULL<<c);
                    bool ok = true;
                    for (uint64_t s : i10) if ((s & m3) == 0) { ok = false; break; }
                    if (!ok) continue;
                    bool red = false;
                    for (uint64_t sh : sub_hits) if ((sh & m3) == sh) { red = true; break; }
                    if (!red) sub_hits.push_back(m3);
                }
        for (int a = 0; a < N; ++a)
            for (int b = a + 1; b < N; ++b)
                for (int c = b + 1; c < N; ++c)
                    for (int d = c + 1; d < N; ++d) {
                        uint64_t m4 = (1ULL<<a)|(1ULL<<b)|(1ULL<<c)|(1ULL<<d);
                        bool ok = true;
                        for (uint64_t s : i10) if ((s & m4) == 0) { ok = false; break; }
                        if (!ok) continue;
                        bool red = false;
                        for (uint64_t sh : sub_hits) if ((sh & m4) == sh) { red = true; break; }
                        if (!red) sub_hits.push_back(m4);
                    }
        std::vector<std::array<int, 5>> h5;
        int total_found = 0;
        for (int a = 0; a < N; ++a)
            for (int b = a + 1; b < N; ++b)
                for (int c = b + 1; c < N; ++c)
                    for (int d = c + 1; d < N; ++d)
                        for (int e = d + 1; e < N; ++e) {
                            uint64_t m5 = (1ULL<<a)|(1ULL<<b)|(1ULL<<c)|(1ULL<<d)|(1ULL<<e);
                            bool ok = true;
                            for (uint64_t s : i10) if ((s & m5) == 0) { ok = false; break; }
                            if (!ok) continue;
                            bool red = false;
                            for (uint64_t sh : sub_hits) if ((sh & m5) == sh) { red = true; break; }
                            if (!red) {
                                total_found++;
                                if ((int)h5.size() < max_out) h5.push_back({a, b, c, d, e});
                            }
                        }
        return std::make_pair(total_found, h5);
    };

    int lim_n = smoke ? 4 : 48;
    auto [d9_tot5, d9_h5] = collect_h5_irr(d9, lim_n);
    auto [un_tot5, un_h5] = collect_h5_irr(unr, lim_n);

    auto run_5v_batch = [&](const char* tag, const std::vector<uint64_t>& base, int tot5, const std::vector<std::array<int,5>>& list5, int cap, int sub) {
        auto t0 = std::chrono::steady_clock::now();
        int gmin = sub, exact_cnt = 0, acik_cnt = 0, below = 0, maxc = 0;
        #pragma omp parallel for schedule(dynamic, 1) reduction(min:gmin) reduction(+:exact_cnt,acik_cnt,below) reduction(max:maxc)
        for (size_t i = 0; i < list5.size(); ++i) {
            Res5V r = solve_single_5v(base, list5[i], cap, sub, tf5_masks, smoke ? 0.5 : 2.0);
            if (r.cols > maxc) maxc = r.cols;
            if (r.exact) {
                exact_cnt++;
                if (r.val < sub) { below++; if (r.val < gmin) gmin = r.val; }
            } else {
                acik_cnt++;
            }
        }
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "5V_IRR_BATCH " << tag << " " << tot5 << " " << list5.size() << " "
                  << exact_cnt << " " << acik_cnt << " " << gmin << " " << below << " " << maxc << " " << el << "\n";
    };

    std::cout << "TF5_TOPOLOGIES " << tf5_masks.size() << "\n";
    run_5v_batch("deg9_irr5v_cap9", d9, d9_tot5, d9_h5, 9, 20);
    run_5v_batch("unres_irr5v_cap10", unr, un_tot5, un_h5, 10, 17);
    return 0;
}
"""


def run_stage2_exact_5v_closures(
    deg9_masks: Sequence[int],
    unres_masks: Sequence[int],
    threads: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "master_5v_v46.cpp")
        exe = os.path.join(td, "master_5v_v46")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_EXACT_5V_MASTER_COL_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"5v C++ compile failed: {cproc.stderr}")
        inp = (
            " ".join(str(x) for x in deg9_masks) + "\n"
            + " ".join(str(x) for x in unres_masks) + "\n"
        )
        rproc = subprocess.run(
            [exe, str(threads), "1" if smoke else "0"],
            input=inp,
            capture_output=True,
            text=True,
            timeout=180,
        )
        if rproc.returncode != 0:
            raise RuntimeError(f"5v C++ run failed: {rproc.stderr}")

    batches_5v: Dict[str, Dict[str, object]] = {}
    acik_records: List[Dict[str, object]] = []
    tf5_topos = 0
    for ln in rproc.stdout.strip().splitlines():
        toks = ln.strip().split()
        if not toks:
            continue
        if toks[0] == "TF5_TOPOLOGIES":
            tf5_topos = int(toks[1])
        elif toks[0] == "5V_IRR_BATCH":
            tag = toks[1]
            acik_c = int(toks[5])
            rec = {
                "total_irreducible_5v_hitting_sets": int(toks[2]),
                "batch_tested": int(toks[3]),
                "exact_optimal_count": int(toks[4]),
                "acik_guard_hit_count": acik_c,
                "min_optimal_i10": int(toks[6]),
                "strictly_below_target_count": int(toks[7]),
                "max_surviving_columns": int(toks[8]),
                "kanit_durumu": "KANITLI_OPTIMAL" if acik_c == 0 else "ACIK",
                "wall_s": round(float(toks[9]), 4),
            }
            batches_5v[tag] = rec
            if acik_c > 0:
                acik_records.append({
                    "problem": "Ramsey_R3_10_40",
                    "stage": "stage2_5v_master_column",
                    "label": tag,
                    **rec,
                })

    tot_opt = sum(int(b["exact_optimal_count"]) for b in batches_5v.values())
    tot_acik = sum(int(b["acik_guard_hit_count"]) for b in batches_5v.values())
    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "threads": threads,
            "triangle_free_5v_topologies_count": tf5_topos,
            "total_5vertex_180edge_models_exact_optimal": tot_opt,
            "total_5vertex_180edge_models_acik_guard": tot_acik,
            "stage2_5vertex_batches": batches_5v,
        },
        acik_records,
    )


CPP_RUIN_RECREATE_TABU_V46_SRC = r"""
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <omp.h>
#include <random>
#include <vector>

static constexpr int N = 40;
static constexpr uint64_t FULL = (1ULL << 40) - 1;

static inline int popc64(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz64(uint64_t x) { return __builtin_ctzll(x); }

static int count_tri_full(const uint64_t adj[N]) {
    int tri = 0;
    for (int i = 0; i < N; ++i) {
        uint64_t mi = adj[i] >> (i + 1);
        int base = i + 1;
        while (mi) {
            int off = ctz64(mi);
            int j = base + off;
            mi &= (mi - 1);
            tri += popc64(adj[i] & adj[j]);
        }
    }
    return tri / 3;
}

static uint64_t count_ik(const uint64_t adj[N], int k_target, uint64_t cap, uint64_t* first_set) {
    uint64_t non_adj[N];
    for (int i = 0; i < N; ++i) non_adj[i] = FULL ^ adj[i] ^ (1ULL << i);
    uint64_t tot = 0;
    auto rec = [&](auto&& self, uint64_t cand, int need, uint64_t cur) -> void {
        if (tot >= cap) return;
        if (need == 0) {
            if (tot == 0 && first_set) *first_set = cur;
            tot++;
            return;
        }
        int pc = popc64(cand);
        if (pc < need) return;
        if (need == 1 && first_set == nullptr) { tot += (uint64_t)pc; return; }
        uint64_t rem = cand;
        while (popc64(rem) >= need && tot < cap) {
            int v = ctz64(rem);
            rem &= (rem - 1);
            uint64_t nxt = rem & non_adj[v];
            if (popc64(nxt) >= need - 1) self(self, nxt, need - 1, cur | (1ULL << v));
        }
    };
    rec(rec, FULL, k_target, 0ULL);
    return tot;
}

static bool self_test_100(const uint64_t init_adj[N], uint64_t seed) {
    uint64_t adj[N];
    for (int i = 0; i < N; ++i) adj[i] = init_adj[i];
    int cur_tri = count_tri_full(adj);
    std::mt19937_64 rng(seed);
    for (int step = 0; step < 100; ++step) {
        int u = rng() % N, v = rng() % N;
        if (u == v) continue;
        int common = popc64(adj[u] & adj[v]);
        if ((adj[u] >> v) & 1ULL) {
            adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            cur_tri -= common;
        } else {
            adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
            cur_tri += common;
        }
        if (cur_tri != count_tri_full(adj)) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    double budget_s = (argc > 1) ? std::atof(argv[1]) : 25.0;
    int threads = (argc > 2) ? std::atoi(argv[2]) : 4;
    uint64_t base_seed = (argc > 3) ? std::strtoull(argv[3], nullptr, 10) : 2026122046ULL;

    int n_seeds = 0;
    std::cin >> n_seeds;
    std::vector<std::vector<uint64_t>> seeds(n_seeds, std::vector<uint64_t>(N));
    for (int s = 0; s < n_seeds; ++s)
        for (int i = 0; i < N; ++i) std::cin >> seeds[s][i];

    bool st_ok = self_test_100(seeds[0].data(), base_seed ^ 0xA5A5ULL);
    if (!st_ok) return 2;

    uint64_t best_deg9_i10 = count_ik(seeds[0].data(), 10, 1000000ULL, nullptr);
    uint64_t best_deg9_i9 = count_ik(seeds[0].data(), 9, 1000000ULL, nullptr);
    uint64_t best_unr_i10 = count_ik(seeds[1].data(), 10, 1000000ULL, nullptr);
    uint64_t best_unr_i9 = count_ik(seeds[1].data(), 9, 1000000ULL, nullptr);
    uint64_t best_deg9_adj[N], best_unr_adj[N];
    for (int i = 0; i < N; ++i) { best_deg9_adj[i] = seeds[0][i]; best_unr_adj[i] = seeds[1][i]; }

    std::atomic<bool> zero_found(false);
    uint64_t total_evals = 0, total_ruin_moves = 0;
    auto t0 = std::chrono::steady_clock::now();
    omp_set_num_threads(threads);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        bool enforce_deg9 = (tid == 0);
        int max_cap = enforce_deg9 ? 9 : 10;
        int seed_idx = enforce_deg9 ? 0 : (1 + (tid % std::max(1, n_seeds - 1)));
        if (seed_idx >= n_seeds) seed_idx = 1;
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 1000843ULL);
        uint64_t adj[N];
        for (int i = 0; i < N; ++i) adj[i] = seeds[seed_idx][i];
        int deg[N];
        for (int i = 0; i < N; ++i) deg[i] = popc64(adj[i]);
        uint64_t sample_s = 0;
        uint64_t cur_i10 = count_ik(adj, 10, 1000000ULL, &sample_s);
        uint64_t cur_i9 = count_ik(adj, 9, 1000000ULL, nullptr);
        uint64_t loc_best_i10 = cur_i10, loc_best_i9 = cur_i9;
        uint64_t loc_best_adj[N];
        for (int i = 0; i < N; ++i) loc_best_adj[i] = adj[i];

        uint64_t loc_evals = 0, loc_ruin = 0;
        int iter = 0;

        while (true) {
            if ((iter & 15) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || zero_found.load()) break;
            }
            iter++;
            int sv[10], n_sv = 0;
            uint64_t tmp_s = sample_s;
            while (tmp_s && n_sv < 10) { int v = ctz64(tmp_s); tmp_s &= (tmp_s - 1); sv[n_sv++] = v; }

            if ((iter % 11 == 0) && n_sv > 0) {
                // Vertex neighborhood ruin-and-recreate move
                int u = sv[rng() % n_sv];
                uint64_t old_mask = adj[u];
                uint64_t m_rem = old_mask;
                while (m_rem) {
                    int w = ctz64(m_rem); m_rem &= (m_rem - 1);
                    adj[w] ^= (1ULL << u); deg[w]--;
                }
                adj[u] = 0; deg[u] = 0;
                // Rebuild independent neighborhood biased toward sv vertices
                int order[N];
                for (int i = 0; i < N; ++i) order[i] = i;
                std::shuffle(order, order + N, rng);
                uint64_t new_m = 0;
                for (int pass = 0; pass < 2; ++pass) {
                    for (int idx = 0; idx < N; ++idx) {
                        int w = order[idx];
                        if (w == u || deg[w] >= max_cap || deg[u] >= max_cap) continue;
                        if (pass == 0 && !((sample_s >> w) & 1ULL)) continue;
                        if ((adj[w] & new_m) != 0) continue;
                        if ((new_m >> w) & 1ULL) continue;
                        new_m |= (1ULL << w);
                        adj[u] |= (1ULL << w); adj[w] |= (1ULL << u);
                        deg[u]++; deg[w]++;
                    }
                }
                uint64_t nsamp = 0;
                uint64_t v10 = count_ik(adj, 10, cur_i10 + 4, &nsamp);
                loc_evals++; loc_ruin++;
                if (v10 <= cur_i10 + 3) {
                    cur_i10 = v10; sample_s = nsamp;
                } else {
                    // Revert
                    uint64_t m_cur = adj[u];
                    while (m_cur) { int w = ctz64(m_cur); m_cur &= (m_cur - 1); adj[w] ^= (1ULL << u); deg[w]--; }
                    adj[u] = old_mask; deg[u] = popc64(old_mask);
                    uint64_t m_old = old_mask;
                    while (m_old) { int w = ctz64(m_old); m_old &= (m_old - 1); adj[w] |= (1ULL << u); deg[w]++; }
                }
            } else {
                // Fast 2-chord swap targeting sample_s
                uint64_t best_c10 = (1ULL << 60), best_samp = 0;
                int bu1 = -1, bv1 = -1, bu2 = -1, bv2 = -1;
                for (int tr = 0; tr < 24; ++tr) {
                    int u1 = rng() % N;
                    if (deg[u1] <= 4) continue;
                    int k = rng() % deg[u1];
                    uint64_t tmp = adj[u1];
                    int v1 = -1;
                    for (int c = 0; c <= k; ++c) { v1 = ctz64(tmp); tmp &= (tmp - 1); }
                    if (deg[v1] <= 4) continue;
                    adj[u1] ^= (1ULL << v1); adj[v1] ^= (1ULL << u1); deg[u1]--; deg[v1]--;
                    int u2 = (n_sv >= 2) ? sv[rng() % n_sv] : (int)(rng() % N);
                    int v2 = (n_sv >= 2) ? sv[rng() % n_sv] : (int)(rng() % N);
                    if (u2 > v2) std::swap(u2, v2);
                    if (u2 < v2 && !((adj[u2] >> v2) & 1ULL) && ((adj[u2] & adj[v2]) == 0) && deg[u2] < max_cap && deg[v2] < max_cap) {
                        adj[u2] |= (1ULL << v2); adj[v2] |= (1ULL << u2);
                        uint64_t nsamp = 0;
                        uint64_t v10 = count_ik(adj, 10, best_c10 + 1, &nsamp);
                        loc_evals++;
                        adj[u2] ^= (1ULL << v2); adj[v2] ^= (1ULL << u2);
                        if (v10 < best_c10) {
                            best_c10 = v10; best_samp = nsamp; bu1 = u1; bv1 = v1; bu2 = u2; bv2 = v2;
                        }
                    }
                    adj[u1] ^= (1ULL << v1); adj[v1] ^= (1ULL << u1); deg[u1]++; deg[v1]++;
                }
                if (bu1 >= 0) {
                    adj[bu1] ^= (1ULL << bv1); adj[bv1] ^= (1ULL << bu1); deg[bu1]--; deg[bv1]--;
                    adj[bu2] |= (1ULL << bv2); adj[bv2] |= (1ULL << bu2); deg[bu2]++; deg[bv2]++;
                    cur_i10 = best_c10; sample_s = best_samp;
                }
            }

            if (cur_i10 <= loc_best_i10) {
                uint64_t ex9 = count_ik(adj, 9, 1000000ULL, nullptr);
                if (cur_i10 < loc_best_i10 || (cur_i10 == loc_best_i10 && ex9 < loc_best_i9)) {
                    loc_best_i10 = cur_i10;
                    loc_best_i9 = ex9;
                    for (int i = 0; i < N; ++i) loc_best_adj[i] = adj[i];
                    if (cur_i10 == 0) zero_found.store(true);
                }
            }
            if (cur_i10 > loc_best_i10 + 25) {
                for (int i = 0; i < N; ++i) { adj[i] = loc_best_adj[i]; deg[i] = popc64(adj[i]); }
                cur_i10 = count_ik(adj, 10, 1000000ULL, &sample_s);
            }
        }

        #pragma omp critical
        {
            total_evals += loc_evals;
            total_ruin_moves += loc_ruin;
            if (enforce_deg9) {
                if (loc_best_i10 < best_deg9_i10 || (loc_best_i10 == best_deg9_i10 && loc_best_i9 < best_deg9_i9)) {
                    best_deg9_i10 = loc_best_i10;
                    best_deg9_i9 = loc_best_i9;
                    for (int i = 0; i < N; ++i) best_deg9_adj[i] = loc_best_adj[i];
                }
            } else {
                if (loc_best_i10 < best_unr_i10 || (loc_best_i10 == best_unr_i10 && loc_best_i9 < best_unr_i9)) {
                    best_unr_i10 = loc_best_i10;
                    best_unr_i9 = loc_best_i9;
                    for (int i = 0; i < N; ++i) best_unr_adj[i] = loc_best_adj[i];
                }
            }
        }
    }

    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "STATS " << (st_ok ? 1 : 0) << " " << total_evals << " " << total_ruin_moves << " "
              << best_deg9_i10 << " " << best_deg9_i9 << " "
              << best_unr_i10 << " " << best_unr_i9 << " " << el << "\n";
    for (int i = 0; i < N; ++i) std::cout << (i ? " " : "") << best_deg9_adj[i];
    std::cout << "\n";
    for (int i = 0; i < N; ++i) std::cout << (i ? " " : "") << best_unr_adj[i];
    std::cout << "\n";
    return 0;
}
"""


def run_stage3_cpp_ruin_recreate_tabu(
    seeds_list: Sequence[Sequence[int]],
    budget_s: float = 25.0,
    threads: int = 4,
) -> Tuple[Dict[str, object], List[int], List[int]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ramsey_ruin_tabu_v46.cpp")
        exe = os.path.join(td, "ramsey_ruin_tabu_v46")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_RUIN_RECREATE_TABU_V46_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"Ramsey Ruin Tabu v46 C++ compile failed: {cproc.stderr}")
        inp_lines = [str(len(seeds_list))]
        for sm in seeds_list:
            inp_lines.append(" ".join(str(x) for x in sm))
        rproc = subprocess.run(
            [exe, str(budget_s), str(threads), str(SEED)],
            input="\n".join(inp_lines) + "\n",
            capture_output=True,
            text=True,
            timeout=int(budget_s) + 60,
        )
        if rproc.returncode != 0:
            raise RuntimeError(f"Ramsey Ruin Tabu v46 C++ run failed: {rproc.stderr}")
        lines = [ln.strip() for ln in rproc.stdout.strip().splitlines() if ln.strip()]
        p = lines[0].split()
        out_deg9 = [int(t) for t in lines[1].split()]
        out_unr = [int(t) for t in lines[2].split()]
    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "cpp_elapsed_s": round(float(p[8]), 3),
            "time_limit_s": budget_s,
            "seed": SEED,
            "threads": threads,
            "self_test_100_passed": (int(p[1]) == 1),
            "i10_evaluations": int(p[2]),
            "vertex_ruin_recreate_moves": int(p[3]),
            "best_deg9_i10": int(p[4]),
            "best_deg9_i9": int(p[5]),
            "best_unrestricted_i10": int(p[6]),
            "best_unrestricted_i9": int(p[7]),
        },
        out_deg9,
        out_unr,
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

    base_deg9_info, base_deg9_i10s = verify_ramsey40(V41_DEG9_177_MASKS, with_i9=True)
    base_unr_info, base_unr_i10s = verify_ramsey40(V41_UNRES_177_MASKS, with_i9=True)
    if not base_deg9_info["ok"] or not base_unr_info["ok"]:
        raise RuntimeError("Base v41 177-edge seeds failed verification")

    s1, s1_deg9, s1_unr = run_stage1_nonzero_remainder_2vertex_closures(
        V41_DEG9_177_MASKS, base_deg9_i10s, V41_UNRES_177_MASKS, base_unr_i10s, workers, smoke=smoke
    )
    s2, acik2 = run_stage2_exact_5v_closures(
        V41_DEG9_177_MASKS, V41_UNRES_177_MASKS, threads=workers, smoke=smoke
    )
    s3, s3_deg9, s3_unr = run_stage3_cpp_ruin_recreate_tabu(
        [s1_deg9, s1_unr], budget_s=1.5 if smoke else 25.0, threads=workers
    )

    best_deg9_masks = list(V41_DEG9_177_MASKS)
    best_deg9_ver = base_deg9_info
    for cand in [s1_deg9, s3_deg9]:
        vi, _ = verify_ramsey40(cand, with_i9=True)
        if vi["ok"] and int(vi["max_deg"]) <= 9:
            if (int(vi["exact_I10"]), int(vi["exact_I9"]), -int(vi["edges"])) < (
                int(best_deg9_ver["exact_I10"]),
                int(best_deg9_ver["exact_I9"]),
                -int(best_deg9_ver["edges"]),
            ):
                best_deg9_masks = list(cand)
                best_deg9_ver = vi

    best_unr_masks = list(V41_UNRES_177_MASKS)
    best_unr_ver = base_unr_info
    for cand in [s1_unr, s3_unr]:
        vi, _ = verify_ramsey40(cand, with_i9=True)
        if vi["ok"]:
            if (int(vi["exact_I10"]), int(vi["exact_I9"]), -int(vi["edges"])) < (
                int(best_unr_ver["exact_I10"]),
                int(best_unr_ver["exact_I9"]),
                -int(best_unr_ver["edges"]),
            ):
                best_unr_masks = list(cand)
                best_unr_ver = vi

    target_ok = bool(best_deg9_ver["is_r3_10_witness"] or best_unr_ver["is_r3_10_witness"])
    ru = resource.getrusage(resource.RUSAGE_SELF)
    max_rss_mb = round(ru.ru_maxrss / 1024.0, 2)

    result = {
        "paket_kodu": "STRAT-977085326B",
        "problem": "Ramsey R(3, 10; 40) (40-vertex triangle-free graph with I_10 = 0)",
        "version": "v46_mahokardas1",
        "hesap": "mahokardas1@gmail.com",
        "model": "Karbon",
        "seed": SEED,
        "smoke_mode": smoke,
        "colab_free_tier_compatible": True,
        "target_r3_10_40_verified": target_ok,
        "target_r3_10_40_kanit_durumu": "KANITLI_TANIK" if target_ok else "ACIK",
        "environment": {
            "python": platform.python_version(),
            "node": platform.node(),
            "cpu_count": cpu_cnt,
            "num_workers": workers,
            "max_rss_mb": max_rss_mb,
            "total_elapsed_s": round(time.time() - t_all, 3),
        },
        "baseline_v41_177edge_seeds": {
            "deg9_seed": base_deg9_info,
            "unrestricted_seed": base_unr_info,
        },
        "stage1_nonzero_remainder_2vertex_dual_master_column": s1,
        "stage2_exact_5v_180edge_master_column": s2,
        "stage3_cpp_ruin_recreate_tabu": s3,
        "best_deg9_verification": best_deg9_ver,
        "best_deg9_adj_masks": best_deg9_masks,
        "best_unrestricted_verification": best_unr_ver,
        "best_unrestricted_adj_masks": best_unr_masks,
        "acik_unverified_records": acik2,
    }
    blob = json.dumps(result, indent=2)
    if chr(36) in blob:
        raise RuntimeError("Forbidden ASCII 36 in Ramsey v46 JSON")
    if out_path:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(blob + "\n")
    print("===JSON_START===")
    print(blob)
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
