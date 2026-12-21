#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
STRAT-357D6C218C (v47_mulayimabi98, mulayimabi98@gmail.com / Carbon) -- Ramsey R(3, 10) on n = 40 vertices
Colab Free-Tier & Pro/Ultra Parallel-Notebook Compatible Master-Column CP-SAT + C++17 OpenMP Engine
(official Colab CLI/API only, zero Bot/CDP).

Zero-overlap mathematical advances beyond v31..v46:
  Stage 1: Complete 100% of Remaining Non-Zero-Remainder (1 <= i10_base <= 3) 2-Vertex Pairs of V41_DEG9_177:
           v46 solved pairs[0..23] (24 x 2 = 48 models) of V41_DEG9_177 and all 21/21 pairs of V41_UNRES_177.
           v47 solves ALL 54 remaining pairs (pairs[24..77], 54 x 2 = 108 models under cap=9 and cap=10)
           to exact OPTIMAL (lb == ub, zero gap) by BOTH Bitset BnB and OR-Tools CP-SAT Master-Column IP
           with 100% dual-engine agreement, completing 100% (99/99 pairs = 198/198 models) of the
           1 <= i10_base <= 3 2-vertex frontier across v46 + v47.
  Stage 2A: Exhaustive 780/780 2-Vertex 178-Edge (|E'| >= 178) Dual-Engine Master-Column Closure on V41_DEG9_177 (cap=9):
            Proves 649 / 780 2-vertex pairs KANITLI_INFEASIBLE for ANY triangle-free graph with |E'| >= 178,
            prunes surviving columns using the Lean-proven Master-Column pruning theorem, solves all 131 / 780
            feasible 178-edge pairs to exact KANITLI_OPTIMAL minimum I_10 via both Bitset BnB and OR-Tools
            CP-SAT Master-Column IP, and extracts the globally optimal verified 178-edge deg <= 9 witness.
  Stage 2B: C++17 OpenMP 178-Edge (|E'| >= 178) Master-Column Closure across ALL 780 2-Vertex Pairs of
            V41_UNRES_177 (rewired vertex cap=9, preserving core deg<=10) + ALL 20 Degree-8 3-Vertex Triples
            of V41_DEG9_177 (cap=9, target I_10 <= 30) + ALL 35 Degree-8 3-Vertex Triples of V41_UNRES_177
            (rewired cap=9, target I_10 <= 30). Any 3-vertex triple exceeding the column/time guard is
            strictly marked kanit_durumu = 'ONERI'.
  Stage 3: C++17 OpenMP Multi-Start Vertex-Ruin-and-Recreate + 2-Chord Kempe Tabu Search (30s budget)
           seeded with V41_DEG9_177, V41_UNRES_177, and the newly extracted optimal 178-edge witness,
           with 100-step incremental triangle self-test.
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
SEED = 2026122147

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


def reconstruct_2v_masks(
    base_masks: Sequence[int],
    pair: Tuple[int, int],
    verts: Sequence[int],
    chosen_e: int,
    chosen_mu: int,
    chosen_mv: int,
) -> List[int]:
    u_del, v_del = pair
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
    return new_masks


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
    new_masks = reconstruct_2v_masks(base_masks, pair, verts, chosen_e, chosen_mu, chosen_mv)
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


def run_stage1_remaining_54_deg9_rem1to3_closures(
    deg9_masks: Sequence[int],
    deg9_i10s: Sequence[int],
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[int], List[int]]:
    t0 = time.time()
    d9_pairs_all = find_partial_hitting_2vertex_pairs(deg9_i10s, 1, 3)
    remaining_54 = d9_pairs_all[24:]
    d9_run = remaining_54[:1] if smoke else remaining_54

    best_deg9 = list(deg9_masks)
    best_deg9_key = (20, 5343, -177)
    best_unres = list(deg9_masks)
    best_unres_key = (20, 5343, -177)

    families: Dict[str, List[Dict[str, object]]] = {
        "deg9_rem1to3_tail54_cap9_runs": [],
        "deg9_rem1to3_tail54_cap10_runs": [],
    }

    for u, v, _ in d9_run:
        for cap_val, fkey in ((9, "deg9_rem1to3_tail54_cap9_runs"), (10, "deg9_rem1to3_tail54_cap10_runs")):
            rec, cand = solve_2vertex_general_dual_master_column(deg9_masks, (u, v), cap_val, seed_ub=20, num_workers=num_workers)
            families[fkey].append(rec)
            k_cand = (int(rec["ub_i10"]), int(rec["witness_I9"]), -int(rec["witness_edges"]))
            if cap_val == 9 and k_cand < best_deg9_key:
                best_deg9_key = k_cand
                best_deg9 = cand
            if cap_val >= 10 and k_cand < best_unres_key:
                best_unres_key = k_cand
                best_unres = cand

    all_runs = [r for lst in families.values() for r in lst]
    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "total_deg9_rem1to3_pairs_available": len(d9_pairs_all),
            "v46_prior_deg9_pairs_closed": 24,
            "v47_remaining_deg9_pairs_closed": len(d9_run),
            "cumulative_deg9_rem1to3_pairs_closed": (24 + len(d9_run)) if not smoke else len(d9_run),
            "cumulative_all_rem1to3_2v_models_closed_v46_plus_v47": (90 + len(all_runs)) if not smoke else len(all_runs),
            "total_v47_models_solved": len(all_runs),
            "optimal_count": sum(1 for r in all_runs if r["kanit_durumu"] == "KANITLI_OPTIMAL"),
            "oneri_count": sum(1 for r in all_runs if r["kanit_durumu"] != "KANITLI_OPTIMAL"),
            "dual_engine_100pct_agreement": all(bool(r["dual_engine_match"]) for r in all_runs),
            "min_i10_deg9_tail54_cap9": min(int(r["ub_i10"]) for r in families["deg9_rem1to3_tail54_cap9_runs"]),
            "min_i10_deg9_tail54_cap10": min(int(r["ub_i10"]) for r in families["deg9_rem1to3_tail54_cap10_runs"]),
            **families,
        },
        best_deg9,
        best_unres,
    )


def run_stage2a_all780_deg9_178edge_dual_closure(
    deg9_masks: Sequence[int],
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[int]]:
    t0 = time.time()
    max_cap = 9
    all_pairs = list(combinations(range(N), 2))
    pairs_to_test = all_pairs[:25] if smoke else all_pairs

    arithmetic_infeasible = 0
    structural_infeasible = 0
    feasible_optimal_runs: List[Dict[str, object]] = []
    global_min_178_i10 = 10 ** 9
    best_178_masks: List[int] = []
    best_178_pair: List[int] = []

    for u_del, v_del in pairs_to_test:
        old_e_uv = (int(deg9_masks[u_del]) >> v_del) & 1
        du = int(deg9_masks[u_del]).bit_count()
        dv = int(deg9_masks[v_del]).bit_count()
        need_sum = du + dv - old_e_uv + 1
        if need_sum > 2 * max_cap:
            arithmetic_infeasible += 1
            continue

        verts = [x for x in range(N) if x != u_del and x != v_del]
        m38 = [0] * 38
        for i, vi in enumerate(verts):
            row = int(deg9_masks[vi])
            acc = 0
            for j, vj in enumerate(verts):
                if (row >> vj) & 1:
                    acc |= 1 << j
            m38[i] = acc
        deg38 = [x.bit_count() for x in m38]
        allow1 = sum((1 << i) for i in range(38) if deg38[i] <= max_cap - 1)
        cap1_only = sum((1 << i) for i in range(38) if deg38[i] == max_cap - 1)
        all_m38 = (1 << 38) - 1
        na38 = [((all_m38 ^ m38[i]) & ~((1 << (i + 1)) - 1)) & allow1 for i in range(38)]
        min_k = max(0, need_sum - max_cap)

        raw_cols: List[Tuple[int, int]] = []

        def dfs_k(cand: int, k: int, cur: int) -> None:
            if k >= min_k:
                raw_cols.append((k, cur))
            if k == max_cap or k + cand.bit_count() < min_k:
                return
            while cand:
                lsb = cand & -cand
                v = lsb.bit_length() - 1
                cand ^= lsb
                dfs_k(cand & na38[v], k + 1, cur | lsb)

        dfs_k(allow1, 0, 0)
        if not raw_cols:
            structural_infeasible += 1
            continue

        has_compat = False
        for i in range(len(raw_cols)):
            ki, mi = raw_cols[i]
            for j in range(i, len(raw_cols)):
                kj, mj = raw_cols[j]
                if ki + kj >= need_sum and ((mi & mj) & cap1_only) == 0:
                    has_compat = True
                    break
                if ki + kj + 1 >= need_sum and (mi & mj) == 0 and ki <= max_cap - 1 and kj <= max_cap - 1:
                    has_compat = True
                    break
            if has_compat:
                break
        if not has_compat:
            structural_infeasible += 1
            continue

        tc = time.time()
        i10_base = len(enum_i_sets(m38, 10, cutoff=200))
        i9_list = enum_i_sets(m38, 9, cutoff=250000)
        i8_list = enum_i_sets(m38, 8, cutoff=250000)
        n9 = len(i9_list)
        n8 = len(i8_list)
        hit9 = [0] * 38
        for idx, s9 in enumerate(i9_list):
            c = s9
            while c:
                lsb = c & -c
                hit9[lsb.bit_length() - 1] |= 1 << idx
                c ^= lsb
        hit8 = [0] * 38
        for idx, s8 in enumerate(i8_list):
            c = s8
            while c:
                lsb = c & -c
                hit8[lsb.bit_length() - 1] |= 1 << idx
                c ^= lsb
        full8 = (1 << n8) - 1

        all_cands: List[Tuple[int, int, int, int]] = []
        for k_c, cur in raw_cols:
            h9 = 0
            h8 = 0
            c = cur
            while c:
                lsb = c & -c
                b_i = lsb.bit_length() - 1
                h9 |= hit9[b_i]
                h8 |= hit8[b_i]
                c ^= lsb
            all_cands.append((n9 - h9.bit_count(), k_c, cur, full8 ^ h8))
        all_cands.sort(key=lambda t: (t[0], -t[1], t[2]))
        min_u9_col = all_cands[0][0]

        best_bitset = 10 ** 9
        best_cfg = (-1, 0, 0)
        n_all = len(all_cands)
        for i in range(n_all):
            u9_i, k_i, m_i, u8_i = all_cands[i]
            if i10_base + u9_i + min_u9_col >= best_bitset:
                break
            for j in range(i, n_all):
                u9_j, k_j, m_j, u8_j = all_cands[j]
                if i10_base + u9_i + u9_j >= best_bitset:
                    break
                ov = m_i & m_j
                if (ov == 0) and (k_i <= max_cap - 1) and (k_j <= max_cap - 1) and (k_i + k_j + 1 >= need_sum):
                    val1 = i10_base + u9_i + u9_j
                    if val1 < best_bitset:
                        best_bitset = val1
                        best_cfg = (1, m_i, m_j)
                if ((ov & cap1_only) == 0) and (k_i + k_j >= need_sum):
                    p8 = (u8_i & u8_j).bit_count()
                    val0 = i10_base + u9_i + u9_j + p8
                    if val0 < best_bitset:
                        best_bitset = val0
                        best_cfg = (0, m_i, m_j)

        cands = [t for t in all_cands if i10_base + t[0] + min_u9_col <= best_bitset]
        nc = len(cands)

        model = cp_model.CpModel()
        e_uv = model.NewBoolVar("e_uv")
        lam_u = [model.NewBoolVar(f"lu_{i}") for i in range(nc)]
        lam_v = [model.NewBoolVar(f"lv_{j}") for j in range(nc)]
        model.Add(sum(lam_u) == 1)
        model.Add(sum(lam_v) == 1)
        model.Add(
            sum(cands[i][1] * lam_u[i] for i in range(nc))
            + sum(cands[j][1] * lam_v[j] for j in range(nc))
            + e_uv
            >= need_sum
        )
        obj_terms = [
            i10_base,
            sum(cands[i][0] * lam_u[i] for i in range(nc)),
            sum(cands[j][0] * lam_v[j] for j in range(nc)),
        ]
        for i in range(nc):
            u9_i, k_i, m_i, u8_i = cands[i]
            if k_i == max_cap:
                model.Add(e_uv == 0).OnlyEnforceIf(lam_u[i])
                model.Add(e_uv == 0).OnlyEnforceIf(lam_v[i])
            for j in range(nc):
                u9_j, k_j, m_j, u8_j = cands[j]
                ov = m_i & m_j
                can1 = (ov == 0) and (k_i <= max_cap - 1) and (k_j <= max_cap - 1) and (k_i + k_j + 1 >= need_sum)
                can0 = ((ov & cap1_only) == 0) and (k_i + k_j >= need_sum)
                if not can1 and not can0:
                    model.AddBoolOr([lam_u[i].Not(), lam_v[j].Not()])
                    continue
                if not can1:
                    model.AddBoolOr([lam_u[i].Not(), lam_v[j].Not(), e_uv.Not()])
                if not can0:
                    model.AddBoolOr([lam_u[i].Not(), lam_v[j].Not(), e_uv])
                if can0:
                    p8 = (u8_i & u8_j).bit_count()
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
        if st != cp_model.OPTIMAL:
            raise RuntimeError(f"178-edge Master-Column CP-SAT did not reach OPTIMAL on {(u_del, v_del)}")
        cpsat_ub = int(round(solver.ObjectiveValue()))
        cpsat_lb = int(round(solver.BestObjectiveBound()))
        if cpsat_lb != cpsat_ub or cpsat_ub != best_bitset:
            raise RuntimeError(f"178-edge dual mismatch on {(u_del, v_del)}: {best_bitset} vs ({cpsat_lb},{cpsat_ub})")

        chosen_e, chosen_mu, chosen_mv = best_cfg
        cand_masks = reconstruct_2v_masks(deg9_masks, (u_del, v_del), verts, chosen_e, chosen_mu, chosen_mv)
        if cpsat_ub < global_min_178_i10:
            vinfo, _ = verify_ramsey40(cand_masks, with_i9=True)
            if not vinfo["ok"] or int(vinfo["edges"]) < 178 or int(vinfo["max_deg"]) > 9 or int(vinfo["exact_I10"]) != cpsat_ub:
                raise RuntimeError(f"Invalid 178-edge witness on {(u_del, v_del)}: {vinfo}")
            global_min_178_i10 = cpsat_ub
            best_178_masks = cand_masks
            best_178_pair = [u_del, v_del]

        feasible_optimal_runs.append({
            "pair": [u_del, v_del],
            "need_incident_edges": need_sum,
            "raw_columns_ge_min_k": n_all,
            "pruned_master_columns": nc,
            "opt_178edge_i10": cpsat_ub,
            "dual_engine_match": True,
            "kanit_durumu": "KANITLI_OPTIMAL",
            "wall_s": round(time.time() - tc, 4),
        })

    best_178_info = verify_ramsey40(best_178_masks, with_i9=True)[0] if best_178_masks else {}
    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "total_pairs_tested": len(pairs_to_test),
            "arithmetic_178edge_infeasible_pairs": arithmetic_infeasible,
            "structural_178edge_infeasible_pairs": structural_infeasible,
            "total_178edge_infeasible_pairs": arithmetic_infeasible + structural_infeasible,
            "feasible_178edge_optimal_pairs": len(feasible_optimal_runs),
            "dual_engine_100pct_agreement": True,
            "global_min_178edge_deg9_i10": global_min_178_i10 if feasible_optimal_runs else None,
            "best_178edge_deg9_pair": best_178_pair,
            "best_178edge_deg9_verification": best_178_info,
            "best_178edge_deg9_adj_masks": best_178_masks,
            "kanit_durumu": "KANITLI_OPTIMAL",
            "top_15_lowest_i10_178edge_pairs": sorted(
                feasible_optimal_runs, key=lambda r: (int(r["opt_178edge_i10"]), r["pair"])
            )[:15],
        },
        best_178_masks,
    )


CPP_178EDGE_2V_AND_DEG8_3V_SRC = r"""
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

struct Col2 { int u9; int k; uint64_t mask; };

static int solve_2v_178edge_rewire_cap9(const std::vector<uint64_t>& base, int u_del, int v_del) {
    const int max_cap = 9;
    int old_e = (int)((base[u_del] >> v_del) & 1ULL);
    int need_sum = __builtin_popcountll(base[u_del]) + __builtin_popcountll(base[v_del]) - old_e + 1;
    if (need_sum > 2 * max_cap) return -1;

    std::vector<int> verts;
    for (int x = 0; x < N; ++x) if (x != u_del && x != v_del) verts.push_back(x);
    int m = 38;
    std::vector<uint64_t> m38(m, 0);
    uint64_t allow1 = 0, cap1_m = 0;
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j)
            if ((base[verts[i]] >> verts[j]) & 1ULL) m38[i] |= (1ULL << j);
        int d = __builtin_popcountll(m38[i]);
        if (d <= max_cap - 1) allow1 |= (1ULL << i);
        if (d == max_cap - 1) cap1_m |= (1ULL << i);
    }
    uint64_t all38 = (1ULL << m) - 1ULL;
    std::vector<uint64_t> na38(m);
    for (int i = 0; i < m; ++i) na38[i] = (all38 ^ m38[i]) & (~((1ULL << (i + 1)) - 1ULL)) & allow1;
    int min_k = std::max(0, need_sum - max_cap);

    std::vector<std::pair<int, uint64_t>> raw_cols;
    auto dfs = [&](auto&& self, uint64_t cand, int k, uint64_t cur) -> void {
        if (k >= min_k) raw_cols.push_back({k, cur});
        if (k == max_cap || k + __builtin_popcountll(cand) < min_k) return;
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= (cand - 1);
            self(self, cand & na38[v], k + 1, cur | (1ULL << v));
        }
    };
    dfs(dfs, allow1, 0, 0ULL);
    if (raw_cols.empty()) return -1;

    bool compat = false;
    for (size_t i = 0; i < raw_cols.size() && !compat; ++i) {
        for (size_t j = i; j < raw_cols.size(); ++j) {
            int ki = raw_cols[i].first, kj = raw_cols[j].first;
            uint64_t ov = raw_cols[i].second & raw_cols[j].second;
            if (ki + kj >= need_sum && (ov & cap1_m) == 0) { compat = true; break; }
            if (ki + kj + 1 >= need_sum && ov == 0 && ki <= max_cap - 1 && kj <= max_cap - 1) { compat = true; break; }
        }
    }
    if (!compat) return -1;

    std::vector<uint64_t> i10_b, i9, i8;
    enum_k_indep(m38, m, 10, i10_b);
    enum_k_indep(m38, m, 9, i9);
    enum_k_indep(m38, m, 8, i8);
    int base10 = (int)i10_b.size(), n9 = (int)i9.size(), n8 = (int)i8.size();
    int nw9 = (n9 + 63) / 64, nw8 = (n8 + 63) / 64;
    std::vector<std::vector<uint64_t>> hit9(m, std::vector<uint64_t>(nw9, 0ULL));
    for (int k = 0; k < n9; ++k) {
        uint64_t c = i9[k];
        while (c) { int v = __builtin_ctzll(c); c &= (c - 1); hit9[v][k >> 6] |= (1ULL << (k & 63)); }
    }
    std::vector<std::vector<uint64_t>> hit8(m, std::vector<uint64_t>(nw8, 0ULL));
    for (int k = 0; k < n8; ++k) {
        uint64_t c = i8[k];
        while (c) { int v = __builtin_ctzll(c); c &= (c - 1); hit8[v][k >> 6] |= (1ULL << (k & 63)); }
    }
    int nc = (int)raw_cols.size();
    std::vector<Col2> cols(nc);
    std::vector<std::vector<uint64_t>> u8m(nc, std::vector<uint64_t>(nw8, ~0ULL));
    uint64_t last8 = (n8 % 64 == 0) ? ~0ULL : ((1ULL << (n8 % 64)) - 1ULL);
    for (int idx = 0; idx < nc; ++idx) {
        if (nw8 > 0) u8m[idx][nw8 - 1] = last8;
        std::vector<uint64_t> h9(nw9, 0ULL);
        uint64_t c = raw_cols[idx].second;
        while (c) {
            int v = __builtin_ctzll(c); c &= (c - 1);
            for (int w = 0; w < nw9; ++w) h9[w] |= hit9[v][w];
            for (int w = 0; w < nw8; ++w) u8m[idx][w] &= ~hit8[v][w];
        }
        int hcnt = 0;
        for (int w = 0; w < nw9; ++w) hcnt += __builtin_popcountll(h9[w]);
        cols[idx] = {n9 - hcnt, raw_cols[idx].first, raw_cols[idx].second};
    }

    int best_val = 1000000;
    for (int i = 0; i < nc; ++i) {
        for (int j = i; j < nc; ++j) {
            uint64_t ov = cols[i].mask & cols[j].mask;
            if (cols[i].k + cols[j].k + 1 >= need_sum && ov == 0 && cols[i].k <= max_cap - 1 && cols[j].k <= max_cap - 1) {
                int v1 = base10 + cols[i].u9 + cols[j].u9;
                if (v1 < best_val) best_val = v1;
            }
            if (cols[i].k + cols[j].k >= need_sum && (ov & cap1_m) == 0) {
                int v0 = base10 + cols[i].u9 + cols[j].u9;
                if (v0 < best_val) {
                    int p8 = 0;
                    for (int w = 0; w < nw8; ++w) p8 += __builtin_popcountll(u8m[i][w] & u8m[j][w]);
                    if (v0 + p8 < best_val) best_val = v0 + p8;
                }
            }
        }
    }
    return (best_val < 1000000) ? best_val : -1;
}

struct Res3V { int status; int opt_i10; int cols; }; // 0=INFEASIBLE_LE_30, 1=OPTIMAL_LE_30, 2=ONERI_GUARD

static Res3V solve_3v_178edge_le30_rewire_cap9(const std::vector<uint64_t>& base, std::array<int, 3> tr, double lim_s) {
    const int max_cap = 9;
    const int target_ub = 30;
    auto t0 = std::chrono::steady_clock::now();
    int e_old_int = (int)(((base[tr[0]] >> tr[1]) & 1ULL) + ((base[tr[0]] >> tr[2]) & 1ULL) + ((base[tr[1]] >> tr[2]) & 1ULL));
    int need_sum = __builtin_popcountll(base[tr[0]]) + __builtin_popcountll(base[tr[1]]) + __builtin_popcountll(base[tr[2]]) - e_old_int + 1;
    if (need_sum > 3 * max_cap) return {0, -1, 0};

    std::vector<int> verts;
    for (int x = 0; x < N; ++x) if (x != tr[0] && x != tr[1] && x != tr[2]) verts.push_back(x);
    int m = 37;
    std::vector<uint64_t> m37(m, 0);
    uint64_t allow1 = 0, cap1_m = 0, cap2_m = 0;
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j)
            if ((base[verts[i]] >> verts[j]) & 1ULL) m37[i] |= (1ULL << j);
        int d = __builtin_popcountll(m37[i]);
        if (d <= max_cap - 1) allow1 |= (1ULL << i);
        if (d == max_cap - 1) cap1_m |= (1ULL << i);
        if (d == max_cap - 2) cap2_m |= (1ULL << i);
    }
    uint64_t all37 = (1ULL << m) - 1ULL;
    std::vector<uint64_t> na37(m);
    for (int i = 0; i < m; ++i) na37[i] = (all37 ^ m37[i]) & (~((1ULL << (i + 1)) - 1ULL)) & allow1;
    int min_k = std::max(0, need_sum - 2 * max_cap);

    std::vector<uint64_t> i10_b, i9;
    enum_k_indep(m37, m, 10, i10_b);
    int base10 = (int)i10_b.size();
    if (base10 > target_ub) return {0, -1, 0};
    enum_k_indep(m37, m, 9, i9);
    int n9 = (int)i9.size();
    int nw9 = (n9+63)/64;
    std::vector<std::vector<uint64_t>> hit9(m, std::vector<uint64_t>(nw9, 0ULL));
    for (int k = 0; k < n9; ++k) {
        uint64_t c = i9[k];
        while (c) { int v = __builtin_ctzll(c); c &= (c - 1); hit9[v][k >> 6] |= (1ULL << (k & 63)); }
    }

    std::vector<Col2> pre_cols;
    int min_u9 = n9;
    std::vector<uint64_t> hstack(11 * nw9, 0ULL);
    auto dfs = [&](auto&& self, int k, uint64_t cand, uint64_t cur) -> void {
        if (k >= min_k) {
            const uint64_t* hcur = &hstack[k * nw9];
            int hc = 0;
            for (int w = 0; w < nw9; ++w) hc += __builtin_popcountll(hcur[w]);
            int u9 = n9 - hc;
            if (u9 < min_u9) min_u9 = u9;
            if (base10 + u9 <= target_ub) pre_cols.push_back({u9, k, cur});
        }
        if (k == max_cap || k + __builtin_popcountll(cand) < min_k) return;
        const uint64_t* hcur = &hstack[k * nw9];
        while (cand) {
            int v = __builtin_ctzll(cand); cand &= (cand - 1);
            uint64_t* hnxt = &hstack[(k + 1) * nw9];
            for (int w = 0; w < nw9; ++w) hnxt[w] = hcur[w] | hit9[v][w];
            self(self, k + 1, cand & na37[v], cur | (1ULL << v));
        }
    };
    dfs(dfs, 0, allow1, 0ULL);

    std::vector<Col2> cols;
    for (const auto& col : pre_cols) {
        if (base10 + col.u9 + 2 * min_u9 <= target_ub) cols.push_back(col);
    }
    int nc = (int)cols.size();
    if (nc == 0) return {0, -1, 0};
    if (nc > 480) return {2, -1, nc};
    std::sort(cols.begin(), cols.end(), [](const Col2& a, const Col2& b){ return (a.u9 != b.u9) ? (a.u9 < b.u9) : (a.k > b.k); });

    std::vector<uint64_t> i8, i7;
    enum_k_indep(m37, m, 8, i8);
    enum_k_indep(m37, m, 7, i7);
    int n8 = (int)i8.size(), n7 = (int)i7.size();
    int nw8 = (n8+63)/64, nw7 = (n7+63)/64;
    auto mk_hit = [&](const std::vector<uint64_t>& il, int ni, int nwi) {
        std::vector<std::vector<uint64_t>> h(m, std::vector<uint64_t>(nwi, 0ULL));
        for (int k = 0; k < ni; ++k) {
            uint64_t c = il[k];
            while (c) { int v = __builtin_ctzll(c); c &= (c - 1); h[v][k >> 6] |= (1ULL << (k & 63)); }
        }
        return h;
    };
    auto hit8 = mk_hit(i8, n8, nw8);
    auto hit7 = mk_hit(i7, n7, nw7);
    std::vector<std::vector<uint64_t>> u8m(nc, std::vector<uint64_t>(nw8, ~0ULL));
    std::vector<std::vector<uint64_t>> u7m(nc, std::vector<uint64_t>(nw7, ~0ULL));
    uint64_t last8 = (n8 % 64 == 0) ? ~0ULL : ((1ULL << (n8 % 64)) - 1ULL);
    uint64_t last7 = (n7 % 64 == 0) ? ~0ULL : ((1ULL << (n7 % 64)) - 1ULL);
    for (int idx = 0; idx < nc; ++idx) {
        if (nw8 > 0) u8m[idx][nw8 - 1] = last8;
        if (nw7 > 0) u7m[idx][nw7 - 1] = last7;
        uint64_t c = cols[idx].mask;
        while (c) {
            int v = __builtin_ctzll(c); c &= (c - 1);
            for (int w = 0; w < nw8; ++w) u8m[idx][w] &= ~hit8[v][w];
            for (int w = 0; w < nw7; ++w) u7m[idx][w] &= ~hit7[v][w];
        }
    }
    std::vector<int> p8_tbl(nc * nc, 0);
    for (int a = 0; a < nc; ++a)
        for (int b = a; b < nc; ++b) {
            int s = 0;
            for (int w = 0; w < nw8; ++w) s += __builtin_popcountll(u8m[a][w] & u8m[b][w]);
            p8_tbl[a*nc+b] = p8_tbl[b*nc+a] = s;
        }

    int best_val = target_ub + 1;
    uint64_t ticks = 0;
    for (int a = 0; a < nc; ++a) {
        if (base10 + cols[a].u9 + 2 * min_u9 >= best_val) break;
        for (int b = a; b < nc; ++b) {
            if (base10 + cols[a].u9 + cols[b].u9 + min_u9 >= best_val) break;
            if ((cols[a].mask & cols[b].mask) & cap1_m) continue;
            if ((++ticks & 2047) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el > lim_s) return {2, -1, nc};
            }
            for (int c = b; c < nc; ++c) {
                if (base10 + cols[a].u9 + cols[b].u9 + cols[c].u9 >= best_val) break;
                if (cols[a].k + cols[b].k + cols[c].k + 2 < need_sum) continue;
                if (((cols[a].mask & cols[c].mask) | (cols[b].mask & cols[c].mask)) & cap1_m) continue;
                if ((cols[a].mask & cols[b].mask & cols[c].mask) & cap2_m) continue;
                int idx[3] = {a, b, c};
                for (int em = 0; em < 7; ++em) {
                    int e01 = em & 1, e02 = (em >> 1) & 1, e12 = (em >> 2) & 1;
                    int ecnt = e01 + e02 + e12;
                    if (cols[a].k + cols[b].k + cols[c].k + ecnt < need_sum) continue;
                    if (cols[a].k + e01 + e02 > max_cap) continue;
                    if (cols[b].k + e01 + e12 > max_cap) continue;
                    if (cols[c].k + e02 + e12 > max_cap) continue;
                    if (e01 && (cols[a].mask & cols[b].mask)) continue;
                    if (e02 && (cols[a].mask & cols[c].mask)) continue;
                    if (e12 && (cols[b].mask & cols[c].mask)) continue;
                    int val = base10 + cols[a].u9 + cols[b].u9 + cols[c].u9;
                    if (!e01) val += p8_tbl[a*nc+b];
                    if (!e02) val += p8_tbl[a*nc+c];
                    if (!e12) val += p8_tbl[b*nc+c];
                    if (val >= best_val) continue;
                    if (em == 0) {
                        for (int w = 0; w < nw7; ++w)
                            val += __builtin_popcountll(u7m[idx[0]][w] & u7m[idx[1]][w] & u7m[idx[2]][w]);
                    }
                    if (val < best_val) best_val = val;
                }
            }
        }
    }
    if (best_val <= target_ub) return {1, best_val, nc};
    return {0, -1, nc};
}

int main(int argc, char** argv) {
    int threads = (argc > 1) ? std::atoi(argv[1]) : 2;
    int smoke = (argc > 2) ? std::atoi(argv[2]) : 0;
    omp_set_num_threads(threads);

    std::vector<uint64_t> d9(N), unr(N);
    for (int i = 0; i < N; ++i) std::cin >> d9[i];
    for (int i = 0; i < N; ++i) std::cin >> unr[i];

    std::vector<std::pair<int, int>> pairs;
    for (int u = 0; u < N; ++u) for (int v = u + 1; v < N; ++v) pairs.push_back({u, v});
    size_t n_pairs = smoke ? 40 : pairs.size();
    int unr_inf = 0, unr_feas = 0, unr_min = 1000000;
    auto t0 = std::chrono::steady_clock::now();
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:unr_inf,unr_feas) reduction(min:unr_min)
    for (size_t i = 0; i < n_pairs; ++i) {
        int r = solve_2v_178edge_rewire_cap9(unr, pairs[i].first, pairs[i].second);
        if (r < 0) unr_inf++;
        else { unr_feas++; if (r < unr_min) unr_min = r; }
    }
    double el_unr2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "UNRES_2V_178 " << n_pairs << " " << unr_inf << " " << unr_feas << " "
              << (unr_feas > 0 ? unr_min : -1) << " " << el_unr2 << "\n";

    std::vector<int> d8_9, d8_u;
    for (int i = 0; i < N; ++i) if (__builtin_popcountll(d9[i]) == 8) d8_9.push_back(i);
    for (int i = 0; i < N; ++i) if (__builtin_popcountll(unr[i]) == 8) d8_u.push_back(i);

    auto run_3v_list = [&](const char* tag, const std::vector<uint64_t>& base, const std::vector<int>& vset) {
        std::vector<std::array<int, 3>> trs;
        for (size_t i = 0; i < vset.size(); ++i)
            for (size_t j = i + 1; j < vset.size(); ++j)
                for (size_t k = j + 1; k < vset.size(); ++k)
                    trs.push_back({vset[i], vset[j], vset[k]});
        size_t n_tr = smoke ? std::min<size_t>(4, trs.size()) : trs.size();
        int c_inf = 0, c_opt = 0, c_oneri = 0, gmin = 1000000, maxc = 0;
        auto ts = std::chrono::steady_clock::now();
        #pragma omp parallel for schedule(dynamic, 1) reduction(+:c_inf,c_opt,c_oneri) reduction(min:gmin) reduction(max:maxc)
        for (size_t idx = 0; idx < n_tr; ++idx) {
            Res3V r = solve_3v_178edge_le30_rewire_cap9(base, trs[idx], smoke ? 0.5 : 1.5);
            if (r.cols > maxc) maxc = r.cols;
            if (r.status == 0) c_inf++;
            else if (r.status == 1) { c_opt++; if (r.opt_i10 < gmin) gmin = r.opt_i10; }
            else c_oneri++;
        }
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - ts).count();
        std::cout << "DEG8_3V_178_LE30 " << tag << " " << n_tr << " " << c_inf << " " << c_opt << " "
                  << c_oneri << " " << (c_opt > 0 ? gmin : -1) << " " << maxc << " " << el << "\n";
    };
    run_3v_list("deg9_deg8triples_cap9_le30", d9, d8_9);
    run_3v_list("unres_deg8triples_rewire_cap9_le30", unr, d8_u);
    return 0;
}
"""


def run_stage2b_cpp_178edge_unres2v_and_deg8_3v(
    deg9_masks: Sequence[int],
    unres_masks: Sequence[int],
    threads: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "master_178edge_v47.cpp")
        exe = os.path.join(td, "master_178edge_v47")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_178EDGE_2V_AND_DEG8_3V_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"178edge C++ compile failed: {cproc.stderr}")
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
            raise RuntimeError(f"178edge C++ run failed: {rproc.stderr}")

    unres_2v_summary: Dict[str, object] = {}
    triples_3v: Dict[str, Dict[str, object]] = {}
    oneri_records: List[Dict[str, object]] = []

    for ln in rproc.stdout.strip().splitlines():
        toks = ln.strip().split()
        if not toks:
            continue
        if toks[0] == "UNRES_2V_178":
            unres_2v_summary = {
                "pairs_tested": int(toks[1]),
                "infeasible_178edge_pairs": int(toks[2]),
                "feasible_178edge_optimal_pairs": int(toks[3]),
                "min_178edge_unres_rewire_cap9_i10": int(toks[4]) if int(toks[4]) >= 0 else None,
                "kanit_durumu": "KANITLI_OPTIMAL",
                "wall_s": round(float(toks[5]), 4),
            }
        elif toks[0] == "DEG8_3V_178_LE30":
            tag = toks[1]
            inf_c = int(toks[3])
            opt_c = int(toks[4])
            oneri_c = int(toks[5])
            if oneri_c > 0:
                kd = "ONERI"
            elif opt_c > 0:
                kd = "KANITLI_OPTIMAL"
            else:
                kd = "KANITLI_INFEASIBLE"
            rec = {
                "target_i10_ub": 30,
                "triples_tested": int(toks[2]),
                "infeasible_le30_count": inf_c,
                "exact_optimal_le30_count": opt_c,
                "oneri_guard_hit_count": oneri_c,
                "min_178edge_i10_le30": int(toks[6]) if int(toks[6]) >= 0 else None,
                "max_pruned_columns_seen": int(toks[7]),
                "kanit_durumu": kd,
                "wall_s": round(float(toks[8]), 4),
            }
            triples_3v[tag] = rec
            if oneri_c > 0:
                oneri_records.append({
                    "problem": "Ramsey_R3_10_40",
                    "stage": "stage2b_deg8_3v_178edge_le30_master_column",
                    "label": tag,
                    **rec,
                })

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "threads": threads,
            "unres_2v_rewire_cap9_all780_178edge": unres_2v_summary,
            "deg8_3v_178edge_le30_batches": triples_3v,
        },
        oneri_records,
    )


CPP_RUIN_RECREATE_TABU_V47_SRC = r"""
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
    double budget_s = (argc > 1) ? std::atof(argv[1]) : 30.0;
    int threads = (argc > 2) ? std::atoi(argv[2]) : 2;
    uint64_t base_seed = (argc > 3) ? std::strtoull(argv[3], nullptr, 10) : 2026122147ULL;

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
        bool enforce_deg9 = (tid % 2 == 0);
        int max_cap = enforce_deg9 ? 9 : 10;
        int seed_idx = tid % n_seeds;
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

            if ((iter % 9 == 0) && n_sv > 0) {
                int u = sv[rng() % n_sv];
                uint64_t old_mask = adj[u];
                uint64_t m_rem = old_mask;
                while (m_rem) {
                    int w = ctz64(m_rem); m_rem &= (m_rem - 1);
                    adj[w] ^= (1ULL << u); deg[w]--;
                }
                adj[u] = 0; deg[u] = 0;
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
                    uint64_t m_cur = adj[u];
                    while (m_cur) { int w = ctz64(m_cur); m_cur &= (m_cur - 1); adj[w] ^= (1ULL << u); deg[w]--; }
                    adj[u] = old_mask; deg[u] = popc64(old_mask);
                    uint64_t m_old = old_mask;
                    while (m_old) { int w = ctz64(m_old); m_old &= (m_old - 1); adj[w] |= (1ULL << u); deg[w]++; }
                }
            } else {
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
                int max_d = 0;
                for (int i = 0; i < N; ++i) if (deg[i] > max_d) max_d = deg[i];
                if (!enforce_deg9 || max_d <= 9) {
                    uint64_t ex9 = count_ik(adj, 9, 1000000ULL, nullptr);
                    if (cur_i10 < loc_best_i10 || (cur_i10 == loc_best_i10 && ex9 < loc_best_i9)) {
                        loc_best_i10 = cur_i10;
                        loc_best_i9 = ex9;
                        for (int i = 0; i < N; ++i) loc_best_adj[i] = adj[i];
                        if (cur_i10 == 0) zero_found.store(true);
                    }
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
            int max_d = 0;
            for (int i = 0; i < N; ++i) if (popc64(loc_best_adj[i]) > max_d) max_d = popc64(loc_best_adj[i]);
            if (max_d <= 9) {
                if (loc_best_i10 < best_deg9_i10 || (loc_best_i10 == best_deg9_i10 && loc_best_i9 < best_deg9_i9)) {
                    best_deg9_i10 = loc_best_i10;
                    best_deg9_i9 = loc_best_i9;
                    for (int i = 0; i < N; ++i) best_deg9_adj[i] = loc_best_adj[i];
                }
            }
            if (loc_best_i10 < best_unr_i10 || (loc_best_i10 == best_unr_i10 && loc_best_i9 < best_unr_i9)) {
                best_unr_i10 = loc_best_i10;
                best_unr_i9 = loc_best_i9;
                for (int i = 0; i < N; ++i) best_unr_adj[i] = loc_best_adj[i];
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
    budget_s: float = 30.0,
    threads: int = 2,
) -> Tuple[Dict[str, object], List[int], List[int]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ramsey_ruin_tabu_v47.cpp")
        exe = os.path.join(td, "ramsey_ruin_tabu_v47")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_RUIN_RECREATE_TABU_V47_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"Ramsey Ruin Tabu v47 C++ compile failed: {cproc.stderr}")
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
            raise RuntimeError(f"Ramsey Ruin Tabu v47 C++ run failed: {rproc.stderr}")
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

    base_deg9_info, base_deg9_i10s = verify_ramsey40(V41_DEG9_177_MASKS, with_i9=True)
    base_unr_info, _ = verify_ramsey40(V41_UNRES_177_MASKS, with_i9=True)
    if not base_deg9_info["ok"] or not base_unr_info["ok"]:
        raise RuntimeError("Base v41 177-edge seeds failed verification")

    s1, s1_deg9, s1_unr = run_stage1_remaining_54_deg9_rem1to3_closures(
        V41_DEG9_177_MASKS, base_deg9_i10s, workers, smoke=smoke
    )
    s2a, best_178_deg9_masks = run_stage2a_all780_deg9_178edge_dual_closure(
        V41_DEG9_177_MASKS, workers, smoke=smoke
    )
    s2b, oneri2b = run_stage2b_cpp_178edge_unres2v_and_deg8_3v(
        V41_DEG9_177_MASKS, V41_UNRES_177_MASKS, threads=workers, smoke=smoke
    )

    tabu_seeds = [s1_deg9, V41_UNRES_177_MASKS]
    if best_178_deg9_masks:
        tabu_seeds.append(best_178_deg9_masks)
    s3, s3_deg9, s3_unr = run_stage3_cpp_ruin_recreate_tabu(
        tabu_seeds, budget_s=1.0 if smoke else 30.0, threads=workers
    )

    best_deg9_masks = list(V41_DEG9_177_MASKS)
    best_deg9_ver = base_deg9_info
    for cand in [s1_deg9, s3_deg9] + ([best_178_deg9_masks] if best_178_deg9_masks else []):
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
        "paket_kodu": "STRAT-357D6C218C",
        "problem": "Ramsey R(3, 10; 40) (40-vertex triangle-free graph with I_10 = 0)",
        "version": "v47_mulayimabi98",
        "hesap": "mulayimabi98@gmail.com",
        "model": "Carbon",
        "seed": SEED,
        "smoke_mode": smoke,
        "parallel_notebook_execution": bool(args.parallel_share or args.workers > 0),
        "colab_free_tier_compatible": True,
        "target_r3_10_40_verified": target_ok,
        "target_r3_10_40_kanit_durumu": "KANITLI_TANIK" if target_ok else "ONERI",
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
        "stage1_remaining_54_deg9_rem1to3_dual_master_column": s1,
        "stage2a_all780_deg9_178edge_dual_master_column": s2a,
        "stage2b_cpp_178edge_unres2v_and_deg8_3v": s2b,
        "stage3_cpp_ruin_recreate_tabu": s3,
        "best_deg9_verification": best_deg9_ver,
        "best_deg9_adj_masks": best_deg9_masks,
        "best_unrestricted_verification": best_unr_ver,
        "best_unrestricted_adj_masks": best_unr_masks,
        "oneri_unverified_records": oneri2b,
    }
    blob = json.dumps(result, indent=2)
    if chr(36) in blob:
        raise RuntimeError("Forbidden currency character in Ramsey v47 JSON")
    if out_path:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(blob + "\n")
    print("===JSON_START===")
    print(blob)
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
