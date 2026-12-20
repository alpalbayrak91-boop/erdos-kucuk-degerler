#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
STRAT-33B266EB86 (v44_mulayimabi98, mulayimabi98@gmail.com / Carbon) -- Ramsey R(3, 10) on n = 40 vertices
Live Colab Pro/Ultra Engine (0.00 USD external spend, official Colab API/CLI only, zero Bot/CDP).

New zero-overlap frontiers beyond v31..v43 and Modal v5..v17:
  Stage 1: 100% Exact Monolithic 2-Vertex Zero-Remainder Hitting-Pair OR-Tools CP-SAT Closure
           across ALL 20 Konig hitting pairs of v41_deg9_177 (177 edges, I_10=20, I_9=5343)
           under BOTH deg <= 9 AND deg <= 10 (40 models), plus ALL 18 zero-remainder hitting
           pairs of v41_unres_177 (177 edges, I_10=17, I_9=5469) under deg <= 10 (18 models),
           solving 58 exact 2-vertex (e_uv in {0, 1}) models with lossless Weighted Active-Mask
           Deduplication and Saturated-Core Zero-Mask diagnostics, cross-checking every witness!
  Stage 2: (A) 9-Vertex & 10-Vertex (315..355 free edges, surpassing v41's 8v ceiling!)
               Dual-Solver Incremental Lazy Hard-CEGAR (CaDiCaL 1.9.5 + Glucose 4.2 cross-check,
               lazy I_10 cut generation avoiding O(|I_8| * C(k,2)) clause explosion, 7.5s/config cap)
               on v41_deg9_177 (deg <= 9 and deg <= 10) and v41_unres_177 (deg <= 10);
           (B) Bounded 4-Vertex Disjoint-Edge-Pair Monolithic Min-I_10 OR-Tools CP-SAT
               (covering all 13 R(3,3)-free 4-vertex internal topologies 2K_2, P_4, C_4 with
               1 <= e(T_3) <= 2, exact weighted I_9 + I_8 hitting objective, warm-started from seed).
               Every non-OPTIMAL FEASIBLE result (lb < ub) is strictly tagged
               kanit_durumu = 'kanit tamamlanmadi' and separated from proven OPTIMAL certificates.
  Stage 3: C++17 OpenMP Lexicographic (I_10, I_9, -|E|) Plateau-Breaking Kempe & 2-Chord Tabu
           Search seeded from 177-edge v41_deg9_177 and v41_unres_177 (100-step incremental
           triangle self-test + exact bitmask I_9 plateau descent).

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
from typing import Dict, List, Sequence, Set, Tuple

from ortools.sat.python import cp_model

N = 40
SEED = 2026121944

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


def classify_cpsat_kanit_durumu(status_name: str, lb: int, ub: int) -> str:
    if status_name == "INFEASIBLE":
        return "KANITLI_INFEASIBLE"
    if status_name == "OPTIMAL" and lb == ub:
        return "KANITLI_OPTIMAL"
    if status_name in ("FEASIBLE", "OPTIMAL") and lb < ub:
        return "kanit tamamlanmadi"
    return "ZAMAN_SINIRI_UNKNOWN"


def enum_i_sets(adj: Sequence[int], k: int, cutoff: int = 300000) -> List[int]:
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


def mask_to_indices(sm: int) -> List[int]:
    out: List[int] = []
    cur = int(sm)
    while cur:
        lsb = cur & -cur
        out.append(lsb.bit_length() - 1)
        cur ^= lsb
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


def find_all_2vertex_hitting_pairs(i10_sets: Sequence[int]) -> List[Tuple[int, int]]:
    pairs: List[Tuple[int, int]] = []
    for u, v in combinations(range(N), 2):
        pm = (1 << u) | (1 << v)
        if all((s & pm) != 0 for s in i10_sets):
            pairs.append((u, v))
    return pairs


def solve_2vertex_monolithic_cpsat(
    base_masks: Sequence[int],
    pair: Tuple[int, int],
    max_deg_cap: int,
    num_workers: int,
    time_limit_s: float = 2.8,
) -> Tuple[Dict[str, object], List[int] | None]:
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
        return (
            {
                "pair": [u_del, v_del],
                "max_deg_cap": max_deg_cap,
                "status": "INFEASIBLE",
                "lb_i10": -1,
                "ub_i10": -1,
                "gap": 0,
                "kanit_durumu": "KANITLI_INFEASIBLE",
                "wall_s": round(time.time() - t0, 4),
            },
            None,
        )

    i10_base = len(enum_i_sets(m38, 10, cutoff=1000))
    i9_list = enum_i_sets(m38, 9, cutoff=250000)
    i8_list = enum_i_sets(m38, 8, cutoff=250000)

    active_mask = sum((1 << i) for i in range(m) if deg38[i] < max_deg_cap)
    i9_masked_counts = Counter(sm & active_mask for sm in i9_list)
    i8_masked_counts = Counter(sm & active_mask for sm in i8_list)
    zero_mask_i9 = int(i9_masked_counts.pop(0, 0))
    zero_mask_i8 = int(i8_masked_counts.pop(0, 0))

    model = cp_model.CpModel()
    e_uv = model.NewBoolVar("e_uv")
    a_u = [model.NewBoolVar(f"au_{i}") for i in range(m)]
    a_v = [model.NewBoolVar(f"av_{i}") for i in range(m)]

    for i in range(m):
        rem_cap = max_deg_cap - deg38[i]
        if rem_cap == 0:
            model.Add(a_u[i] == 0)
            model.Add(a_v[i] == 0)
        else:
            model.Add(e_uv + a_u[i] + a_v[i] <= 2)
            if rem_cap == 1:
                model.Add(a_u[i] + a_v[i] <= 1)
        for j in range(i + 1, m):
            if (m38[i] >> j) & 1 and deg38[i] < max_deg_cap and deg38[j] < max_deg_cap:
                model.Add(a_u[i] + a_u[j] <= 1)
                model.Add(a_v[i] + a_v[j] <= 1)

    model.Add(e_uv + sum(a_u) <= max_deg_cap)
    model.Add(e_uv + sum(a_v) <= max_deg_cap)

    obj_terms = []
    const_offset = i10_base + 2 * zero_mask_i9 + zero_mask_i8
    if zero_mask_i8 > 0:
        obj_terms.append(-zero_mask_i8 * e_uv)

    for idx_m, (sm_act, w9) in enumerate(i9_masked_counts.items()):
        vs = mask_to_indices(sm_act)
        u9u = model.NewBoolVar(f"u9u_{idx_m}")
        u9v = model.NewBoolVar(f"u9v_{idx_m}")
        model.Add(sum(a_u[i] for i in vs) + u9u >= 1)
        model.Add(sum(a_v[i] for i in vs) + u9v >= 1)
        obj_terms.append(w9 * u9u)
        obj_terms.append(w9 * u9v)

    for idx_m, (sm_act, w8) in enumerate(i8_masked_counts.items()):
        vs = mask_to_indices(sm_act)
        u8uv = model.NewBoolVar(f"u8uv_{idx_m}")
        model.Add(e_uv + sum(a_u[i] for i in vs) + sum(a_v[i] for i in vs) + u8uv >= 1)
        obj_terms.append(w8 * u8uv)

    seed_e_uv = (int(base_masks[u_del]) >> v_del) & 1
    if ((int(base_masks[u_del]).bit_count() <= max_deg_cap) and (int(base_masks[v_del]).bit_count() <= max_deg_cap)):
        model.AddHint(e_uv, seed_e_uv)
        for i, vi in enumerate(verts):
            model.AddHint(a_u[i], (int(base_masks[u_del]) >> vi) & 1)
            model.AddHint(a_v[i], (int(base_masks[v_del]) >> vi) & 1)

    model.Minimize(const_offset + sum(obj_terms))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.num_search_workers = min(8, num_workers)
    solver.parameters.cp_model_probing_level = 0
    solver.parameters.random_seed = SEED
    st = solver.Solve(model)
    st_name = solver.StatusName(st)

    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return (
            {
                "pair": [u_del, v_del],
                "max_deg_cap": max_deg_cap,
                "status": st_name,
                "lb_i10": -1,
                "ub_i10": -1,
                "gap": 0,
                "kanit_durumu": classify_cpsat_kanit_durumu(st_name, 0, 0),
                "wall_s": round(time.time() - t0, 4),
            },
            None,
        )

    ub_i10 = int(round(solver.ObjectiveValue()))
    lb_i10 = int(round(solver.BestObjectiveBound()))

    new_masks = [int(x) for x in base_masks]
    clear_bits = ~((1 << u_del) | (1 << v_del))
    for x in range(N):
        new_masks[x] &= clear_bits
    new_masks[u_del] = 0
    new_masks[v_del] = 0
    if int(solver.Value(e_uv)) == 1:
        new_masks[u_del] |= 1 << v_del
        new_masks[v_del] |= 1 << u_del
    for i, vi in enumerate(verts):
        if int(solver.Value(a_u[i])) == 1:
            new_masks[u_del] |= 1 << vi
            new_masks[vi] |= 1 << u_del
        if int(solver.Value(a_v[i])) == 1:
            new_masks[v_del] |= 1 << vi
            new_masks[vi] |= 1 << v_del

    compute_i9 = (ub_i10 <= 21)
    vinfo, _ = verify_ramsey40(new_masks, with_i9=compute_i9)
    if (not vinfo["ok"]) or int(vinfo["max_deg"]) > max_deg_cap or int(vinfo["exact_I10"]) != ub_i10:
        raise RuntimeError(f"2-vertex CP-SAT witness mismatch on {pair}: ub={ub_i10} vs {vinfo}")

    kanit_durumu = classify_cpsat_kanit_durumu(st_name, lb_i10, ub_i10)
    w_i9 = int(vinfo.get("exact_I9", 999999))
    return (
        {
            "pair": [u_del, v_del],
            "max_deg_cap": max_deg_cap,
            "i10_base_38": i10_base,
            "i9_38": len(i9_list),
            "i8_38": len(i8_list),
            "active_rem_vertices": active_mask.bit_count(),
            "zero_active_mask_i9_count": zero_mask_i9,
            "zero_active_mask_i8_count": zero_mask_i8,
            "collapsed_i9_masks": len(i9_masked_counts),
            "collapsed_i8_masks": len(i8_masked_counts),
            "status": st_name,
            "lb_i10": lb_i10,
            "ub_i10": ub_i10,
            "gap": ub_i10 - lb_i10,
            "chosen_e_uv": int(solver.Value(e_uv)),
            "witness_edges": vinfo["edges"],
            "witness_I9": w_i9 if compute_i9 else -1,
            "witness_sha256": vinfo["adj_sha256"],
            "kanit_durumu": kanit_durumu,
            "wall_s": round(time.time() - t0, 4),
        },
        new_masks,
    )


def run_stage1_all_konig_2vertex_cpsat(
    deg9_masks: Sequence[int],
    deg9_i10s: Sequence[int],
    unres_masks: Sequence[int],
    unres_i10s: Sequence[int],
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]], List[int], List[int]]:
    t0 = time.time()
    deg9_pairs = find_all_2vertex_hitting_pairs(deg9_i10s)
    unres_pairs = find_all_2vertex_hitting_pairs(unres_i10s)
    if smoke:
        deg9_pairs_run = deg9_pairs[:3]
        unres_pairs_run = unres_pairs[:2]
    else:
        deg9_pairs_run = deg9_pairs
        unres_pairs_run = unres_pairs

    best_deg9 = list(deg9_masks)
    best_deg9_key = (20, 5343, -177)
    best_unres = list(unres_masks)
    best_unres_key = (17, 5469, -177)
    unverified_feasible: List[Dict[str, object]] = []

    runs_deg9_cap9: List[Dict[str, object]] = []
    for p in deg9_pairs_run:
        rec, cand = solve_2vertex_monolithic_cpsat(
            deg9_masks, p, max_deg_cap=9, num_workers=num_workers, time_limit_s=1.2 if smoke else 2.8
        )
        runs_deg9_cap9.append(rec)
        if rec["kanit_durumu"] == "kanit tamamlanmadi":
            unverified_feasible.append({"problem": "Ramsey_R3_10_40", "stage": "stage1_2v_deg9_cap9", **rec})
        if cand is not None:
            w9 = int(rec["witness_I9"]) if int(rec["witness_I9"]) >= 0 else 999999
            k_cand = (int(rec["ub_i10"]), w9, -int(rec["witness_edges"]))
            if k_cand < best_deg9_key:
                best_deg9_key = k_cand
                best_deg9 = cand

    runs_deg9_cap10: List[Dict[str, object]] = []
    for p in deg9_pairs_run:
        rec, cand = solve_2vertex_monolithic_cpsat(
            deg9_masks, p, max_deg_cap=10, num_workers=num_workers, time_limit_s=1.2 if smoke else 2.4
        )
        runs_deg9_cap10.append(rec)
        if rec["kanit_durumu"] == "kanit tamamlanmadi":
            unverified_feasible.append({"problem": "Ramsey_R3_10_40", "stage": "stage1_2v_deg9_cap10", **rec})
        if cand is not None:
            w9 = int(rec["witness_I9"]) if int(rec["witness_I9"]) >= 0 else 999999
            k_cand = (int(rec["ub_i10"]), w9, -int(rec["witness_edges"]))
            if k_cand < best_unres_key:
                best_unres_key = k_cand
                best_unres = cand

    runs_unres_cap10: List[Dict[str, object]] = []
    for p in unres_pairs_run:
        rec, cand = solve_2vertex_monolithic_cpsat(
            unres_masks, p, max_deg_cap=10, num_workers=num_workers, time_limit_s=1.2 if smoke else 2.4
        )
        runs_unres_cap10.append(rec)
        if rec["kanit_durumu"] == "kanit tamamlanmadi":
            unverified_feasible.append({"problem": "Ramsey_R3_10_40", "stage": "stage1_2v_unres_cap10", **rec})
        if cand is not None:
            w9 = int(rec["witness_I9"]) if int(rec["witness_I9"]) >= 0 else 999999
            k_cand = (int(rec["ub_i10"]), w9, -int(rec["witness_edges"]))
            if k_cand < best_unres_key:
                best_unres_key = k_cand
                best_unres = cand

    all_runs = runs_deg9_cap9 + runs_deg9_cap10 + runs_unres_cap10
    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "total_deg9_konig_hitting_pairs": len(deg9_pairs),
            "total_unres_hitting_pairs": len(unres_pairs),
            "total_2vertex_models_solved": len(all_runs),
            "optimal_count": sum(1 for r in all_runs if r["kanit_durumu"] == "KANITLI_OPTIMAL"),
            "feasible_kanit_tamamlanmadi_count": sum(1 for r in all_runs if r["kanit_durumu"] == "kanit tamamlanmadi"),
            "min_i10_deg9_cap9": min((int(r["ub_i10"]) for r in runs_deg9_cap9 if int(r["ub_i10"]) >= 0), default=-1),
            "min_i10_deg9_cap10": min((int(r["ub_i10"]) for r in runs_deg9_cap10 if int(r["ub_i10"]) >= 0), default=-1),
            "min_i10_unres_cap10": min((int(r["ub_i10"]) for r in runs_unres_cap10 if int(r["ub_i10"]) >= 0), default=-1),
            "best_i9_found_in_2v_cap9": best_deg9_key[1],
            "best_i9_found_in_2v_cap10": best_unres_key[1],
            "deg9_cap9_runs": runs_deg9_cap9,
            "deg9_cap10_runs": runs_deg9_cap10,
            "unres_cap10_runs": runs_unres_cap10,
        },
        unverified_feasible,
        best_deg9,
        best_unres,
    )


def run_stage2a_9v10v_dual_hard_cegar(
    deg9_masks: Sequence[int],
    deg9_i10s: Sequence[int],
    unres_masks: Sequence[int],
    unres_i10s: Sequence[int],
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[int] | None]:
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver

    t0 = time.time()
    per_cfg_cap_s = 1.5 if smoke else 7.5

    def rank_vertices(i10s: Sequence[int]) -> List[int]:
        freq = [0] * N
        for s in i10s:
            for v in range(N):
                if (s >> v) & 1:
                    freq[v] += 1
        return sorted(range(N), key=lambda v: (-freq[v], v))

    rk_d9 = rank_vertices(deg9_i10s)
    rk_un = rank_vertices(unres_i10s)

    configs = [
        ("cegar_9v_v41deg9_rank0_8_deg4_9", deg9_masks, rk_d9[:9], 9),
        ("cegar_9v_v41deg9_rank1_9_deg4_9", deg9_masks, rk_d9[1:10], 9),
        ("cegar_10v_v41deg9_rank0_9_deg4_9", deg9_masks, rk_d9[:10], 9),
        ("cegar_9v_v41deg9_rank0_8_deg4_10", deg9_masks, rk_d9[:9], 10),
        ("cegar_9v_v41unres_rank0_8_deg4_10", unres_masks, rk_un[:9], 10),
        ("cegar_10v_v41unres_rank0_9_deg4_10", unres_masks, rk_un[:10], 10),
    ]
    if smoke:
        configs = configs[:2]

    runs: List[Dict[str, object]] = []
    found_witness: List[int] | None = None

    for label, base_masks, free_vs, max_cap in configs:
        tc = time.time()
        free_set = set(free_vs)
        q_mask = sum(1 << v for v in free_vs)
        rem = [v for v in range(N) if v not in free_set]
        sub_masks = [0] * len(rem)
        for i, u in enumerate(rem):
            for j, w in enumerate(rem):
                if (base_masks[u] >> w) & 1:
                    sub_masks[i] |= 1 << j

        i10_out = len(enum_i_sets(sub_masks, 10, cutoff=50))
        if i10_out > 0:
            runs.append({
                "label": label,
                "k_free": len(free_vs),
                "free_vertices": list(free_vs),
                "max_deg_cap": max_cap,
                "free_edge_vars": 0,
                "status": "INFEASIBLE_FIXED_CORE_I10",
                "cadical195_status": "UNSAT_FIXED_CORE",
                "glucose42_status": "UNSAT_FIXED_CORE",
                "kanit_durumu": "KANITLI_INFEASIBLE",
                "rounds": 0,
                "preseeded_cuts": 0,
                "lazy_cuts": 0,
                "elapsed_s": round(time.time() - tc, 3),
            })
            continue

        evar: Dict[Tuple[int, int], int] = {}
        top_id = 0
        for u in range(N):
            for v in range(u + 1, N):
                if u in free_set or v in free_set:
                    top_id += 1
                    evar[(u, v)] = top_id
        n_free_edges = top_id

        def get_lit(a: int, b: int) -> Tuple[bool, int]:
            if a > b:
                a, b = b, a
            if (a, b) in evar:
                return True, evar[(a, b)]
            return False, int((base_masks[a] >> b) & 1)

        clauses: List[List[int]] = []
        for u in range(N):
            var_lits: List[int] = []
            fixed_deg = 0
            for v in range(N):
                if v == u:
                    continue
                iv, val = get_lit(u, v)
                if iv:
                    var_lits.append(val)
                else:
                    fixed_deg += val
            lb = max(0, 4 - fixed_deg)
            ub = max_cap - fixed_deg
            if ub < 0 or lb > len(var_lits):
                clauses.append([1])
                clauses.append([-1])
            else:
                if lb > 0:
                    c_lb = CardEnc.atleast(lits=var_lits, bound=lb, top_id=top_id, encoding=EncType.seqcounter)
                    top_id = max(top_id, c_lb.nv)
                    clauses.extend(c_lb.clauses)
                if ub < len(var_lits):
                    c_ub = CardEnc.atmost(lits=var_lits, bound=ub, top_id=top_id, encoding=EncType.seqcounter)
                    top_id = max(top_id, c_ub.nv)
                    clauses.extend(c_ub.clauses)

        for u in range(N):
            for v in range(u + 1, N):
                for w in range(v + 1, N):
                    if not (u in free_set or v in free_set or w in free_set):
                        continue
                    iv1, x1 = get_lit(u, v)
                    iv2, x2 = get_lit(u, w)
                    iv3, x3 = get_lit(v, w)
                    if (not iv1 and x1 == 0) or (not iv2 and x2 == 0) or (not iv3 and x3 == 0):
                        continue
                    cl: List[int] = []
                    if iv1:
                        cl.append(-x1)
                    if iv2:
                        cl.append(-x2)
                    if iv3:
                        cl.append(-x3)
                    clauses.append(cl)

        seen_cuts: Set[int] = set()
        preseeded = 0

        def make_cut(s_mask: int) -> List[int] | None:
            if s_mask in seen_cuts:
                return None
            vs = mask_to_indices(s_mask)
            lits: List[int] = []
            for i in range(10):
                vi = vs[i]
                for j in range(i + 1, 10):
                    vj = vs[j]
                    if vi not in free_set and vj not in free_set:
                        if (base_masks[vi] >> vj) & 1:
                            return None
                    else:
                        a, b = (vi, vj) if vi < vj else (vj, vi)
                        lits.append(evar[(a, b)])
            seen_cuts.add(s_mask)
            return lits

        for sm in enum_i_sets(sub_masks, 9, cutoff=50000):
            full9 = 0
            for idx_r in mask_to_indices(sm):
                full9 |= 1 << rem[idx_r]
            for qv in free_vs:
                cl_cut = make_cut(full9 | (1 << qv))
                if cl_cut is not None:
                    clauses.append(cl_cut)
                    preseeded += 1

        rounds = 0
        lazy_cuts = 0
        accum_lazy: List[List[int]] = []
        cad_status = "BUDGET_LIMIT"
        glu_status = "SKIPPED"

        with Solver(name="cadical195", bootstrap_with=clauses) as solver:
            while rounds < 65 and (time.time() - tc) < per_cfg_cap_s:
                rounds += 1
                solver.conf_budget(45000)
                sat = solver.solve_limited()
                if sat is False:
                    cad_status = "UNSAT"
                    break
                if sat is None:
                    cad_status = "BUDGET_LIMIT"
                    break
                true_vars = {lit for lit in (solver.get_model() or []) if lit > 0}
                cand = [int(base_masks[u]) & ~q_mask for u in range(N)]
                for u in free_vs:
                    cand[u] = 0
                for (u, v), vid in evar.items():
                    if vid in true_vars:
                        cand[u] |= 1 << v
                        cand[v] |= 1 << u
                cur_i10 = enum_i_sets(cand, 10, cutoff=800)
                if len(cur_i10) == 0:
                    vinfo, _ = verify_ramsey40(cand)
                    if vinfo["is_r3_10_witness"]:
                        cad_status = "SAT_WITNESS"
                        found_witness = cand
                        break
                added = 0
                for sm in cur_i10:
                    cl_cut = make_cut(sm)
                    if cl_cut is not None:
                        solver.add_clause(cl_cut)
                        accum_lazy.append(cl_cut)
                        lazy_cuts += 1
                        added += 1
                if added == 0:
                    cad_status = "ROUND_STALLED"
                    break

        if cad_status == "UNSAT":
            with Solver(name="glucose42", bootstrap_with=clauses + accum_lazy) as sg:
                sg.conf_budget(120000)
                gr = sg.solve_limited()
                if gr is True:
                    raise RuntimeError(f"Dual-SAT disagreement on {label}: CaDiCaL UNSAT vs Glucose SAT")
                glu_status = "UNSAT" if gr is False else "BUDGET_LIMIT"

        certified = (cad_status == "UNSAT")
        runs.append({
            "label": label,
            "k_free": len(free_vs),
            "free_vertices": list(free_vs),
            "max_deg_cap": max_cap,
            "free_edge_vars": n_free_edges,
            "status": "INFEASIBLE_CERTIFIED" if certified else cad_status,
            "cadical195_status": cad_status,
            "glucose42_status": glu_status,
            "kanit_durumu": "KANITLI_INFEASIBLE" if certified else "kanit tamamlanmadi",
            "rounds": rounds,
            "preseeded_cuts": preseeded,
            "lazy_cuts": lazy_cuts,
            "elapsed_s": round(time.time() - tc, 3),
        })

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "cases_tested": len(runs),
            "infeasible_certified_count": sum(1 for r in runs if r["kanit_durumu"] == "KANITLI_INFEASIBLE"),
            "dual_glucose42_unsat_confirmed": sum(1 for r in runs if str(r["glucose42_status"]).startswith("UNSAT")),
            "witness_found": (found_witness is not None),
            "runs": runs,
        },
        found_witness,
    )


def find_disjoint_edge_zero_rem_quadruples(
    masks: Sequence[int],
    i10_sets: Sequence[int],
    limit: int = 2,
) -> List[Tuple[int, int, int, int]]:
    freq = [0] * N
    for s in i10_sets:
        for v in range(N):
            if (s >> v) & 1:
                freq[v] += 1
    edges: List[Tuple[int, int, int]] = []
    for u in range(N):
        for v in range(u + 1, N):
            if (int(masks[u]) >> v) & 1:
                edges.append((freq[u] + freq[v], u, v))
    edges.sort(key=lambda x: (-x[0], x[1], x[2]))
    quads: List[Tuple[int, int, int, int]] = []
    seen: Set[Tuple[int, int, int, int]] = set()
    for i in range(min(30, len(edges))):
        _, a, b = edges[i]
        for j in range(i + 1, min(60, len(edges))):
            _, c, d = edges[j]
            if len({a, b, c, d}) != 4:
                continue
            q = tuple(sorted((a, b, c, d)))
            if q in seen:
                continue
            qm = (1 << q[0]) | (1 << q[1]) | (1 << q[2]) | (1 << q[3])
            if all((s & qm) != 0 for s in i10_sets):
                seen.add(q)
                quads.append(q)
                if len(quads) >= limit:
                    return quads
    return quads


def solve_4vertex_r33_subspace_cpsat(
    base_masks: Sequence[int],
    quad: Tuple[int, int, int, int],
    max_deg_cap: int,
    num_workers: int,
    time_limit_s: float = 4.5,
) -> Tuple[Dict[str, object], List[int] | None]:
    t0 = time.time()
    q_list = list(quad)
    q_set = set(q_list)
    verts = [x for x in range(N) if x not in q_set]
    m = len(verts)
    m36 = [0] * m
    for i, vi in enumerate(verts):
        row = int(base_masks[vi])
        acc = 0
        for j, vj in enumerate(verts):
            if (row >> vj) & 1:
                acc |= 1 << j
        m36[i] = acc
    deg36 = [x.bit_count() for x in m36]

    i10_base = len(enum_i_sets(m36, 10, cutoff=1000))
    i9_list = enum_i_sets(m36, 9, cutoff=250000)
    i8_list = enum_i_sets(m36, 8, cutoff=250000)

    active_mask = sum((1 << i) for i in range(m) if deg36[i] < max_deg_cap)
    i9_masked_counts = Counter(sm & active_mask for sm in i9_list)
    i8_masked_counts = Counter(sm & active_mask for sm in i8_list)
    zero_mask_i9 = int(i9_masked_counts.pop(0, 0))
    zero_mask_i8 = int(i8_masked_counts.pop(0, 0))

    model = cp_model.CpModel()
    e_q: Dict[Tuple[int, int], cp_model.IntVar] = {}
    for i in range(4):
        for j in range(i + 1, 4):
            e_q[(i, j)] = model.NewBoolVar(f"eq_{i}_{j}")

    for i, j, k in combinations(range(4), 3):
        s_tri = e_q[(i, j)] + e_q[(i, k)] + e_q[(j, k)]
        model.Add(s_tri >= 1)
        model.Add(s_tri <= 2)

    a_q = [[model.NewBoolVar(f"aq_{qi}_{vi}") for vi in range(m)] for qi in range(4)]

    for vi in range(m):
        rem_cap = max_deg_cap - deg36[vi]
        if rem_cap <= 0:
            for qi in range(4):
                model.Add(a_q[qi][vi] == 0)
        else:
            model.Add(sum(a_q[qi][vi] for qi in range(4)) <= rem_cap)
            for qi, qj in combinations(range(4), 2):
                model.Add(e_q[(qi, qj)] + a_q[qi][vi] + a_q[qj][vi] <= 2)
        for vj in range(vi + 1, m):
            if (m36[vi] >> vj) & 1 and deg36[vi] < max_deg_cap and deg36[vj] < max_deg_cap:
                for qi in range(4):
                    model.Add(a_q[qi][vi] + a_q[qi][vj] <= 1)

    for qi in range(4):
        inc_eq = [e_q[(min(qi, qj), max(qi, qj))] for qj in range(4) if qj != qi]
        model.Add(sum(inc_eq) + sum(a_q[qi]) <= max_deg_cap)

    obj_terms = []
    const_offset = i10_base + 4 * zero_mask_i9 + 6 * zero_mask_i8
    if zero_mask_i8 > 0:
        for qi, qj in combinations(range(4), 2):
            obj_terms.append(-zero_mask_i8 * e_q[(qi, qj)])

    for idx_s, (sm_act, w9) in enumerate(i9_masked_counts.items()):
        vs = mask_to_indices(sm_act)
        for qi in range(4):
            u9 = model.NewBoolVar(f"u9_{qi}_{idx_s}")
            model.Add(sum(a_q[qi][i] for i in vs) + u9 >= 1)
            obj_terms.append(w9 * u9)

    for idx_s, (sm_act, w8) in enumerate(i8_masked_counts.items()):
        vs = mask_to_indices(sm_act)
        for qi, qj in combinations(range(4), 2):
            u8 = model.NewBoolVar(f"u8_{qi}_{qj}_{idx_s}")
            model.Add(e_q[(qi, qj)] + sum(a_q[qi][i] for i in vs) + sum(a_q[qj][i] for i in vs) + u8 >= 1)
            obj_terms.append(w8 * u8)

    for i in range(4):
        for j in range(i + 1, 4):
            model.AddHint(e_q[(i, j)], (int(base_masks[q_list[i]]) >> q_list[j]) & 1)
    for qi in range(4):
        for vi_idx, v_orig in enumerate(verts):
            model.AddHint(a_q[qi][vi_idx], (int(base_masks[q_list[qi]]) >> v_orig) & 1)

    model.Minimize(const_offset + sum(obj_terms))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit_s
    solver.parameters.num_search_workers = num_workers
    solver.parameters.cp_model_probing_level = 0
    solver.parameters.random_seed = SEED
    st = solver.Solve(model)
    st_name = solver.StatusName(st)

    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return (
            {
                "quadruple": q_list,
                "max_deg_cap": max_deg_cap,
                "status": st_name,
                "lb_i10": -1,
                "ub_i10": -1,
                "gap": 0,
                "kanit_durumu": classify_cpsat_kanit_durumu(st_name, 0, 0),
                "wall_s": round(time.time() - t0, 4),
            },
            None,
        )

    ub_i10 = int(round(solver.ObjectiveValue()))
    lb_i10 = int(round(solver.BestObjectiveBound()))

    new_masks = [int(x) for x in base_masks]
    clear_bits = ~sum(1 << qv for qv in q_list)
    for x in range(N):
        new_masks[x] &= clear_bits
    for qv in q_list:
        new_masks[qv] = 0
    for i in range(4):
        for j in range(i + 1, 4):
            if int(solver.Value(e_q[(i, j)])) == 1:
                new_masks[q_list[i]] |= 1 << q_list[j]
                new_masks[q_list[j]] |= 1 << q_list[i]
    for qi in range(4):
        for vi_idx, v_orig in enumerate(verts):
            if int(solver.Value(a_q[qi][vi_idx])) == 1:
                new_masks[q_list[qi]] |= 1 << v_orig
                new_masks[v_orig] |= 1 << q_list[qi]

    vinfo, _ = verify_ramsey40(new_masks, with_i9=True)
    if (not vinfo["ok"]) or int(vinfo["max_deg"]) > max_deg_cap or int(vinfo["exact_I10"]) != ub_i10:
        raise RuntimeError(f"4-vertex CP-SAT witness mismatch on {q_list}: ub={ub_i10} vs {vinfo}")

    kanit_durumu = classify_cpsat_kanit_durumu(st_name, lb_i10, ub_i10)
    return (
        {
            "quadruple": q_list,
            "max_deg_cap": max_deg_cap,
            "subspace": "alpha_Q_le_2_and_omega_Q_le_2_13_R33_topologies",
            "i10_base_36": i10_base,
            "i9_36": len(i9_list),
            "i8_36": len(i8_list),
            "collapsed_i9_masks": len(i9_masked_counts),
            "collapsed_i8_masks": len(i8_masked_counts),
            "status": st_name,
            "lb_i10": lb_i10,
            "ub_i10": ub_i10,
            "gap": ub_i10 - lb_i10,
            "witness_edges": vinfo["edges"],
            "witness_I9": vinfo["exact_I9"],
            "witness_sha256": vinfo["adj_sha256"],
            "kanit_durumu": kanit_durumu,
            "wall_s": round(time.time() - t0, 4),
        },
        new_masks,
    )


def run_stage2b_4vertex_cpsat(
    deg9_masks: Sequence[int],
    deg9_i10s: Sequence[int],
    unres_masks: Sequence[int],
    unres_i10s: Sequence[int],
    num_workers: int,
    smoke: bool = False,
) -> Tuple[Dict[str, object], List[Dict[str, object]], List[int] | None, List[int] | None]:
    t0 = time.time()
    q_d9 = find_disjoint_edge_zero_rem_quadruples(deg9_masks, deg9_i10s, limit=1 if smoke else 2)
    q_un = find_disjoint_edge_zero_rem_quadruples(unres_masks, unres_i10s, limit=1 if smoke else 2)

    runs: List[Dict[str, object]] = []
    unverified_feasible: List[Dict[str, object]] = []
    best_d9: List[int] | None = None
    best_d9_key = (20, 5343, -177)
    best_un: List[int] | None = None
    best_un_key = (17, 5469, -177)

    for q in q_d9:
        rec, cand = solve_4vertex_r33_subspace_cpsat(
            deg9_masks, q, max_deg_cap=9, num_workers=num_workers, time_limit_s=2.0 if smoke else 4.5
        )
        runs.append({"family": "v41_deg9_177_cap9", **rec})
        if rec["kanit_durumu"] == "kanit tamamlanmadi":
            unverified_feasible.append({"problem": "Ramsey_R3_10_40", "stage": "stage2b_4vertex_cpsat", "family": "v41_deg9_177_cap9", **rec})
        if cand is not None:
            kc = (int(rec["ub_i10"]), int(rec["witness_I9"]), -int(rec["witness_edges"]))
            if kc < best_d9_key:
                best_d9_key = kc
                best_d9 = cand

    for q in q_un:
        rec, cand = solve_4vertex_r33_subspace_cpsat(
            unres_masks, q, max_deg_cap=10, num_workers=num_workers, time_limit_s=2.0 if smoke else 4.5
        )
        runs.append({"family": "v41_unres_177_cap10", **rec})
        if rec["kanit_durumu"] == "kanit tamamlanmadi":
            unverified_feasible.append({"problem": "Ramsey_R3_10_40", "stage": "stage2b_4vertex_cpsat", "family": "v41_unres_177_cap10", **rec})
        if cand is not None:
            kc = (int(rec["ub_i10"]), int(rec["witness_I9"]), -int(rec["witness_edges"]))
            if kc < best_un_key:
                best_un_key = kc
                best_un = cand

    return (
        {
            "elapsed_s": round(time.time() - t0, 3),
            "quadruples_tested": len(runs),
            "optimal_count": sum(1 for r in runs if r["kanit_durumu"] == "KANITLI_OPTIMAL"),
            "feasible_kanit_tamamlanmadi_count": sum(1 for r in runs if r["kanit_durumu"] == "kanit tamamlanmadi"),
            "runs": runs,
        },
        unverified_feasible,
        best_d9,
        best_un,
    )


CPP_LEX_I10_I9_TABU_V44_SRC = r"""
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
    double budget_s = (argc > 1) ? std::atof(argv[1]) : 14.0;
    int threads = (argc > 2) ? std::atoi(argv[2]) : 8;
    uint64_t base_seed = (argc > 3) ? std::strtoull(argv[3], nullptr, 10) : 2026121944ULL;

    uint64_t seed_deg9[N], seed_unr[N];
    for (int i = 0; i < N; ++i) std::cin >> seed_deg9[i];
    for (int i = 0; i < N; ++i) std::cin >> seed_unr[i];

    bool st_ok = self_test_100(seed_deg9, base_seed ^ 0x5A5AULL);
    if (!st_ok) {
        std::cerr << "SELF_TEST_FAILED\n";
        return 2;
    }

    uint64_t best_deg9_i10 = count_ik(seed_deg9, 10, 1000000ULL, nullptr);
    uint64_t best_deg9_i9 = count_ik(seed_deg9, 9, 1000000ULL, nullptr);
    uint64_t best_unr_i10 = count_ik(seed_unr, 10, 1000000ULL, nullptr);
    uint64_t best_unr_i9 = count_ik(seed_unr, 9, 1000000ULL, nullptr);
    uint64_t best_deg9_adj[N], best_unr_adj[N];
    for (int i = 0; i < N; ++i) { best_deg9_adj[i] = seed_deg9[i]; best_unr_adj[i] = seed_unr[i]; }

    std::atomic<bool> zero_found(false);
    uint64_t total_evals = 0;
    uint64_t total_i9_evals = 0;
    auto t0 = std::chrono::steady_clock::now();
    omp_set_num_threads(threads);

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        bool enforce_deg9 = (tid % 2 == 0);
        int max_cap = enforce_deg9 ? 9 : 10;
        std::mt19937_64 rng(base_seed + (uint64_t)tid * 1000333ULL);
        uint64_t adj[N];
        for (int i = 0; i < N; ++i) adj[i] = enforce_deg9 ? seed_deg9[i] : seed_unr[i];
        int deg[N];
        for (int i = 0; i < N; ++i) deg[i] = popc64(adj[i]);
        uint64_t sample_s = 0;
        uint64_t cur_i10 = count_ik(adj, 10, 1000000ULL, &sample_s);
        uint64_t cur_i9 = count_ik(adj, 9, 1000000ULL, nullptr);
        uint64_t loc_best_i10 = cur_i10;
        uint64_t loc_best_i9 = cur_i9;
        uint64_t loc_best_adj[N];
        for (int i = 0; i < N; ++i) loc_best_adj[i] = adj[i];

        int tabu[N][N] = {{0}};
        uint64_t loc_evals = 0, loc_i9_evals = 0;
        int iter = 0;

        while (true) {
            if ((iter & 15) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= budget_s || zero_found.load()) break;
            }
            iter++;
            int sv[10], n_sv = 0;
            uint64_t tmp_s = sample_s;
            while (tmp_s && n_sv < 10) {
                int v = ctz64(tmp_s);
                tmp_s &= (tmp_s - 1);
                sv[n_sv++] = v;
            }

            uint64_t best_c10 = (1ULL << 60), best_c9 = (1ULL << 60), best_samp = 0;
            int btype = -1, bu1 = -1, bv1 = -1, bu2 = -1, bv2 = -1;

            for (int tr = 0; tr < 32; ++tr) {
                int mv = rng() % 3;
                if (mv == 0 && n_sv >= 2) {
                    int u = sv[rng() % n_sv], v = sv[rng() % n_sv];
                    if (u == v) continue;
                    if (u > v) std::swap(u, v);
                    if ((adj[u] >> v) & 1ULL) continue;
                    if ((adj[u] & adj[v]) != 0) continue;
                    if (deg[u] >= max_cap || deg[v] >= max_cap) continue;
                    if (tabu[u][v] > iter && cur_i10 > 0) continue;
                    adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
                    uint64_t nsamp = 0;
                    uint64_t v10 = count_ik(adj, 10, best_c10 + 1, &nsamp);
                    loc_evals++;
                    uint64_t v9 = (1ULL << 58);
                    if (v10 <= best_c10 && v10 <= loc_best_i10 + 1) {
                        v9 = count_ik(adj, 9, (v10 == best_c10 ? best_c9 + 1 : 1000000ULL), nullptr);
                        loc_i9_evals++;
                    }
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    if (v10 < best_c10 || (v10 == best_c10 && v9 < best_c9)) {
                        best_c10 = v10; best_c9 = v9; best_samp = nsamp; btype = 0; bu1 = u; bv1 = v;
                    }
                } else if (mv == 1) {
                    int u1 = rng() % N;
                    if (deg[u1] <= 4) continue;
                    int k = rng() % deg[u1];
                    uint64_t tmp = adj[u1];
                    int v1 = -1;
                    for (int c = 0; c <= k; ++c) { v1 = ctz64(tmp); tmp &= (tmp - 1); }
                    if (deg[v1] <= 4) continue;
                    adj[u1] ^= (1ULL << v1); adj[v1] ^= (1ULL << u1);
                    deg[u1]--; deg[v1]--;

                    int u2 = (n_sv >= 2 && (tr % 3 != 0)) ? sv[rng() % n_sv] : (int)(rng() % N);
                    int v2 = (n_sv >= 2) ? sv[rng() % n_sv] : (int)(rng() % N);
                    if (u2 > v2) std::swap(u2, v2);
                    bool ok2 = (u2 < v2) && !(u2 == std::min(u1, v1) && v2 == std::max(u1, v1))
                               && !((adj[u2] >> v2) & 1ULL) && ((adj[u2] & adj[v2]) == 0)
                               && deg[u2] < max_cap && deg[v2] < max_cap;
                    if (ok2 && tabu[u2][v2] <= iter) {
                        adj[u2] |= (1ULL << v2); adj[v2] |= (1ULL << u2);
                        uint64_t nsamp = 0;
                        uint64_t v10 = count_ik(adj, 10, best_c10 + 1, &nsamp);
                        loc_evals++;
                        uint64_t v9 = (1ULL << 58);
                        if (v10 <= best_c10 && v10 <= loc_best_i10 + 1) {
                            v9 = count_ik(adj, 9, (v10 == best_c10 ? best_c9 + 1 : 1000000ULL), nullptr);
                            loc_i9_evals++;
                        }
                        adj[u2] ^= (1ULL << v2); adj[v2] ^= (1ULL << u2);
                        if (v10 < best_c10 || (v10 == best_c10 && v9 < best_c9)) {
                            best_c10 = v10; best_c9 = v9; best_samp = nsamp; btype = 1;
                            bu1 = u1; bv1 = v1; bu2 = u2; bv2 = v2;
                        }
                    }
                    adj[u1] ^= (1ULL << v1); adj[v1] ^= (1ULL << u1);
                    deg[u1]++; deg[v1]++;
                } else {
                    int u = rng() % N;
                    if (deg[u] <= 4) continue;
                    int k = rng() % deg[u];
                    uint64_t tmp = adj[u];
                    int v = -1;
                    for (int c = 0; c <= k; ++c) { v = ctz64(tmp); tmp &= (tmp - 1); }
                    if (deg[v] <= 4) continue;
                    if (tabu[std::min(u, v)][std::max(u, v)] > iter) continue;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    uint64_t nsamp = 0;
                    uint64_t v10 = count_ik(adj, 10, best_c10 + 1, &nsamp);
                    loc_evals++;
                    adj[u] ^= (1ULL << v); adj[v] ^= (1ULL << u);
                    if (v10 < best_c10) {
                        best_c10 = v10; best_c9 = (1ULL << 58); best_samp = nsamp; btype = 2; bu1 = u; bv1 = v;
                    }
                }
            }

            if (btype == 0) {
                adj[bu1] |= (1ULL << bv1); adj[bv1] |= (1ULL << bu1);
                deg[bu1]++; deg[bv1]++;
                tabu[bu1][bv1] = iter + 11;
                cur_i10 = best_c10; sample_s = best_samp;
            } else if (btype == 1) {
                adj[bu1] ^= (1ULL << bv1); adj[bv1] ^= (1ULL << bu1);
                deg[bu1]--; deg[bv1]--;
                adj[bu2] |= (1ULL << bv2); adj[bv2] |= (1ULL << bu2);
                deg[bu2]++; deg[bv2]++;
                tabu[std::min(bu1, bv1)][std::max(bu1, bv1)] = iter + 9;
                tabu[bu2][bv2] = iter + 9;
                cur_i10 = best_c10; sample_s = best_samp;
            } else if (btype == 2) {
                adj[bu1] ^= (1ULL << bv1); adj[bv1] ^= (1ULL << bu1);
                deg[bu1]--; deg[bv1]--;
                tabu[std::min(bu1, bv1)][std::max(bu1, bv1)] = iter + 11;
                cur_i10 = best_c10; sample_s = best_samp;
            }

            if (cur_i10 <= loc_best_i10) {
                uint64_t ex9 = (best_c9 < (1ULL << 50)) ? best_c9 : count_ik(adj, 9, 1000000ULL, nullptr);
                if (cur_i10 < loc_best_i10 || (cur_i10 == loc_best_i10 && ex9 < loc_best_i9)) {
                    loc_best_i10 = cur_i10;
                    loc_best_i9 = ex9;
                    for (int i = 0; i < N; ++i) loc_best_adj[i] = adj[i];
                    if (cur_i10 == 0) zero_found.store(true);
                }
            }
            if (cur_i10 > loc_best_i10 + 28) {
                for (int i = 0; i < N; ++i) { adj[i] = loc_best_adj[i]; deg[i] = popc64(adj[i]); }
                cur_i10 = count_ik(adj, 10, 1000000ULL, &sample_s);
            }
        }

        #pragma omp critical
        {
            total_evals += loc_evals;
            total_i9_evals += loc_i9_evals;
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
    std::cout << "STATS " << (st_ok ? 1 : 0) << " " << total_evals << " " << total_i9_evals << " "
              << best_deg9_i10 << " " << best_deg9_i9 << " "
              << best_unr_i10 << " " << best_unr_i9 << " " << el << "\n";
    for (int i = 0; i < N; ++i) std::cout << (i ? " " : "") << best_deg9_adj[i];
    std::cout << "\n";
    for (int i = 0; i < N; ++i) std::cout << (i ? " " : "") << best_unr_adj[i];
    std::cout << "\n";
    return 0;
}
"""


def run_stage3_cpp_lex_tabu(
    deg9_masks: Sequence[int],
    unr_masks: Sequence[int],
    budget_s: float = 14.0,
    threads: int = 8,
) -> Tuple[Dict[str, object], List[int], List[int]]:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "ramsey_lex_tabu_v44.cpp")
        exe = os.path.join(td, "ramsey_lex_tabu_v44")
        with open(src, "w", encoding="utf-8") as f:
            f.write(CPP_LEX_I10_I9_TABU_V44_SRC)
        cproc = subprocess.run(
            ["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", src, "-o", exe],
            capture_output=True,
            text=True,
            timeout=60,
        )
        if cproc.returncode != 0:
            raise RuntimeError(f"Ramsey Lex-Tabu v44 C++ compile failed: {cproc.stderr}")
        inp = (
            " ".join(str(x) for x in deg9_masks) + "\n"
            + " ".join(str(x) for x in unr_masks) + "\n"
        )
        rproc = subprocess.run(
            [exe, str(budget_s), str(threads), str(SEED)],
            input=inp,
            capture_output=True,
            text=True,
            timeout=int(budget_s) + 60,
        )
        if rproc.returncode != 0:
            raise RuntimeError(f"Ramsey Lex-Tabu v44 C++ run failed: {rproc.stderr}")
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
            "i9_plateau_evaluations": int(p[3]),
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

    s1, unver1, s1_deg9, s1_unr = run_stage1_all_konig_2vertex_cpsat(
        V41_DEG9_177_MASKS, base_deg9_i10s, V41_UNRES_177_MASKS, base_unr_i10s, workers, smoke=smoke
    )
    s2a, cegar_win = run_stage2a_9v10v_dual_hard_cegar(
        V41_DEG9_177_MASKS, base_deg9_i10s, V41_UNRES_177_MASKS, base_unr_i10s, smoke=smoke
    )
    s2b, unver2b, s2b_deg9, s2b_unr = run_stage2b_4vertex_cpsat(
        V41_DEG9_177_MASKS, base_deg9_i10s, V41_UNRES_177_MASKS, base_unr_i10s, workers, smoke=smoke
    )
    s3, s3_deg9, s3_unr = run_stage3_cpp_lex_tabu(
        s1_deg9,
        s1_unr,
        budget_s=1.5 if smoke else 14.0,
        threads=workers,
    )

    best_deg9_masks = list(V41_DEG9_177_MASKS)
    best_deg9_ver = base_deg9_info
    for cand in [s1_deg9, s2b_deg9, s3_deg9, cegar_win]:
        if cand is None:
            continue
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
    for cand in [s1_unr, s2b_unr, s3_unr, cegar_win]:
        if cand is None:
            continue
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
    kanit_tamamlanmadi_list = list(unver1) + list(unver2b)
    for r in s2a["runs"]:
        if r["kanit_durumu"] == "kanit tamamlanmadi":
            kanit_tamamlanmadi_list.append({"problem": "Ramsey_R3_10_40", "stage": "stage2a_9v10v_cegar", **r})

    ru = resource.getrusage(resource.RUSAGE_SELF)
    max_rss_mb = round(ru.ru_maxrss / 1024.0, 2)

    result = {
        "paket_kodu": "STRAT-33B266EB86",
        "gorev_id": "384c7a24-3f9b-4c27-af68-8c006d0db84a",
        "problem": "Ramsey R(3, 10; 40) (40-vertex triangle-free graph with I_10 = 0)",
        "version": "v44_mulayimabi98",
        "hesap": "mulayimabi98@gmail.com",
        "model": "Carbon",
        "seed": SEED,
        "smoke_mode": smoke,
        "target_r3_10_40_verified": target_ok,
        "target_r3_10_40_kanit_durumu": "KANITLI_TANIK" if target_ok else "kanit tamamlanmadi",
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
        "stage1_all_konig_2vertex_monolithic_cpsat": s1,
        "stage2a_9v10v_dual_hard_cegar": s2a,
        "stage2b_4vertex_r33_subspace_cpsat": s2b,
        "stage3_cpp_lex_i10_i9_tabu": s3,
        "best_deg9_verification": best_deg9_ver,
        "best_deg9_adj_masks": best_deg9_masks,
        "best_unrestricted_verification": best_unr_ver,
        "best_unrestricted_adj_masks": best_unr_masks,
        "improvements_over_v41_baseline": {
            "deg9_I10_delta": int(best_deg9_ver["exact_I10"]) - int(base_deg9_info["exact_I10"]),
            "deg9_I9_delta": int(best_deg9_ver["exact_I9"]) - int(base_deg9_info["exact_I9"]),
            "deg9_edges_delta": int(best_deg9_ver["edges"]) - int(base_deg9_info["edges"]),
            "unrestricted_I10_delta": int(best_unr_ver["exact_I10"]) - int(base_unr_info["exact_I10"]),
            "unrestricted_I9_delta": int(best_unr_ver["exact_I9"]) - int(base_unr_info["exact_I9"]),
            "unrestricted_edges_delta": int(best_unr_ver["edges"]) - int(base_unr_info["edges"]),
        },
        "kanit_tamamlanmadi_feasible_records": kanit_tamamlanmadi_list,
    }
    blob = json.dumps(result, indent=2)
    if chr(36) in blob:
        raise RuntimeError("Forbidden ASCII 36 in Ramsey v44 JSON")
    if out_path:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(blob + "\n")
    print("===JSON_START===")
    print(blob)
    print("===JSON_END===")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
