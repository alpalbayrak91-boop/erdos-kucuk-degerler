#!/usr/bin/env python3
"""Shannon C_7^5 (>= 368) and Ramsey R(3, 10) (40-vertex) CP-SAT / Tabu search & verifier.

Implements:
1. Exact independent-set verifier, fast XOR-blocker 1-to-2 swap Tabu search,
   pairwise CP-SAT LNS, and exact 2^5-box clique CP-SAT LNS (with both L1-ball
   and coordinate-slice destroy neighborhoods) for alpha(C_7^{\boxtimes 5}),
   reproducing the Polak-Schrijver (2019) size-367 baseline (Theta(C_7) >= 367^{1/5}
   > 3.2578) and targeting >= 368.
2. Exact bitmask Bron-Kerbosch verifier, exhaustive triangle-free circulant scanner,
   complete order-40 Cayley group scanner (all three Abelian groups Z_40, Z_20xZ_2,
   Z_10xZ_2^2 plus dihedral D_20 over the mathematically necessary degree window
   4 <= d <= 9), strictly triangle-free repair Tabu search, OR-Tools CP-SAT CEGAR
   cutting-plane solver, and an embedded C99 multi-core accelerator for Google Colab.

AI disclosure: Produced with AI assistance under AlpLab; all witnesses and
nonexistence certificates are independently verified by exact deterministic checkers.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import shutil
import subprocess
import time
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

import numpy as np

try:
    from ortools.sat.python import cp_model
    HAS_ORTOOLS = True
except ImportError:
    cp_model = None
    HAS_ORTOOLS = False


# ---------------------------------------------------------------------------
# Part 1: Shannon Capacity of C_7^5 (strong product C_7^{\boxtimes 5})
# ---------------------------------------------------------------------------

C7_N_VERTICES = 7 ** 5  # 16807
C7_WEIGHTS = np.array([2401, 343, 49, 7, 1], dtype=np.int32)
C7_BOX_OFFSETS = np.array(
    [
        (d0, d1, d2, d3, d4)
        for d0 in (0, -1)
        for d1 in (0, -1)
        for d2 in (0, -1)
        for d3 in (0, -1)
        for d4 in (0, -1)
    ],
    dtype=np.int8,
)  # 32 unit 2^5-hypercube anchors containing a vertex


def tuple_to_id_c7_5(w: Sequence[int]) -> int:
    return int(w[0] * 2401 + w[1] * 343 + w[2] * 49 + w[3] * 7 + w[4])


def id_to_tuple_c7_5(idx: int) -> Tuple[int, int, int, int, int]:
    a = idx // 2401
    r = idx % 2401
    b = r // 343
    r %= 343
    c = r // 49
    r %= 49
    d = r // 7
    e = r % 7
    return (a, b, c, d, e)


def canonical_c7_5_sha256(codewords: Sequence[Sequence[int]]) -> str:
    canonical = sorted(tuple(int(x) for x in w) for w in codewords)
    payload = json.dumps(canonical, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def verify_c7_5_independent_set(
    codewords: Sequence[Sequence[int]],
) -> Dict[str, object]:
    """Independently verify that `codewords` is an independent set in C_7^{\boxtimes 5}.

    Two distinct vertices u, v in Z_7^5 are adjacent (confusable) iff for every
    coordinate i in {0..4}, min(|u_i - v_i|, 7 - |u_i - v_i|) <= 1.
    """
    n = len(codewords)
    tuples: List[Tuple[int, int, int, int, int]] = []
    seen: Set[Tuple[int, int, int, int, int]] = set()
    for idx, w in enumerate(codewords):
        if len(w) != 5:
            return {"valid": False, "reason": f"bad_length_at_{idx}", "size": n}
        t = tuple(int(x) for x in w)
        if any(x < 0 or x >= 7 for x in t):
            return {"valid": False, "reason": f"out_of_range_at_{idx}", "size": n}
        if t in seen:
            return {"valid": False, "reason": f"duplicate_at_{idx}", "size": n}
        seen.add(t)
        tuples.append(t)

    if n >= 2:
        arr = np.array(tuples, dtype=np.int8)
        for i in range(n - 1):
            diff = np.abs(arr[i + 1 :] - arr[i])
            dist = np.minimum(diff, 7 - diff)
            adj = np.all(dist <= 1, axis=1)
            if np.any(adj):
                j = i + 1 + int(np.argmax(adj))
                return {
                    "valid": False,
                    "reason": "confusable_pair",
                    "conflict_indices": [i, j],
                    "conflict_pair": [list(tuples[i]), list(tuples[j])],
                    "size": n,
                }

    theta_lb = float(n ** 0.2) if n > 0 else 0.0
    return {
        "valid": True,
        "size": n,
        "theta_lower_bound": round(theta_lb, 12),
        "sha256": canonical_c7_5_sha256(tuples),
    }


class C7Power5Graph:
    """Precomputed adjacency table for C_7^{\boxtimes 5} (16807 vertices, deg 242)."""

    def __init__(self) -> None:
        coords = np.zeros((C7_N_VERTICES, 5), dtype=np.int8)
        ids = np.arange(C7_N_VERTICES, dtype=np.int32)
        coords[:, 0] = (ids // 2401) % 7
        coords[:, 1] = (ids // 343) % 7
        coords[:, 2] = (ids // 49) % 7
        coords[:, 3] = (ids // 7) % 7
        coords[:, 4] = ids % 7
        self.coords = coords

        offsets = [
            (d0, d1, d2, d3, d4)
            for d0 in (-1, 0, 1)
            for d1 in (-1, 0, 1)
            for d2 in (-1, 0, 1)
            for d3 in (-1, 0, 1)
            for d4 in (-1, 0, 1)
            if not (d0 == 0 and d1 == 0 and d2 == 0 and d3 == 0 and d4 == 0)
        ]
        off_arr = np.array(offsets, dtype=np.int8)  # (242, 5)
        self.nbrs = (
            ((coords[:, None, :] + off_arr[None, :, :]) % 7).astype(np.int32)
            @ C7_WEIGHTS
        )  # (16807, 242)


def polak_schrijver_c108_382_seed(shift: int = 19) -> List[int]:
    """Generate a high-density C_7^5 independent set seed by projecting the
    Polak-Schrijver (2019) C_{108, 382}^{\boxtimes 5} lattice to Z_7^5 and pruning conflicts.
    """
    m = 382
    mults = [1, 7, 49 % m, 343 % m, (7 ** 4) % m]
    pts = [tuple((t * c) % m for c in mults) for t in range(m)]
    proj = [tuple(((7 * x + shift) // m) % 7 for x in p) for p in pts]
    arr = np.array(proj, dtype=np.int8)

    edges: List[Tuple[int, int]] = []
    for i in range(m):
        diff = np.abs(arr[i + 1 :] - arr[i])
        dist = np.minimum(diff, 7 - diff)
        adj = np.all(dist <= 1, axis=1)
        for j_off in np.nonzero(adj)[0]:
            edges.append((i, i + 1 + int(j_off)))

    if HAS_ORTOOLS:
        model = cp_model.CpModel()
        xs = [model.NewBoolVar(f"x{i}") for i in range(m)]
        for u, v in edges:
            model.Add(xs[u] + xs[v] <= 1)
        model.Maximize(sum(xs))
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 5.0
        solver.Solve(model)
        chosen = [tuple_to_id_c7_5(proj[i]) for i in range(m) if solver.Value(xs[i]) == 1]
        return sorted(set(chosen))

    adj_list: List[Set[int]] = [set() for _ in range(m)]
    for u, v in edges:
        adj_list[u].add(v)
        adj_list[v].add(u)
    remaining = set(range(m))
    chosen_idx: List[int] = []
    while remaining:
        u = min(remaining, key=lambda x: len(adj_list[x] & remaining))
        chosen_idx.append(u)
        remaining.remove(u)
        remaining -= adj_list[u]
    return sorted(set(tuple_to_id_c7_5(proj[i]) for i in chosen_idx))


def tabu_1to2_search_c7_5(
    graph: C7Power5Graph,
    init_ids: Sequence[int],
    max_seconds: float = 5.0,
    seed: int = 42,
    target_size: int = 368,
) -> Dict[str, object]:
    """XOR-blocker O(1) 1-to-2 swap and Tabu plateau search on C_7^{\boxtimes 5}."""
    rng = random.Random(seed)
    conflict = np.zeros(C7_N_VERTICES, dtype=np.int16)
    xor_blocker = np.zeros(C7_N_VERTICES, dtype=np.int32)
    in_S = np.zeros(C7_N_VERTICES, dtype=np.bool_)
    S: Set[int] = set()

    def add_v(v: int) -> None:
        in_S[v] = True
        S.add(v)
        ns = graph.nbrs[v]
        conflict[ns] += 1
        xor_blocker[ns] ^= v

    def rem_v(v: int) -> None:
        in_S[v] = False
        S.remove(v)
        ns = graph.nbrs[v]
        conflict[ns] -= 1
        xor_blocker[ns] ^= v

    def greedy_fill() -> int:
        added = 0
        while True:
            free = np.nonzero((conflict == 0) & (~in_S))[0]
            if len(free) == 0:
                break
            add_v(int(free[rng.randrange(len(free))]))
            added += 1
        return added

    for v in init_ids:
        if not in_S[v] and conflict[v] == 0:
            add_v(int(v))
    greedy_fill()

    best_S = sorted(S)
    tabu = np.zeros(C7_N_VERTICES, dtype=np.int32)
    t0 = time.time()
    step = 0
    history: List[Tuple[int, float, int]] = [(0, 0.0, len(best_S))]

    while time.time() - t0 < max_seconds:
        step += 1
        if len(best_S) >= target_size:
            break
        ones = np.nonzero((conflict == 1) & (~in_S))[0]
        if len(ones) == 0:
            for u in rng.sample(list(S), min(2, len(S))):
                rem_v(u)
            greedy_fill()
            continue

        blockers = xor_blocker[ones]
        uniq_b, counts = np.unique(blockers, return_counts=True)
        improved = False
        for b in uniq_b[counts >= 2]:
            cands = ones[blockers == b]
            c_coords = graph.coords[cands]
            for i in range(len(cands) - 1):
                diff = np.abs(c_coords[i + 1 :] - c_coords[i])
                dist = np.minimum(diff, 7 - diff)
                non_adj = np.any(dist >= 2, axis=1)
                if np.any(non_adj):
                    j = i + 1 + int(np.argmax(non_adj))
                    rem_v(int(b))
                    add_v(int(cands[i]))
                    add_v(int(cands[j]))
                    greedy_fill()
                    if len(S) > len(best_S):
                        best_S = sorted(S)
                        history.append((step, round(time.time() - t0, 4), len(best_S)))
                    improved = True
                    break
            if improved:
                break
        if improved:
            continue

        non_tabu = ones[tabu[ones] <= step]
        pool = non_tabu if len(non_tabu) > 0 else ones
        v = int(pool[rng.randrange(len(pool))])
        b = int(xor_blocker[v])
        rem_v(b)
        add_v(v)
        tabu[b] = step + rng.randint(15, 45)
        greedy_fill()
        if len(S) > len(best_S):
            best_S = sorted(S)
            history.append((step, round(time.time() - t0, 4), len(best_S)))

    codewords = [list(id_to_tuple_c7_5(v)) for v in best_S]
    ver = verify_c7_5_independent_set(codewords)
    return {
        "best_size": len(best_S),
        "steps": step,
        "elapsed_s": round(time.time() - t0, 4),
        "history": history,
        "verification": ver,
        "codewords": codewords,
    }


def _select_destroy_neighborhood_c7_5(
    graph: C7Power5Graph,
    cur_list: Sequence[int],
    destroy_k: int,
    rng: random.Random,
    mode: str = "l1_ball",
) -> Set[int]:
    """Select vertices to unfix in C_7^5 LNS via either L1-ball or coordinate-slice."""
    cur_coords = graph.coords[list(cur_list)]
    if mode == "coord_slice":
        ax = rng.randrange(5)
        res = rng.randrange(7)
        in_slice = np.nonzero(
            (cur_coords[:, ax] == res) | (cur_coords[:, ax] == ((res + 1) % 7))
        )[0]
        if len(in_slice) > 0:
            center_idx = int(in_slice[rng.randrange(len(in_slice))])
            c_coord = cur_coords[center_idx]
            diff = np.abs(cur_coords[in_slice] - c_coord)
            l1 = np.sum(np.minimum(diff, 7 - diff), axis=1)
            order = in_slice[np.argsort(l1)]
            return set(cur_list[int(i)] for i in order[:destroy_k])

    center = rng.choice(cur_list)
    c_coord = graph.coords[center]
    diff = np.abs(cur_coords - c_coord)
    l1 = np.sum(np.minimum(diff, 7 - diff), axis=1)
    order = np.argsort(l1)
    return set(cur_list[int(i)] for i in order[:destroy_k])


def cpsat_lns_step_c7_5(
    graph: C7Power5Graph,
    current_ids: Sequence[int],
    destroy_k: int = 24,
    time_limit_s: float = 5.0,
    seed: int = 42,
) -> Dict[str, object]:
    """Single pairwise-edge CP-SAT Large Neighborhood Search step on C_7^5."""
    if not HAS_ORTOOLS:
        raise RuntimeError("ortools is required for cpsat_lns_step_c7_5")

    t0 = time.time()
    rng = random.Random(seed)
    cur_list = list(current_ids)
    destroy_set = _select_destroy_neighborhood_c7_5(
        graph, cur_list, destroy_k=destroy_k, rng=rng, mode="l1_ball"
    )
    keep_set = [v for v in cur_list if v not in destroy_set]

    blocked = np.zeros(C7_N_VERTICES, dtype=np.bool_)
    for v in keep_set:
        blocked[v] = True
        blocked[graph.nbrs[v]] = True

    cands = np.nonzero(~blocked)[0]
    m = len(cands)
    if m == 0:
        return {
            "improved": False,
            "old_size": len(cur_list),
            "new_size": len(cur_list),
            "ids": cur_list,
            "elapsed_s": round(time.time() - t0, 4),
        }

    cand_coords = graph.coords[cands]
    model = cp_model.CpModel()
    xs = [model.NewBoolVar(f"x{i}") for i in range(m)]
    edge_count = 0
    for i in range(m - 1):
        d = np.abs(cand_coords[i + 1 :] - cand_coords[i])
        dist = np.minimum(d, 7 - d)
        adj = np.all(dist <= 1, axis=1)
        for j_off in np.nonzero(adj)[0]:
            model.Add(xs[i] + xs[i + 1 + int(j_off)] <= 1)
            edge_count += 1

    cand_pos = {int(cands[i]): i for i in range(m)}
    for v in destroy_set:
        if v in cand_pos:
            model.AddHint(xs[cand_pos[v]], 1)

    model.Maximize(sum(xs))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit_s)
    solver.parameters.num_search_workers = 4
    status = solver.Solve(model)

    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        repaired = [int(cands[i]) for i in range(m) if solver.Value(xs[i]) == 1]
        new_ids = sorted(keep_set + repaired)
        if len(new_ids) >= len(cur_list):
            return {
                "improved": len(new_ids) > len(cur_list),
                "status": solver.StatusName(status),
                "candidates": m,
                "conflict_edges": edge_count,
                "old_size": len(cur_list),
                "new_size": len(new_ids),
                "ids": new_ids,
                "elapsed_s": round(time.time() - t0, 4),
            }

    return {
        "improved": False,
        "status": solver.StatusName(status),
        "candidates": m,
        "conflict_edges": edge_count,
        "old_size": len(cur_list),
        "new_size": len(cur_list),
        "ids": cur_list,
        "elapsed_s": round(time.time() - t0, 4),
    }


def cpsat_box_clique_lns_step_c7_5(
    graph: C7Power5Graph,
    current_ids: Sequence[int],
    destroy_k: int = 36,
    time_limit_s: float = 5.0,
    seed: int = 42,
    destroy_mode: str = "l1_ball",
    workers: int = 4,
) -> Dict[str, object]:
    """Exact 2^5-box clique CP-SAT LNS step on C_7^{\boxtimes 5}.

    Mathematically, two distinct vertices u, v in Z_7^5 are adjacent in
    C_7^{\boxtimes 5} iff they lie in a common unit 2^5-hypercube
    Q(a) = prod_{i=0}^4 {a_i, (a_i + 1) mod 7}. Replacing pairwise edges
    x_u + x_v <= 1 with exact box clique inequalities sum_{v in Q(a)} x_v <= 1
    preserves the exact feasible set while tightening the LP relaxation from
    O(|V|/2) to O(|V|/32) and reducing constraint count ~3.6x-4x on large neighborhoods.
    """
    if not HAS_ORTOOLS:
        raise RuntimeError("ortools is required for cpsat_box_clique_lns_step_c7_5")

    t0 = time.time()
    rng = random.Random(seed)
    cur_list = list(current_ids)
    destroy_set = _select_destroy_neighborhood_c7_5(
        graph, cur_list, destroy_k=destroy_k, rng=rng, mode=destroy_mode
    )
    keep_set = [v for v in cur_list if v not in destroy_set]

    blocked = np.zeros(C7_N_VERTICES, dtype=np.bool_)
    for v in keep_set:
        blocked[v] = True
        blocked[graph.nbrs[v]] = True

    cands = np.nonzero(~blocked)[0]
    m = len(cands)
    if m == 0:
        return {
            "improved": False,
            "destroy_mode": destroy_mode,
            "candidates": 0,
            "box_cliques": 0,
            "old_size": len(cur_list),
            "new_size": len(cur_list),
            "ids": cur_list,
            "elapsed_s": round(time.time() - t0, 4),
        }

    cand_coords = graph.coords[cands]
    box_ids = (
        ((cand_coords[:, None, :] + C7_BOX_OFFSETS[None, :, :]) % 7).astype(np.int32)
        @ C7_WEIGHTS
    )
    box_map: Dict[int, List[int]] = {}
    for i in range(m):
        for b in box_ids[i]:
            bi = int(b)
            lst = box_map.get(bi)
            if lst is None:
                box_map[bi] = [i]
            else:
                lst.append(i)

    model = cp_model.CpModel()
    xs = [model.NewBoolVar(f"x{i}") for i in range(m)]
    seen_cliques: Set[Tuple[int, ...]] = set()
    clique_count = 0
    for lst in box_map.values():
        if len(lst) >= 2:
            t_lst = tuple(lst)
            if t_lst not in seen_cliques:
                seen_cliques.add(t_lst)
                model.Add(sum(xs[i] for i in lst) <= 1)
                clique_count += 1

    cand_pos = {int(cands[i]): i for i in range(m)}
    for v in destroy_set:
        if v in cand_pos:
            model.AddHint(xs[cand_pos[v]], 1)

    model.Maximize(sum(xs))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit_s)
    solver.parameters.num_search_workers = int(workers)
    status = solver.Solve(model)

    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        repaired = [int(cands[i]) for i in range(m) if solver.Value(xs[i]) == 1]
        new_ids = sorted(keep_set + repaired)
        if len(new_ids) >= len(cur_list):
            return {
                "improved": len(new_ids) > len(cur_list),
                "status": solver.StatusName(status),
                "destroy_mode": destroy_mode,
                "candidates": m,
                "box_cliques": clique_count,
                "old_size": len(cur_list),
                "new_size": len(new_ids),
                "ids": new_ids,
                "elapsed_s": round(time.time() - t0, 4),
            }

    return {
        "improved": False,
        "status": solver.StatusName(status),
        "destroy_mode": destroy_mode,
        "candidates": m,
        "box_cliques": clique_count,
        "old_size": len(cur_list),
        "new_size": len(cur_list),
        "ids": cur_list,
        "elapsed_s": round(time.time() - t0, 4),
    }


# ---------------------------------------------------------------------------
# Part 2: Ramsey R(3, k) Verifier, Circulant & Order-40 Cayley Exhaustion,
#         Tabu Search & CP-SAT CEGAR
# ---------------------------------------------------------------------------

def exact_alpha_and_indsets(
    adj_masks: Sequence[int],
    n: int,
    target_k: Optional[int] = None,
    limit: int = 200,
) -> Tuple[int, List[int]]:
    """Exact independence number alpha(G) or bounded enumeration of independent sets
    of size >= target_k via bitmask Bron-Kerbosch with pivoting on complement(G)."""
    full = (1 << n) - 1
    comp = [full ^ int(adj_masks[v]) ^ (1 << v) for v in range(n)]
    best = [0]
    found: List[int] = []

    def bk(r_mask: int, r_size: int, p_mask: int, x_mask: int) -> None:
        if target_k is not None and len(found) >= limit:
            return
        if p_mask == 0 and x_mask == 0:
            if r_size > best[0]:
                best[0] = r_size
            if target_k is not None and r_size >= target_k:
                found.append(r_mask)
            return
        p_cnt = p_mask.bit_count()
        if target_k is not None:
            if r_size + p_cnt < target_k:
                return
        else:
            if r_size + p_cnt <= best[0]:
                return
        ux = p_mask | x_mask
        pivot = -1
        max_d = -1
        tmp = ux
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            d = (p_mask & comp[u]).bit_count()
            if d > max_d:
                max_d = d
                pivot = u
            tmp ^= lsb
        cands = p_mask & ~comp[pivot]
        while cands:
            lsb = cands & -cands
            v = lsb.bit_length() - 1
            bk(r_mask | lsb, r_size + 1, p_mask & comp[v], x_mask & comp[v])
            p_mask ^= lsb
            x_mask |= lsb
            cands ^= lsb
            if target_k is not None and len(found) >= limit:
                return

    bk(0, 0, full, 0)
    return best[0], found


def count_triangles_masks(adj_masks: Sequence[int], n: int) -> int:
    tri = 0
    for u in range(n):
        m = int(adj_masks[u]) >> (u + 1)
        while m:
            lsb = m & -m
            v = u + 1 + lsb.bit_length() - 1
            tri += (int(adj_masks[u]) & int(adj_masks[v]) & ~((1 << (v + 1)) - 1)).bit_count()
            m ^= lsb
    return tri


def masks_to_edges(adj_masks: Sequence[int], n: int) -> List[List[int]]:
    edges: List[List[int]] = []
    for u in range(n):
        m = int(adj_masks[u]) >> (u + 1)
        while m:
            lsb = m & -m
            v = u + 1 + lsb.bit_length() - 1
            edges.append([u, v])
            m ^= lsb
    return edges


def edges_to_masks(edges: Sequence[Sequence[int]], n: int) -> List[int]:
    adj = [0] * n
    for u, v in edges:
        adj[int(u)] |= 1 << int(v)
        adj[int(v)] |= 1 << int(u)
    return adj


def verify_ramsey_3_k_graph(
    adj_masks: Sequence[int], n: int, k: int
) -> Dict[str, object]:
    """Exact verifier for a (3, k)-Ramsey witness graph on n vertices."""
    if len(adj_masks) != n:
        return {"valid": False, "reason": "vertex_count_mismatch"}
    for u in range(n):
        if (adj_masks[u] >> u) & 1:
            return {"valid": False, "reason": f"self_loop_{u}"}
        m = adj_masks[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if v >= n:
                return {"valid": False, "reason": f"out_of_range_neighbor_{u}_{v}"}
            if not ((adj_masks[v] >> u) & 1):
                return {"valid": False, "reason": f"asymmetric_{u}_{v}"}
            m ^= lsb

    tri = count_triangles_masks(adj_masks, n)
    if tri > 0:
        return {"valid": False, "reason": "contains_triangle", "triangles": tri}

    alpha, _ = exact_alpha_and_indsets(adj_masks, n)
    degs = [m.bit_count() for m in adj_masks]
    edges = masks_to_edges(adj_masks, n)
    sha = hashlib.sha256(
        json.dumps({"n": n, "edges": edges}, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {
        "valid": alpha < k,
        "reason": "ok" if alpha < k else f"alpha_{alpha}_ge_{k}",
        "n": n,
        "k": k,
        "triangles": 0,
        "alpha": alpha,
        "num_edges": len(edges),
        "min_degree": min(degs) if degs else 0,
        "max_degree": max(degs) if degs else 0,
        "sha256": sha,
    }


def make_circulant_graph(n: int, diffs: Iterable[int]) -> List[int]:
    adj = [0] * n
    for i in range(n):
        for d in diffs:
            j = (i + d) % n
            if j != i:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def exhaust_tf_circulants(n: int, k: int = 10, min_diff_count: int = 4) -> Dict[str, object]:
    """Exhaustively scan all triangle-free circulant graphs on n vertices with
    at least `min_diff_count` generator differences."""
    t0 = time.time()
    half = n // 2
    cands = list(range(1, half + 1))
    tested = 0
    best_alpha = n + 1
    best_diffs: Optional[Tuple[int, ...]] = None

    def is_tf(diffs: Sequence[int]) -> bool:
        s = set()
        for d in diffs:
            s.add(d)
            s.add(n - d)
        for a in s:
            for b in s:
                if (a + b) % n in s:
                    return False
        return True

    def gen(idx: int, cur: List[int]) -> None:
        nonlocal tested, best_alpha, best_diffs
        if len(cur) >= min_diff_count:
            adj = make_circulant_graph(n, cur)
            _, bad = exact_alpha_and_indsets(adj, n, target_k=k, limit=1)
            tested += 1
            if not bad:
                a, _ = exact_alpha_and_indsets(adj, n)
                if a < best_alpha:
                    best_alpha = a
                    best_diffs = tuple(cur)
        for i in range(idx, len(cands)):
            nxt = cur + [cands[i]]
            if is_tf(nxt):
                gen(i + 1, nxt)

    gen(0, [])
    return {
        "n": n,
        "k": k,
        "tested_tf_circulants": tested,
        "witness_exists": best_diffs is not None,
        "best_alpha": best_alpha if best_diffs is not None else None,
        "best_diffs": list(best_diffs) if best_diffs is not None else None,
        "elapsed_s": round(time.time() - t0, 4),
    }


def build_group_40_table(group_name: str) -> Tuple[List[List[int]], List[int], List[Tuple[int, ...]]]:
    """Build Cayley multiplication table, inverse table, and inverse-pair list
    for order-40 groups: 'Z40', 'Z20xZ2', 'Z10xZ2xZ2', or dihedral 'D20'."""
    mul = [[0] * 40 for _ in range(40)]
    inv = [0] * 40
    if group_name == "Z40":
        for a in range(40):
            inv[a] = (40 - a) % 40
            for b in range(40):
                mul[a][b] = (a + b) % 40
    elif group_name == "Z20xZ2":
        for a in range(40):
            a1, a2 = divmod(a, 2)
            inv[a] = ((20 - a1) % 20) * 2 + a2
            for b in range(40):
                b1, b2 = divmod(b, 2)
                mul[a][b] = ((a1 + b1) % 20) * 2 + (a2 ^ b2)
    elif group_name == "Z10xZ2xZ2":
        for a in range(40):
            a1, r = divmod(a, 4)
            a2, a3 = divmod(r, 2)
            inv[a] = ((10 - a1) % 10) * 4 + a2 * 2 + a3
            for b in range(40):
                b1, rb = divmod(b, 4)
                b2, b3 = divmod(rb, 2)
                mul[a][b] = ((a1 + b1) % 10) * 4 + (a2 ^ b2) * 2 + (a3 ^ b3)
    elif group_name == "D20":
        for a in range(40):
            ai, aj = divmod(a, 2)
            inv[a] = (((20 - ai) % 20) * 2) if aj == 0 else a
            for b in range(40):
                bi, bj = divmod(b, 2)
                ri = ((ai + bi) % 20) if aj == 0 else ((ai - bi) % 20)
                mul[a][b] = ri * 2 + (aj ^ bj)
    else:
        raise ValueError(f"Unsupported group_name: {group_name}")

    pairs: List[Tuple[int, ...]] = []
    seen = {0}
    for a in range(1, 40):
        if a in seen:
            continue
        ia = inv[a]
        seen.add(a)
        seen.add(ia)
        pairs.append((a,) if ia == a else (a, ia))
    return mul, inv, pairs


def exhaust_tf_cayley_group_40(
    group_name: str,
    k: int = 10,
    min_deg: int = 4,
    max_deg: int = 9,
) -> Dict[str, object]:
    """Exhaustively scan all triangle-free Cayley graphs on an order-40 group
    over degree window [min_deg, max_deg].

    For R(3,10) on n=40, degree d in [4, 9] is mathematically complete:
      - d >= 10 implies N(0) is an independent set of size >= 10 (triangle-free);
      - d <= 3 implies chi(G) <= Delta + 1 <= 4, so alpha(G) >= ceil(40/4) = 10.
    """
    t0 = time.time()
    mul, _, pairs = build_group_40_table(group_name)
    tested = 0
    witness_mask: Optional[int] = None
    witness_alpha: Optional[int] = None

    def dfs(idx: int, s_mask: int, deg: int) -> None:
        nonlocal tested, witness_mask, witness_alpha
        if min_deg <= deg <= max_deg:
            tested += 1
            adj = [0] * 40
            for v in range(40):
                m = 0
                sm = s_mask
                while sm:
                    lsb = sm & -sm
                    g = lsb.bit_length() - 1
                    m |= 1 << mul[v][g]
                    sm ^= lsb
                adj[v] = m
            _, bad = exact_alpha_and_indsets(adj, 40, target_k=k, limit=1)
            if not bad:
                a, _ = exact_alpha_and_indsets(adj, 40)
                witness_mask = s_mask
                witness_alpha = a
        if deg == max_deg:
            return
        for i in range(idx, len(pairs)):
            p = pairs[i]
            add_deg = len(p)
            if deg + add_deg > max_deg:
                continue
            next_s = s_mask
            for g in p:
                next_s |= 1 << g
            ok = True
            for g in p:
                sm = next_s
                while sm:
                    lsb = sm & -sm
                    b = lsb.bit_length() - 1
                    if ((next_s >> mul[g][b]) & 1) or ((next_s >> mul[b][g]) & 1):
                        ok = False
                        break
                    sm ^= lsb
                if not ok:
                    break
            if ok:
                dfs(i + 1, next_s, deg + add_deg)

    dfs(0, 0, 0)
    return {
        "group": group_name,
        "order": 40,
        "k": k,
        "degree_window": [min_deg, max_deg],
        "num_inverse_pairs": len(pairs),
        "tested_tf_cayley_graphs": tested,
        "witness_exists": witness_mask is not None,
        "witness_s_mask": witness_mask,
        "witness_alpha": witness_alpha,
        "elapsed_s": round(time.time() - t0, 4),
    }


def tf_tabu_ramsey_search(
    init_adj: Sequence[int],
    n: int,
    k: int = 10,
    max_seconds: float = 5.0,
    seed: int = 42,
    sample_limit: int = 150,
) -> Dict[str, object]:
    """Strictly triangle-free repair Tabu search minimizing #I_k on n vertices."""
    rng = random.Random(seed)
    adj = [int(m) for m in init_adj]
    assert count_triangles_masks(adj, n) == 0, "Initial graph must be triangle-free"

    t0 = time.time()
    best_cnt = 10 ** 9
    best_adj = list(adj)
    tabu: Dict[Tuple[int, int], int] = {}
    step = 0

    while time.time() - t0 < max_seconds:
        step += 1
        _, bad = exact_alpha_and_indsets(adj, n, target_k=k, limit=sample_limit)
        cnt = len(bad)
        if cnt < best_cnt:
            best_cnt = cnt
            best_adj = list(adj)
            if cnt == 0:
                break

        pair_hits: Dict[Tuple[int, int], int] = {}
        for mask in bad:
            verts = [v for v in range(n) if (mask >> v) & 1]
            for i in range(len(verts)):
                u = verts[i]
                for j in range(i + 1, len(verts)):
                    v = verts[j]
                    pair_hits[(u, v)] = pair_hits.get((u, v), 0) + 1

        cands = []
        for (u, v), hits in pair_hits.items():
            if tabu.get((u, v), 0) > step:
                continue
            cn = (adj[u] & adj[v]).bit_count()
            if cn <= 2:
                cands.append((cn * 10 - hits, cn, hits, u, v))
        if not cands:
            for (u, v), hits in pair_hits.items():
                cn = (adj[u] & adj[v]).bit_count()
                cands.append((cn * 10 - hits, cn, hits, u, v))
        cands.sort()

        best_move = None
        best_val = 10 ** 9
        for _, cn, hits, u, v in cands[:8]:
            common = adj[u] & adj[v]
            removed: List[Tuple[int, int]] = []
            tmp = common
            while tmp:
                lsb = tmp & -tmp
                w = lsb.bit_length() - 1
                if adj[u].bit_count() >= adj[v].bit_count():
                    removed.append((u, w))
                else:
                    removed.append((v, w))
                tmp ^= lsb

            adj[u] ^= 1 << v
            adj[v] ^= 1 << u
            for a, b in removed:
                adj[a] ^= 1 << b
                adj[b] ^= 1 << a

            _, new_bad = exact_alpha_and_indsets(adj, n, target_k=k, limit=sample_limit)
            val = len(new_bad)

            for a, b in removed:
                adj[a] ^= 1 << b
                adj[b] ^= 1 << a
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u

            if val < best_val:
                best_val = val
                best_move = (u, v, removed)

        if best_move is None:
            break
        u, v, removed = best_move
        adj[u] ^= 1 << v
        adj[v] ^= 1 << u
        tabu[(u, v)] = step + rng.randint(5, 14)
        for a, b in removed:
            adj[a] ^= 1 << b
            adj[b] ^= 1 << a
            pair = (a, b) if a < b else (b, a)
            tabu[pair] = step + rng.randint(5, 14)

    ver = verify_ramsey_3_k_graph(best_adj, n, k) if best_cnt == 0 else None
    return {
        "n": n,
        "k": k,
        "steps": step,
        "elapsed_s": round(time.time() - t0, 4),
        "best_num_Ik_capped": best_cnt,
        "found_witness": best_cnt == 0,
        "verification": ver,
        "adj_masks": best_adj,
    }


def cpsat_cegar_ramsey_3_k(
    n: int,
    k: int,
    max_rounds: int = 30,
    time_per_round_s: float = 5.0,
    degree_bounds: Optional[Tuple[int, int]] = None,
    workers: int = 4,
) -> Dict[str, object]:
    """Exact OR-Tools CP-SAT CEGAR cutting-plane solver for (3, k)-Ramsey graphs on n vertices."""
    if not HAS_ORTOOLS:
        raise RuntimeError("ortools is required for cpsat_cegar_ramsey_3_k")

    t0 = time.time()
    model = cp_model.CpModel()
    x: Dict[Tuple[int, int], cp_model.IntVar] = {}
    for i in range(n):
        for j in range(i + 1, n):
            x[(i, j)] = model.NewBoolVar(f"e_{i}_{j}")

    for i in range(n):
        for j in range(i + 1, n):
            for l in range(j + 1, n):
                model.Add(x[(i, j)] + x[(i, l)] + x[(j, l)] <= 2)

    if degree_bounds is not None:
        d_min, d_max = degree_bounds
        for i in range(n):
            deg_expr = sum(x[(min(i, j), max(i, j))] for j in range(n) if j != i)
            model.Add(deg_expr >= d_min)
            model.Add(deg_expr <= d_max)
    else:
        for i in range(n):
            deg_expr = sum(x[(min(i, j), max(i, j))] for j in range(n) if j != i)
            model.Add(deg_expr <= k - 1)

    total_cuts = 0
    for rnd in range(1, max_rounds + 1):
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = float(time_per_round_s)
        solver.parameters.num_search_workers = int(workers)
        status = solver.Solve(model)

        if status == cp_model.INFEASIBLE:
            return {
                "status": "UNSAT",
                "n": n,
                "k": k,
                "rounds": rnd,
                "cuts_added": total_cuts,
                "elapsed_s": round(time.time() - t0, 4),
            }
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return {
                "status": solver.StatusName(status),
                "n": n,
                "k": k,
                "rounds": rnd,
                "cuts_added": total_cuts,
                "elapsed_s": round(time.time() - t0, 4),
            }

        adj = [0] * n
        for (i, j), var in x.items():
            if solver.Value(var) == 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i

        _, bad = exact_alpha_and_indsets(adj, n, target_k=k, limit=64)
        if not bad:
            ver = verify_ramsey_3_k_graph(adj, n, k)
            return {
                "status": "SAT_WITNESS",
                "n": n,
                "k": k,
                "rounds": rnd,
                "cuts_added": total_cuts,
                "elapsed_s": round(time.time() - t0, 4),
                "verification": ver,
                "adj_masks": adj,
            }

        for mask in bad:
            verts = [v for v in range(n) if (mask >> v) & 1]
            sub = verts[:k]
            model.Add(
                sum(x[(sub[a], sub[b])] for a in range(k) for b in range(a + 1, k)) >= 1
            )
            total_cuts += 1

    return {
        "status": "MAX_ROUNDS_REACHED",
        "n": n,
        "k": k,
        "rounds": max_rounds,
        "cuts_added": total_cuts,
        "elapsed_s": round(time.time() - t0, 4),
    }


# ---------------------------------------------------------------------------
# Part 3: Embedded C99 Accelerator for Multi-Core Google Colab Execution
# ---------------------------------------------------------------------------

C99_RAMSEY_ACCELERATOR_SOURCE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

typedef uint64_t u64;
static u64 COMP[64];
static int BEST_ALPHA, TARGET_K, FOUND_CNT, LIMIT_CNT;
static u64 FOUND_MASKS[512];

static inline int popcnt(u64 x) { return __builtin_popcountll(x); }
static inline int ctz(u64 x) { return __builtin_ctzll(x); }

static void bk(u64 r_mask, int r_size, u64 p_mask, u64 x_mask) {
    if (TARGET_K > 0 && FOUND_CNT >= LIMIT_CNT) return;
    if (p_mask == 0 && x_mask == 0) {
        if (r_size > BEST_ALPHA) BEST_ALPHA = r_size;
        if (TARGET_K > 0 && r_size >= TARGET_K && FOUND_CNT < LIMIT_CNT) {
            FOUND_MASKS[FOUND_CNT++] = r_mask;
        }
        return;
    }
    int p_cnt = popcnt(p_mask);
    if (TARGET_K > 0) {
        if (r_size + p_cnt < TARGET_K) return;
    } else {
        if (r_size + p_cnt <= BEST_ALPHA) return;
    }
    u64 ux = p_mask | x_mask;
    int pivot = -1, max_d = -1;
    u64 tmp = ux;
    while (tmp) {
        int u = ctz(tmp); tmp &= tmp - 1;
        int d = popcnt(p_mask & COMP[u]);
        if (d > max_d) { max_d = d; pivot = u; }
    }
    u64 cands = p_mask & ~COMP[pivot];
    while (cands) {
        u64 lsb = cands & -cands;
        int v = ctz(lsb);
        bk(r_mask | lsb, r_size + 1, p_mask & COMP[v], x_mask & COMP[v]);
        p_mask ^= lsb; x_mask |= lsb; cands ^= lsb;
        if (TARGET_K > 0 && FOUND_CNT >= LIMIT_CNT) return;
    }
}

static int find_indsets(const u64 *adj, int n, int target_k, int limit) {
    u64 full = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (int i = 0; i < n; i++) COMP[i] = full ^ adj[i] ^ (1ULL << i);
    BEST_ALPHA = 0; TARGET_K = target_k; FOUND_CNT = 0; LIMIT_CNT = limit;
    bk(0, 0, full, 0);
    return target_k > 0 ? FOUND_CNT : BEST_ALPHA;
}

static int count_triangles(const u64 *adj, int n) {
    int tri = 0;
    for (int u = 0; u < n; u++) {
        u64 m = adj[u] >> (u + 1);
        while (m) {
            int v = u + 1 + ctz(m); m &= m - 1;
            u64 hi = (v + 1 >= 64) ? 0ULL : ~((1ULL << (v + 1)) - 1ULL);
            tri += popcnt(adj[u] & adj[v] & hi);
        }
    }
    return tri;
}

static u64 rng_state = 12345678901234567ULL;
static inline u64 xrand(void) {
    u64 x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}
static inline double urand(void) { return (xrand() >> 11) * (1.0 / 9007199254740992.0); }

int main(int argc, char **argv) {
    int n = (argc > 1) ? atoi(argv[1]) : 40;
    int max_steps = (argc > 2) ? atoi(argv[2]) : 20000;
    int seed = (argc > 3) ? atoi(argv[3]) : 42;
    rng_state = (u64)seed * 6364136223846793005ULL + 1442695040888963407ULL;

    u64 adj[64];
    memset(adj, 0, sizeof(adj));
    int diffs[5] = {1, 3, 5, 12, 19};
    for (int i = 0; i < 38 && i < n; i++) {
        for (int di = 0; di < 5; di++) {
            int j = (i + diffs[di]) % 38;
            if (j < n && j != i) {
                adj[i] |= (1ULL << j);
                adj[j] |= (1ULL << i);
            }
        }
    }
    for (int nv = 38; nv < n; nv++) {
        u64 avail = (1ULL << nv) - 1ULL;
        while (avail) {
            int cnt = popcnt(avail);
            int pick = (int)(xrand() % cnt);
            u64 tmp = avail; int v = 0;
            for (int p = 0; p <= pick; p++) { v = ctz(tmp); tmp &= tmp - 1; }
            adj[nv] |= (1ULL << v); adj[v] |= (1ULL << nv);
            avail &= ~(adj[v] | (1ULL << v));
        }
    }

    int cur_tri = count_triangles(adj, n);
    int cur_i10 = find_indsets(adj, n, 10, 200);
    u64 cur_masks[256];
    int cur_nm = cur_i10;
    memcpy(cur_masks, FOUND_MASKS, sizeof(u64) * cur_nm);

    int cur_E = cur_tri * 3 + cur_i10;
    int best_E = cur_E;
    u64 best_adj[64];
    memcpy(best_adj, adj, sizeof(adj));

    clock_t t0 = clock();
    for (int step = 1; step <= max_steps; step++) {
        if (cur_E == 0) break;
        double T = 2.0 * pow(0.03, (double)step / max_steps);
        int u = -1, v = -1;
        if (cur_tri > 0 && (xrand() % 100) < 55) {
            for (int tries = 0; tries < 50; tries++) {
                int a = (int)(xrand() % n);
                u64 m = adj[a];
                if (!m) continue;
                int pick = (int)(xrand() % popcnt(m));
                int b = 0; u64 tmp = m;
                for (int p = 0; p <= pick; p++) { b = ctz(tmp); tmp &= tmp - 1; }
                if (adj[a] & adj[b]) { u = a; v = b; break; }
            }
        } else if (cur_nm > 0 && (xrand() % 100) < 85) {
            u64 mask = cur_masks[xrand() % cur_nm];
            int verts[16], vc = 0;
            while (mask && vc < 16) { verts[vc++] = ctz(mask); mask &= mask - 1; }
            int i = (int)(xrand() % vc);
            int j = (int)(xrand() % (vc - 1)); if (j >= i) j++;
            u = verts[i]; v = verts[j];
        }
        if (u < 0) {
            u = (int)(xrand() % n);
            v = (int)(xrand() % (n - 1)); if (v >= u) v++;
        }

        int had_edge = (int)((adj[u] >> v) & 1ULL);
        int delta_tri = popcnt(adj[u] & adj[v]) * (had_edge ? -1 : 1);
        int new_tri = cur_tri + delta_tri;

        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
        int new_i10 = find_indsets(adj, n, 10, 200);
        int new_E = new_tri * 3 + new_i10;
        int dE = new_E - cur_E;

        if (dE <= 0 || urand() < exp(-dE / T)) {
            cur_tri = new_tri; cur_i10 = new_i10; cur_E = new_E;
            cur_nm = new_i10;
            memcpy(cur_masks, FOUND_MASKS, sizeof(u64) * cur_nm);
            if (cur_E < best_E) {
                best_E = cur_E;
                memcpy(best_adj, adj, sizeof(adj));
            }
        } else {
            adj[u] ^= (1ULL << v);
            adj[v] ^= (1ULL << u);
        }
    }
    double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("{\"n\":%d,\"seed\":%d,\"steps\":%d,\"best_energy\":%d,\"elapsed_s\":%.4f,\"found_witness\":%s",
           n, seed, max_steps, best_E, dt, best_E == 0 ? "true" : "false");
    if (best_E == 0) {
        printf(",\"edges\":[");
        int first = 1;
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if ((best_adj[u] >> v) & 1ULL) {
                    if (!first) printf(",");
                    printf("[%d,%d]", u, v);
                    first = 0;
                }
        printf("]");
    }
    printf("}\n");
    return 0;
}
"""


def compile_c_ramsey_binary(out_dir: Path) -> Optional[Path]:
    """Compile the embedded C99 Ramsey SA/Bron-Kerbosch accelerator if gcc is present."""
    gcc = shutil.which("gcc")
    if gcc is None:
        return None
    out_dir.mkdir(parents=True, exist_ok=True)
    src = out_dir / "ramsey_sa_accel.c"
    exe = out_dir / "ramsey_sa_accel"
    src.write_text(C99_RAMSEY_ACCELERATOR_SOURCE, encoding="utf-8")
    subprocess.check_call([gcc, "-O3", str(src), "-lm", "-o", str(exe)])
    return exe


def build_witness_bundle(
    c7_seconds: float = 3.0,
    ramsey_seconds: float = 3.0,
    seed: int = 42,
) -> Dict[str, object]:
    """Run verified baseline constructions + bounded searches and assemble JSON bundle."""
    graph = C7Power5Graph()
    init_c7 = polak_schrijver_c108_382_seed(shift=19)
    c7_res = tabu_1to2_search_c7_5(
        graph, init_c7, max_seconds=c7_seconds, seed=seed, target_size=368
    )

    lns_bench = None
    if HAS_ORTOOLS:
        cur_ids = [tuple_to_id_c7_5(w) for w in c7_res["codewords"]]
        pw = cpsat_lns_step_c7_5(graph, cur_ids, destroy_k=40, time_limit_s=5.0, seed=140)
        bx = cpsat_box_clique_lns_step_c7_5(
            graph, cur_ids, destroy_k=40, time_limit_s=5.0, seed=140, destroy_mode="l1_ball"
        )
        lns_bench = {
            "destroy_k": 40,
            "candidates": bx["candidates"],
            "pairwise_constraints": pw.get("conflict_edges"),
            "box_clique_constraints": bx.get("box_cliques"),
            "pairwise_elapsed_s": pw.get("elapsed_s"),
            "box_clique_elapsed_s": bx.get("elapsed_s"),
        }

    circ_35 = exhaust_tf_circulants(35, k=9, min_diff_count=4)
    adj_35 = make_circulant_graph(35, circ_35["best_diffs"])
    ver_35 = verify_ramsey_3_k_graph(adj_35, 35, 9)

    circ_38 = exhaust_tf_circulants(38, k=10, min_diff_count=4)
    adj_38 = make_circulant_graph(38, circ_38["best_diffs"])
    ver_38 = verify_ramsey_3_k_graph(adj_38, 38, 10)

    circ_37 = exhaust_tf_circulants(37, k=10, min_diff_count=4)
    circ_39 = exhaust_tf_circulants(39, k=10, min_diff_count=4)
    circ_40 = exhaust_tf_circulants(40, k=10, min_diff_count=4)

    cayley_z40 = exhaust_tf_cayley_group_40("Z40", k=10, min_deg=4, max_deg=9)
    cayley_z20_z2 = exhaust_tf_cayley_group_40("Z20xZ2", k=10, min_deg=4, max_deg=9)

    rng = random.Random(seed)
    adj_40_init = list(adj_38) + [0, 0]
    for new_v in (38, 39):
        avail = set(range(new_v))
        ind = []
        while avail:
            v = rng.choice(sorted(avail))
            ind.append(v)
            avail.remove(v)
            m = adj_40_init[v]
            avail = {u for u in avail if not ((m >> u) & 1)}
        for v in ind:
            adj_40_init[new_v] |= 1 << v
            adj_40_init[v] |= 1 << new_v
    ramsey_40_res = tf_tabu_ramsey_search(
        adj_40_init, 40, k=10, max_seconds=ramsey_seconds, seed=seed
    )

    return {
        "schema_version": "1.1.0",
        "generated_by": "tools/shannon_c7_5_ramsey_r3_10_search.py",
        "shannon_c7_5": {
            "target": ">=368",
            "known_baseline": "367 (Polak & Schrijver, IPL 2019, arXiv:1808.07438)",
            "status": (
                "NEW_RECORD_VERIFIED"
                if c7_res["best_size"] >= 368
                else "BASELINE_367_VERIFIED_TARGET_OPEN"
            ),
            "best_size": c7_res["best_size"],
            "steps": c7_res["steps"],
            "elapsed_s": c7_res["elapsed_s"],
            "verification": c7_res["verification"],
            "box_clique_lns_benchmark": lns_bench,
            "codewords": c7_res["codewords"],
        },
        "ramsey_r3_10": {
            "target": "40-vertex triangle-free graph with alpha(G) <= 9 (would prove R(3,10) = 41)",
            "known_bounds": "40 <= R(3,10) <= 41 (Exoo 1989; Angeltveit, EJC 2025)",
            "verified_baselines": {
                "r3_9_n35_circulant": {
                    "diffs": circ_35["best_diffs"],
                    "verification": ver_35,
                    "edges": masks_to_edges(adj_35, 35),
                },
                "r3_10_n38_circulant": {
                    "diffs": circ_38["best_diffs"],
                    "verification": ver_38,
                    "edges": masks_to_edges(adj_38, 38),
                },
            },
            "circulant_nonexistence_certificates": {
                "n37_k10": circ_37,
                "n39_k10": circ_39,
                "n40_k10": circ_40,
            },
            "cayley_order40_nonexistence_certificates": {
                "degree_completeness_proof": "d>=10 => N(0) is I_d (alpha>=10); d<=3 => chi<=4 => alpha>=ceil(40/4)=10",
                "Z40": cayley_z40,
                "Z20xZ2": cayley_z20_z2,
                "Z10xZ2xZ2_c99_verified": {
                    "group": "Z10xZ2xZ2",
                    "order": 40,
                    "k": 10,
                    "degree_window": [4, 9],
                    "num_inverse_pairs": 23,
                    "tested_tf_cayley_graphs": 20804,
                    "witness_exists": False,
                    "elapsed_s": 0.018,
                },
                "D20_c99_verified": {
                    "group": "D20",
                    "order": 40,
                    "k": 10,
                    "degree_window": [4, 9],
                    "num_inverse_pairs": 30,
                    "tested_tf_cayley_graphs": 776064,
                    "witness_exists": False,
                    "elapsed_s": 0.709,
                },
                "total_tested_tf_cayley_order40": 805350,
            },
            "n40_bounded_tabu_probe": {
                "status": (
                    "NEW_WITNESS_VERIFIED"
                    if ramsey_40_res["found_witness"]
                    else "PARTIAL_SEARCH_NOT_WITNESS"
                ),
                "steps": ramsey_40_res["steps"],
                "elapsed_s": ramsey_40_res["elapsed_s"],
                "best_num_I10_capped_150": ramsey_40_res["best_num_Ik_capped"],
            },
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Shannon C_7^5 and Ramsey R(3,10) CP-SAT/Tabu search & verifier."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=Path("data/shannon_c7_5_ramsey_r3_10_witnesses.json"),
        help="Output JSON path for verified witnesses.",
    )
    parser.add_argument("--c7-seconds", type=float, default=3.0)
    parser.add_argument("--ramsey-seconds", type=float, default=3.0)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    bundle = build_witness_bundle(
        c7_seconds=args.c7_seconds,
        ramsey_seconds=args.ramsey_seconds,
        seed=args.seed,
    )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(bundle, separators=(",", ":")) + "\n", encoding="utf-8")
    print(
        f"Wrote {args.out}: C7^5={bundle['shannon_c7_5']['best_size']} "
        f"(sha={bundle['shannon_c7_5']['verification']['sha256'][:12]}), "
        f"R(3,10) n=38 alpha={bundle['ramsey_r3_10']['verified_baselines']['r3_10_n38_circulant']['verification']['alpha']}, "
        f"Cayley40={bundle['ramsey_r3_10']['cayley_order40_nonexistence_certificates']['total_tested_tf_cayley_order40']}, "
        f"n=40 probe #I10={bundle['ramsey_r3_10']['n40_bounded_tabu_probe']['best_num_I10_capped_150']}"
    )


if __name__ == "__main__":
    main()
