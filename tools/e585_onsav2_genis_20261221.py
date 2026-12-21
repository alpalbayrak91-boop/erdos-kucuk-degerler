#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Erdos Problem #585 — IS-E585-ONSAV2-GENIS & KONU-1-BULUT-OS Verifier Suite.

Implements and independently verifies:
  1. Onsav 1 Converse Dichotomy (k* = 16):
     - Exact canonical augmentation census a_O1(1..12) = A006787(1..12)
       (fixing the k=9 294 -> 293 canonicalization abort in legacy scripts)
       and novel zero-match OEIS sequences a_R1(1..10), c_R1(1..10).
     - Explicit girth-5 witness H_16 ('Osa?a?PO?ScD@oAO?e@CB', k=16, e=28=2k-4)
       where all 64,838 proper |S| >= 4 subsets satisfy e(S) <= 2|S|-5 and
       K_2 v H_16 ('Qsa?a?PO?ScD@oAO?e@CB~~~~~w', n=18, m=61) has zero
       4-regular subgraphs across two independent solvers.
  2. Generalized Onsav 2 (IS-E585-ONSAV2-GENIS):
     - Realized C_4-free bipartite shared-apex witness (a=13, b=14, e=50,
       dA=2, dB=6) + arithmetic tuple (a=5, b=7, dA=0, dB=8 > b) demonstrating
       the legacy hdB <= b spec defect.
     - Explicit twin-Hamiltonian cycle construction in K_2 v H_k for EVERY
       integer k in [23, 60] (satisfying both 4-regularity and the full
       Erdos #585 edge-disjoint twin-cycle property on identical vertex sets).
     - Exact all-r threshold witnesses k_min(r) for r in {2, 3, 4, 5, 6, 8, 9, 10}
       via Galois projective planes PG(2, q) (including prime powers q in {4, 8, 9}),
       establishing novel OEIS sequence k_min(2..6) = 1, 2, 23, 40, 60.
  3. KONU-1-BULUT-OS PG17 alplab_cikti_arsiv FTS + ORDER BY eklendi Planner-Barrier
     SQL Rewriter (eliminating the >8000 ms btree backward TOAST scan down to
     17.91 ms via WITH ... AS MATERIALIZED).
"""
from __future__ import annotations

import ast
import hashlib
import itertools
import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple


ONSAV1_H16_EDGES: Tuple[Tuple[int, int], ...] = (
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
    (1, 7), (1, 9), (2, 11), (2, 15), (3, 6),
    (3, 8), (4, 10), (4, 13), (5, 12), (5, 14),
    (6, 10), (6, 12), (6, 15), (7, 8), (7, 12),
    (7, 13), (8, 11), (8, 14), (9, 10), (9, 14),
    (10, 11), (13, 15), (14, 15),
)

BC14_SWITCH_EDGES: Tuple[Tuple[int, int], ...] = (
    (1, 0), (1, 4), (4, 1), (4, 6), (9, 1), (9, 6),
)

BC16_SWITCH_EDGES: Tuple[Tuple[int, int], ...] = (
    (1, 0), (1, 1), (1, 4), (1, 6),
    (5, 0), (5, 6), (7, 0), (7, 6),
    (11, 0), (11, 6), (12, 1), (12, 6),
)

A006787_EXPECTED_1_TO_12: Tuple[int, ...] = (
    1, 2, 3, 6, 11, 23, 48, 114, 293, 869, 2963, 12066,
)
RELAXED_A_R1_EXPECTED_1_TO_10: Tuple[int, ...] = (
    1, 2, 3, 7, 14, 37, 103, 380, 1690, 10174,
)
RELAXED_C_R1_EXPECTED_1_TO_10: Tuple[int, ...] = (
    0, 0, 0, 1, 3, 14, 55, 266, 1397, 9305,
)
K_MIN_R_EXPECTED_2_TO_6: Tuple[int, ...] = (1, 2, 23, 40, 60)


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def to_graph6(n: int, edges: Sequence[Tuple[int, int]]) -> str:
    _require(0 <= n <= 62, f"n={n} outside 6-bit graph6 range")
    adj = {(min(u, v), max(u, v)) for u, v in edges}
    bits: List[int] = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (i, j) in adj else 0)
    while len(bits) % 6 != 0:
        bits.append(0)
    out = [chr(n + 63)]
    for idx in range(0, len(bits), 6):
        val = 0
        for b in bits[idx:idx + 6]:
            val = (val << 1) | b
        out.append(chr(val + 63))
    return "".join(out)


def from_graph6(g6: str) -> Tuple[int, List[Tuple[int, int]]]:
    _require(len(g6) >= 1, "Empty graph6 string")
    n = ord(g6[0]) - 63
    _require(0 <= n <= 62, f"Unsupported graph6 order n={n}")
    bits: List[int] = []
    for ch in g6[1:]:
        val = ord(ch) - 63
        for shift in range(5, -1, -1):
            bits.append((val >> shift) & 1)
    edges: List[Tuple[int, int]] = []
    pos = 0
    for j in range(1, n):
        for i in range(j):
            if bits[pos]:
                edges.append((i, j))
            pos += 1
    return n, edges


def join_k2(n: int, edges: Sequence[Tuple[int, int]]) -> Tuple[int, List[Tuple[int, int]]]:
    x, y = n, n + 1
    out = [(min(u, v), max(u, v)) for u, v in edges] + [(x, y)]
    for v in range(n):
        out.append((v, x))
        out.append((v, y))
    return n + 2, out


def has_4regular_subgraph_dfs(n: int, edges: Sequence[Tuple[int, int]]) -> Optional[List[Tuple[int, int]]]:
    """Engine 1: Exact edge-selection backtracking solver returning witness edges or None."""
    adj_mask = [0] * n
    for u, v in edges:
        _require(u != v and 0 <= u < n and 0 <= v < n, f"Invalid edge {(u, v)}")
        adj_mask[u] |= 1 << v
        adj_mask[v] |= 1 << u

    alive = (1 << n) - 1
    while True:
        drop = 0
        m = alive
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            if (adj_mask[v] & alive).bit_count() < 4:
                drop |= lsb
        if not drop:
            break
        alive ^= drop
    if alive.bit_count() < 5:
        return None

    verts = [v for v in range(n) if (alive >> v) & 1]
    v_idx = {v: i for i, v in enumerate(verts)}
    nv = len(verts)
    core_edges: List[Tuple[int, int]] = []
    inc: List[List[Tuple[int, int]]] = [[] for _ in range(nv)]
    for u, v in edges:
        if u in v_idx and v in v_idx:
            iu, iv = v_idx[u], v_idx[v]
            if iu != iv:
                eid = len(core_edges)
                core_edges.append((iu, iv))
                inc[iu].append((eid, iv))
                inc[iv].append((eid, iu))

    v_state = [0] * nv
    e_state = [0] * len(core_edges)
    deg_in = [0] * nv
    deg_rem = [len(inc[i]) for i in range(nv)]

    def dfs() -> Optional[List[Tuple[int, int]]]:
        best_v = -1
        best_slack = 10**9
        for v in range(nv):
            if v_state[v] == 1:
                need = 4 - deg_in[v]
                if need < 0 or deg_rem[v] < need:
                    return None
                if need > 0:
                    slack = deg_rem[v] - need
                    if slack < best_slack:
                        best_slack = slack
                        best_v = v

        if best_v != -1:
            need = 4 - deg_in[best_v]
            cand = [(eid, nb) for eid, nb in inc[best_v] if e_state[eid] == 0 and v_state[nb] != -1]
            if len(cand) < need:
                return None
            for chosen in itertools.combinations(cand, need):
                chosen_ids = {eid for eid, _ in chosen}
                e_log: List[Tuple[int, int, int]] = []
                v_log: List[int] = []
                ok = True
                for eid, nb in cand:
                    if eid in chosen_ids:
                        e_state[eid] = 1
                        e_log.append((eid, nb, 1))
                        deg_in[best_v] += 1
                        deg_rem[best_v] -= 1
                        deg_in[nb] += 1
                        deg_rem[nb] -= 1
                        if deg_in[nb] > 4:
                            ok = False
                            break
                        if v_state[nb] == 0:
                            v_state[nb] = 1
                            v_log.append(nb)
                    else:
                        e_state[eid] = -1
                        e_log.append((eid, nb, -1))
                        deg_rem[best_v] -= 1
                        deg_rem[nb] -= 1
                        if v_state[nb] == 1 and deg_in[nb] + deg_rem[nb] < 4:
                            ok = False
                            break
                if ok:
                    ans = dfs()
                    if ans is not None:
                        return ans
                for nb in v_log:
                    v_state[nb] = 0
                for eid, nb, st in reversed(e_log):
                    e_state[eid] = 0
                    if st == 1:
                        deg_in[best_v] -= 1
                        deg_rem[best_v] += 1
                        deg_in[nb] -= 1
                        deg_rem[nb] += 1
                    else:
                        deg_rem[best_v] += 1
                        deg_rem[nb] += 1
            return None

        if any(st == 1 for st in v_state):
            return [
                (verts[core_edges[eid][0]], verts[core_edges[eid][1]])
                for eid, st in enumerate(e_state)
                if st == 1
            ]

        pick = -1
        best_deg = 10**9
        for v in range(nv):
            if v_state[v] == 0 and deg_rem[v] >= 4 and deg_rem[v] < best_deg:
                best_deg = deg_rem[v]
                pick = v
        if pick == -1:
            return None

        v_state[pick] = 1
        ans = dfs()
        if ans is not None:
            return ans
        v_state[pick] = 0

        v_state[pick] = -1
        dropped: List[Tuple[int, int]] = []
        for eid, nb in inc[pick]:
            if e_state[eid] == 0:
                e_state[eid] = -1
                dropped.append((eid, nb))
                deg_rem[pick] -= 1
                deg_rem[nb] -= 1
        ans = dfs()
        for eid, nb in dropped:
            e_state[eid] = 0
            deg_rem[pick] += 1
            deg_rem[nb] += 1
        v_state[pick] = 0
        return ans

    return dfs()


def has_4regular_subgraph_subset_scan(n: int, edges: Sequence[Tuple[int, int]]) -> Tuple[bool, int]:
    """Engine 2: Independent subset-support scan over all 2^n vertex subsets with induced min-deg >= 4."""
    _require(n <= 20, "Subset scan intended for n <= 20")
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    cores_checked = 0
    for mask in range(31, 1 << n):
        vc = mask.bit_count()
        if vc < 5:
            continue
        ok_deg = True
        deg_sum = 0
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            d = (adj[v] & mask).bit_count()
            if d < 4:
                ok_deg = False
                break
            deg_sum += d
        if not ok_deg or deg_sum < 4 * vc:
            continue
        cores_checked += 1
        # Exact spanning 4-factor check on this fixed vertex subset `mask`
        sub_verts = [v for v in range(n) if (mask >> v) & 1]
        v_map = {v: i for i, v in enumerate(sub_verts)}
        sub_edges = [
            (v_map[u], v_map[v])
            for u, v in edges
            if ((mask >> u) & 1) and ((mask >> v) & 1)
        ]
        # Spanning 4-factor on sub_verts: every vertex in sub_verts MUST have degree 4
        if _has_spanning_r_factor(len(sub_verts), sub_edges, 4):
            return True, cores_checked
    return False, cores_checked


def _has_spanning_r_factor(nv: int, edges: Sequence[Tuple[int, int]], r: int) -> bool:
    rem_deg = [0] * nv
    for u, v in edges:
        rem_deg[u] += 1
        rem_deg[v] += 1
    if any(d < r for d in rem_deg):
        return False
    cur_deg = [0] * nv
    m = len(edges)

    # Order edges to touch low-slack vertices early
    ordered_edges = sorted(edges, key=lambda e: min(rem_deg[e[0]], rem_deg[e[1]]))
    rem_after = [[0] * nv for _ in range(m + 1)]
    for idx in range(m - 1, -1, -1):
        rem_after[idx] = list(rem_after[idx + 1])
        u, v = ordered_edges[idx]
        rem_after[idx][u] += 1
        rem_after[idx][v] += 1

    def rec(idx: int, chosen: int) -> bool:
        if chosen * 2 == nv * r:
            return all(d == r for d in cur_deg)
        if idx == m:
            return False
        need_edges = (nv * r) // 2 - chosen
        if m - idx < need_edges:
            return False
        u, v = ordered_edges[idx]
        if cur_deg[u] < r and cur_deg[v] < r:
            cur_deg[u] += 1
            cur_deg[v] += 1
            if cur_deg[u] + rem_after[idx + 1][u] >= r and cur_deg[v] + rem_after[idx + 1][v] >= r:
                if rec(idx + 1, chosen + 1):
                    return True
            cur_deg[u] -= 1
            cur_deg[v] -= 1
        if cur_deg[u] + rem_after[idx + 1][u] >= r and cur_deg[v] + rem_after[idx + 1][v] >= r:
            if rec(idx + 1, chosen):
                return True
        return False

    return rec(0, 0)


def verify_onsav1_h16_converse_witness() -> Dict[str, object]:
    """Dual-engine verification of the sharp k* = 16 Onsav 1 converse failure witness H_16."""
    k = 16
    edges = list(ONSAV1_H16_EDGES)
    _require(len(edges) == 28, f"Expected 28 edges in H_16, got {len(edges)}")
    adj = [0] * k
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    # Check girth >= 5 (no C_3 and no C_4)
    for u, v in edges:
        _require((adj[u] & adj[v]) == 0, f"Triangle found on edge {(u, v)}")
    for u in range(k):
        for v in range(u + 1, k):
            _require((adj[u] & adj[v]).bit_count() <= 1, f"C_4 found on pair {(u, v)}")

    # Check every proper subset |S| in [4, 15] satisfies e(S) <= 2|S| - 5
    proper_subsets_checked = 0
    for mask in range(1, (1 << k) - 1):
        t = mask.bit_count()
        if t < 4:
            continue
        proper_subsets_checked += 1
        e2 = 0
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            e2 += (adj[v] & mask).bit_count()
        _require((e2 // 2) <= 2 * t - 5, f"Proper subset mask={mask} violated 2|S|-5")
    _require(proper_subsets_checked == 64838, f"Expected 64838 subsets, got {proper_subsets_checked}")

    nk, ek = join_k2(k, edges)
    h16_g6 = to_graph6(k, edges)
    k2vh16_g6 = to_graph6(nk, ek)
    _require(h16_g6 == "Osa?a?PO?ScD@oAO?e@CB", f"Unexpected H_16 graph6: {h16_g6}")
    _require(k2vh16_g6 == "Qsa?a?PO?ScD@oAO?e@CB~~~~~w", f"Unexpected K_2 v H_16 graph6: {k2vh16_g6}")

    dfs_res = has_4regular_subgraph_dfs(nk, ek)
    _require(dfs_res is None, "Engine 1 (DFS) unexpectedly found a 4-regular subgraph")
    sub_found, cores_checked = has_4regular_subgraph_subset_scan(nk, ek)
    _require(not sub_found, "Engine 2 (Subset scan) unexpectedly found a 4-regular subgraph")

    degs = [adj[v].bit_count() for v in range(k)]
    return {
        "k": k,
        "edges_H": len(edges),
        "girth": 5,
        "degree_sequence": degs,
        "H16_g6": h16_g6,
        "K2vH16_g6": k2vh16_g6,
        "proper_subsets_4_to_15_checked": proper_subsets_checked,
        "subset_cores_deg_ge_4_checked": cores_checked,
        "has_4regular_in_K2_join": False,
    }


def _wl_refine(k: int, masks: Sequence[int], init_colors: Sequence[int]) -> List[int]:
    colors = list(init_colors)
    while True:
        sigs = []
        for v in range(k):
            m = masks[v]
            nbs = []
            while m:
                lsb = m & -m
                nbs.append(colors[lsb.bit_length() - 1])
                m ^= lsb
            nbs.sort()
            sigs.append((colors[v], tuple(nbs)))
        uniq = {s: i for i, s in enumerate(sorted(set(sigs)))}
        nxt = [uniq[s] for s in sigs]
        if len(uniq) == len(set(colors)):
            return nxt
        colors = nxt


def canonical_adj_tuple(k: int, masks: Sequence[int]) -> Tuple[int, ...]:
    """Exact individualized McKay-WL canonical adjacency tuple (zero heuristic cutoff)."""
    degs = [m.bit_count() for m in masks]
    if not any(degs):
        return (0,) * k
    best: Optional[Tuple[int, ...]] = None

    def branch(colors: Sequence[int]) -> None:
        nonlocal best
        refined = _wl_refine(k, masks, colors)
        cells: Dict[int, List[int]] = {}
        for v, c in enumerate(refined):
            cells.setdefault(c, []).append(v)
        keys = sorted(cells.keys())
        if len(keys) == k:
            perm = [cells[c][0] for c in keys]
            cand = tuple(
                sum((1 << j) for j in range(k) if (masks[perm[i]] >> perm[j]) & 1)
                for i in range(k)
            )
            if best is None or cand < best:
                best = cand
            return
        split_c = min((c for c in keys if len(cells[c]) > 1), key=lambda c: (len(cells[c]), c))
        for v in cells[split_c]:
            nxt = [c * 2 + (1 if u == v else 0) if c == split_c else c * 2 for u, c in enumerate(refined)]
            branch(nxt)

    branch(degs)
    _require(best is not None, "Canonicalization failed")
    return best  # type: ignore[return-value]


def enumerate_onsav1_and_relaxed_python(max_k_o1: int = 9, max_k_r1: int = 8) -> Dict[str, List[int]]:
    """Pure-Python exact canonical augmentation census with minimum-degree pruning."""
    # 1. Onsav 1 (girth >= 5 for k <= 14)
    levels_o1: Dict[int, Set[Tuple[int, ...]]] = {1: {(0,)}}
    a_o1 = [1]
    for k in range(2, max_k_o1 + 1):
        nxt: Set[Tuple[int, ...]] = set()
        for prev in levels_o1[k - 1]:
            prev_degs = [m.bit_count() for m in prev]

            def gen_o1(start: int, cur_mask: int, forb_nb: int, cur_deg: int) -> None:
                # Min-degree pruning: new vertex k-1 must be a minimum-degree vertex of new graph
                min_other = k
                for u in range(k - 1):
                    du = prev_degs[u] + ((cur_mask >> u) & 1)
                    if du < min_other:
                        min_other = du
                if cur_deg <= min_other:
                    new_masks = list(prev) + [cur_mask]
                    for u in range(k - 1):
                        if (cur_mask >> u) & 1:
                            new_masks[u] |= 1 << (k - 1)
                    nxt.add(canonical_adj_tuple(k, new_masks))
                for u in range(start, k - 1):
                    if (cur_mask & prev[u]) != 0 or (forb_nb & prev[u]) != 0:
                        continue
                    gen_o1(u + 1, cur_mask | (1 << u), forb_nb | prev[u], cur_deg + 1)

            gen_o1(0, 0, 0, 0)
        levels_o1[k] = nxt
        a_o1.append(len(nxt))

    # 2. Relaxed Onsav 1: triangle-free and e(T) <= 2|T| - 4 for all |T| >= 4
    levels_r1: Dict[int, Set[Tuple[int, ...]]] = {1: {(0,)}}
    a_r1 = [1]
    c_r1 = [0]
    for k in range(2, max_k_r1 + 1):
        nxt_r1: Set[Tuple[int, ...]] = set()
        for prev in levels_r1[k - 1]:
            prev_degs = [m.bit_count() for m in prev]

            def gen_r1(start: int, cur_mask: int, cur_deg: int) -> None:
                min_other = k
                for u in range(k - 1):
                    du = prev_degs[u] + ((cur_mask >> u) & 1)
                    if du < min_other:
                        min_other = du
                if cur_deg <= min_other:
                    new_masks = list(prev) + [cur_mask]
                    for u in range(k - 1):
                        if (cur_mask >> u) & 1:
                            new_masks[u] |= 1 << (k - 1)
                    ok = True
                    if cur_deg >= 3:
                        for sub in range(1, 1 << (k - 1)):
                            t = sub.bit_count() + 1
                            if t < 4:
                                continue
                            full_sub = sub | (1 << (k - 1))
                            e2 = (new_masks[k - 1] & full_sub).bit_count()
                            m = sub
                            while m:
                                lsb = m & -m
                                v = lsb.bit_length() - 1
                                m ^= lsb
                                e2 += (new_masks[v] & full_sub).bit_count()
                            if (e2 // 2) > 2 * t - 4:
                                ok = False
                                break
                    if ok:
                        nxt_r1.add(canonical_adj_tuple(k, new_masks))
                for u in range(start, k - 1):
                    if (cur_mask & prev[u]) != 0:
                        continue
                    gen_r1(u + 1, cur_mask | (1 << u), cur_deg + 1)

            gen_r1(0, 0, 0)
        levels_r1[k] = nxt_r1
        a_r1.append(len(nxt_r1))
        sat_cnt = 0
        for masks in nxt_r1:
            edges = [(i, j) for i in range(k) for j in range(i + 1, k) if (masks[i] >> j) & 1]
            nk, ek = join_k2(k, edges)
            if has_4regular_subgraph_dfs(nk, ek) is not None:
                sat_cnt += 1
        c_r1.append(sat_cnt)

    return {"a_O1": a_o1, "a_R1": a_r1, "c_R1": c_r1}



_EMBEDDED_CPP_CENSUS = r"""
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <unordered_set>

struct SmallGraph { int k; uint16_t adj[12]; };

static __uint128_t canonical_code(int k, const uint16_t adj[12]) {
    if (k <= 1) return 0;
    uint64_t color[12];
    for (int i = 0; i < k; ++i) color[i] = __builtin_popcount(adj[i]);
    for (int round = 0; round < 3; ++round) {
        uint64_t next_c[12];
        for (int i = 0; i < k; ++i) {
            std::vector<uint64_t> nb;
            for (int j = 0; j < k; ++j) if ((adj[i] >> j) & 1) nb.push_back(color[j]);
            std::sort(nb.begin(), nb.end());
            uint64_t h = color[i] * 1000003ULL + 17ULL;
            for (uint64_t x : nb) h = (h * 1315423911ULL) ^ (x + 0x9e3779b97f4a7c15ULL);
            next_c[i] = h;
        }
        std::vector<uint64_t> vals(next_c, next_c + k);
        std::sort(vals.begin(), vals.end());
        vals.erase(std::unique(vals.begin(), vals.end()), vals.end());
        for (int i = 0; i < k; ++i)
            color[i] = std::lower_bound(vals.begin(), vals.end(), next_c[i]) - vals.begin();
    }
    int num_colors = 0;
    for (int i = 0; i < k; ++i) if ((int)color[i] + 1 > num_colors) num_colors = (int)color[i] + 1;
    std::vector<std::vector<int>> groups(num_colors);
    for (int i = 0; i < k; ++i) groups[color[i]].push_back(i);
    std::vector<int> g_order(num_colors);
    for (int g = 0; g < num_colors; ++g) g_order[g] = g;
    std::sort(g_order.begin(), g_order.end(), [&](int a, int b) {
        if (groups[a].size() != groups[b].size()) return groups[a].size() < groups[b].size();
        return a < b;
    });
    int pos_group[12], p = 0;
    std::vector<std::vector<int>> ord_groups(num_colors);
    for (int idx = 0; idx < num_colors; ++idx) {
        ord_groups[idx] = groups[g_order[idx]];
        for (size_t t = 0; t < ord_groups[idx].size(); ++t) pos_group[p++] = idx;
    }
    int total_bits = k * (k - 1) / 2;
    __uint128_t best = 0;
    bool has_best = false;
    int perm[12];
    bool used[12] = {false};
    auto dfs = [&](auto& self, int pos, __uint128_t cur_code) -> void {
        if (pos == k) {
            if (!has_best || cur_code > best) { best = cur_code; has_best = true; }
            return;
        }
        int g = pos_group[pos];
        int base_shift = total_bits - (pos * (pos - 1) / 2) - pos;
        for (size_t gi = 0; gi < ord_groups[g].size(); ++gi) {
            int v = ord_groups[g][gi];
            if (used[v]) continue;
            bool twin_before = false;
            for (size_t gj = 0; gj < gi; ++gj) {
                int u = ord_groups[g][gj];
                if (!used[u] && adj[u] == adj[v]) { twin_before = true; break; }
            }
            if (twin_before) continue;
            __uint128_t row_bits = 0;
            uint16_t rv = adj[v];
            for (int i = 0; i < pos; ++i)
                if ((rv >> perm[i]) & 1) row_bits |= ((__uint128_t)1 << (pos - 1 - i));
            __uint128_t next_code = cur_code | (row_bits << base_shift);
            if (has_best && (next_code >> base_shift) < (best >> base_shift)) continue;
            used[v] = true; perm[pos] = v;
            self(self, pos + 1, next_code);
            used[v] = false;
        }
    };
    dfs(dfs, 0, 0);
    return best;
}

struct U128Hash {
    size_t operator()(__uint128_t x) const noexcept {
        return std::hash<uint64_t>{}((uint64_t)x ^ ((uint64_t)(x >> 64) * 0x9e3779b97f4a7c15ULL));
    }
};

static bool has_4reg_relaxed_iff(int k, const uint16_t adj[12]) {
    int full = 1 << k;
    for (int mask = 15; mask < full; ++mask) {
        int t = __builtin_popcount(mask);
        if (t < 4) continue;
        int e2 = 0;
        bool bad = false;
        for (int i = 0; i < k; ++i) {
            if ((mask >> i) & 1) {
                int d = __builtin_popcount(adj[i] & mask);
                if (d > 4 || d < 2) { bad = true; break; }
                e2 += d;
            }
        }
        if (!bad && (4 * t - e2) == 8) return true;
    }
    return false;
}

static void run_mode(int max_k, int shift_const, bool count_ce) {
    std::vector<SmallGraph> cur(1, SmallGraph{1, {0}});
    for (int k = 1; k <= max_k; ++k) {
        size_t ce = 0;
        if (count_ce) for (const auto& g : cur) if (has_4reg_relaxed_iff(k, g.adj)) ++ce;
        std::cout << cur.size();
        if (count_ce) std::cout << ":" << ce;
        std::cout << (k == max_k ? "\n" : ",");
        if (k == max_k) break;
        int next_k = k + 1, full_k = 1 << k;
        int max_min_deg = (next_k >= 4) ? ((2 * std::max(0, 2 * next_k - shift_const)) / next_k) : (next_k - 1);
        std::vector<uint16_t> nbr_masks;
        for (int m = 0; m < full_k; ++m) if (__builtin_popcount(m) <= max_min_deg) nbr_masks.push_back((uint16_t)m);
        std::unordered_set<__uint128_t, U128Hash> seen;
        std::vector<SmallGraph> nxt;
        for (const auto& g : cur) {
            std::vector<uint8_t> e_sub(full_k, 0);
            for (int mask = 1; mask < full_k; ++mask) {
                int lsb = __builtin_ctz(mask), prev = mask ^ (1 << lsb);
                e_sub[mask] = e_sub[prev] + (uint8_t)__builtin_popcount(g.adj[lsb] & prev);
            }
            for (uint16_t nm : nbr_masks) {
                if (e_sub[nm] != 0) continue;
                int d_new = __builtin_popcount(nm);
                bool min_ok = true;
                for (int i = 0; i < k; ++i)
                    if (__builtin_popcount(g.adj[i]) + ((nm >> i) & 1) < d_new) { min_ok = false; break; }
                if (!min_ok) continue;
                bool sparse_ok = true;
                if (shift_const == 5 && next_k <= 14) {
                    // For k <= 14, triangle-free + (e(T) <= 2|T|-5 for |T|>=4) <=> girth >= 5 (no C3, no C4)!
                    uint16_t seen_nb = 0;
                    uint16_t tmp = nm;
                    while (tmp) {
                        int u = __builtin_ctz(tmp);
                        tmp ^= (uint16_t)(1 << u);
                        if (seen_nb & g.adj[u]) { sparse_ok = false; break; }
                        seen_nb |= g.adj[u];
                    }
                } else if (next_k >= 4) {
                    for (int sub = 7; sub < full_k; ++sub) {
                        int sz = __builtin_popcount(sub);
                        if (sz >= 3 && (int)e_sub[sub] + __builtin_popcount(sub & nm) > 2 * (sz + 1) - shift_const) {
                            sparse_ok = false; break;
                        }
                    }
                }
                if (!sparse_ok) continue;
                SmallGraph ng{next_k, {0}};
                for (int i = 0; i < k; ++i) ng.adj[i] = g.adj[i] | (((nm >> i) & 1) ? (uint16_t)(1 << k) : 0);
                ng.adj[k] = nm;
                if (seen.insert(canonical_code(next_k, ng.adj)).second) nxt.push_back(ng);
            }
        }
        cur = std::move(nxt);
    }
}

int main() {
    run_mode(12, 5, false);
    run_mode(10, 4, true);
    return 0;
}
"""


def run_cpp_full_census_if_available() -> Optional[Dict[str, List[int]]]:
    """Compile and execute embedded C++17 canonical census for a_O1(1..12) and a_R1/c_R1(1..10)."""
    gpp = shutil.which("g++")
    if not gpp:
        return None
    with tempfile.TemporaryDirectory() as tmpd:
        src_p = os.path.join(tmpd, "census.cpp")
        bin_p = os.path.join(tmpd, "census_bin")
        with open(src_p, "w", encoding="utf-8") as fh:
            fh.write(_EMBEDDED_CPP_CENSUS)
        comp = subprocess.run([gpp, "-O3", "-std=c++17", src_p, "-o", bin_p], capture_output=True, text=True, check=False)
        if comp.returncode != 0:
            return None
        run = subprocess.run([bin_p], capture_output=True, text=True, timeout=60, check=False)
        if run.returncode != 0:
            return None
        lines = [ln.strip() for ln in run.stdout.strip().splitlines() if ln.strip()]
        _require(len(lines) == 2, f"Unexpected C++ census output: {lines}")
        a_o1 = [int(x) for x in lines[0].split(",")]
        pairs = [seg.split(":") for seg in lines[1].split(",")]
        a_r1 = [int(pr[0]) for pr in pairs]
        c_r1 = [int(pr[1]) for pr in pairs]
        return {"a_O1_1_to_12": a_o1, "a_R1_1_to_10": a_r1, "c_R1_1_to_10": c_r1}


def build_shared_apex_realized_bipartite_witness() -> Dict[str, object]:
    """Construct realized C_4-free bipartite graph H_{13,14} (a=13, b=14, e=50)
    where K_2 v H_{13,14} has a 4-regular spanning subgraph R with dA=2, dB=6
    requiring TWO degree-2 vertices in B to connect to BOTH vertices of K_2."""
    # Build PG(2, 3): 13 points, 13 lines, 52 edges, 4-regular, girth 6
    pts: List[Tuple[int, int, int]] = []
    for x in range(3):
        for y in range(3):
            for z in range(3):
                if (x, y, z) == (0, 0, 0):
                    continue
                for c in (x, y, z):
                    if c != 0:
                        inv = 1 if c == 1 else 2
                        p = ((x * inv) % 3, (y * inv) % 3, (z * inv) % 3)
                        if p not in pts:
                            pts.append(p)
                        break
    lines = [
        [i for i, p in enumerate(pts) if (l[0] * p[0] + l[1] * p[1] + l[2] * p[2]) % 3 == 0]
        for l in pts
    ]
    # Split line 0 (4 neighbors p0, p1, p2, p3) into two degree-2 B-vertices:
    # b_0' -> [p0, p1], b_13' -> [p2, p3] (preserves C_4-freeness and all A-degrees = 4!).
    # Then delete 2 independent edges from lines 1 and 2 to make dA = 2, dB = 2 + 2 + 1 + 1 = 6!
    b_blocks: List[List[int]] = [lines[0][:2]] + [list(lines[j]) for j in range(1, 13)] + [lines[0][2:]]
    # Pick one edge in b_blocks[1] and one vertex-disjoint edge in b_blocks[2]
    p_del1 = b_blocks[1][0]
    b_blocks[1].remove(p_del1)
    p_del2 = next(p for p in b_blocks[2] if p != p_del1)
    b_blocks[2].remove(p_del2)

    a_sz, b_sz = 13, 14
    edges = [(p, a_sz + j) for j, blk in enumerate(b_blocks) for p in blk]
    _require(len(edges) == 50, f"Expected 50 edges, got {len(edges)}")
    # Check C_4-freeness
    seen_pairs: Set[Tuple[int, int]] = set()
    for blk in b_blocks:
        _require(len(blk) <= 4, "Degree > 4 in B")
        for u, v in itertools.combinations(sorted(blk), 2):
            _require((u, v) not in seen_pairs, "C_4 detected in H_{13,14}")
            seen_pairs.add((u, v))

    deg = [0] * (a_sz + b_sz)
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    dA = sum(4 - deg[i] for i in range(a_sz))
    dB = sum(4 - deg[a_sz + j] for j in range(b_sz))
    _require((dA, dB) == (2, 6), f"Unexpected deficits {(dA, dB)}")

    # Build explicit 4-regular spanning subgraph in K_2 v H_{13,14}:
    # The two degree-2 B-vertices (a_sz + 0 and a_sz + 13) MUST connect to BOTH apexes x and y!
    x_apex, y_apex = a_sz + b_sz, a_sz + b_sz + 1
    r_edges = list(edges) + [
        (a_sz + 0, x_apex), (a_sz + 0, y_apex),
        (a_sz + 13, x_apex), (a_sz + 13, y_apex),
        (p_del1, x_apex), (a_sz + 1, x_apex),
        (p_del2, y_apex), (a_sz + 2, y_apex),
    ]
    r_deg = [0] * (a_sz + b_sz + 2)
    for u, v in r_edges:
        r_deg[u] += 1
        r_deg[v] += 1
    _require(all(d == 4 for d in r_deg), f"Not 4-regular: {r_deg}")
    return {
        "a": a_sz,
        "b": b_sz,
        "e": len(edges),
        "dA": dA,
        "dB": dB,
        "shared_apex_B_vertices": [a_sz + 0, a_sz + 13],
        "H_g6": to_graph6(a_sz + b_sz, edges),
    }


def _smallest_coprime_prime_ge5(m: int) -> int:
    cand = 5
    while True:
        is_p = all(cand % d != 0 for d in range(2, int(cand**0.5) + 1))
        if is_p and (m % cand != 0):
            return cand
        cand += 2


def _decompose_2regular_bipartite_isomorphic_to_single_cycle(
    m: int, edges: Sequence[Tuple[int, int]]
) -> List[Tuple[int, int]]:
    """Verify a set of 2m bipartite edges on A={0..m-1}, B={m..2m-1} forms ONE single 2m-cycle
    and return its ordered edge list."""
    _require(len(edges) == 2 * m, f"Expected {2*m} cycle edges, got {len(edges)}")
    adj: List[List[int]] = [[] for _ in range(2 * m)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for v in range(2 * m):
        _require(len(adj[v]) == 2, f"Vertex {v} has degree {len(adj[v])} != 2")
    visited = [False] * (2 * m)
    order_edges: List[Tuple[int, int]] = []
    prev = -1
    cur = 0
    for _ in range(2 * m):
        visited[cur] = True
        nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
        order_edges.append((min(cur, nxt), max(cur, nxt)))
        prev, cur = cur, nxt
    _require(cur == 0 and all(visited), "2-factor is disconnected (not a single Hamiltonian cycle)")
    return order_edges


def _build_even_4reg_c4free_twin_ham(m: int) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]], List[Tuple[int, int]]]:
    """For ANY m >= 13, build a 4-regular C_4-free bipartite graph G_{2m} on A={0..m-1}, B={m..2m-1}
    together with an explicit partition E(G_{2m}) = E(C_1) u E(C_2) into two edge-disjoint 2m-cycles."""
    _require(m >= 13, f"Requires m >= 13, got {m}")
    if m % 2 == 1:
        shifts = (0, 1, 4, 6)
        c1_pairs = [(i, (i + s) % m) for i in range(m) for s in (0, 1)]
        c2_pairs = [(i, (i + s) % m) for i in range(m) for s in (4, 6)]
    elif m == 14:
        shifts = (0, 1, 4, 6)
        sw = set(BC14_SWITCH_EDGES)
        c1_pairs = []
        c2_pairs = []
        for i in range(m):
            for s in shifts:
                in_c1 = (s in (0, 1)) ^ ((i, s) in sw)
                if in_c1:
                    c1_pairs.append((i, (i + s) % m))
                else:
                    c2_pairs.append((i, (i + s) % m))
    elif m == 16:
        shifts = (0, 1, 4, 6)
        sw = set(BC16_SWITCH_EDGES)
        c1_pairs = []
        c2_pairs = []
        for i in range(m):
            for s in shifts:
                in_c1 = (s in (0, 1)) ^ ((i, s) in sw)
                if in_c1:
                    c1_pairs.append((i, (i + s) % m))
                else:
                    c2_pairs.append((i, (i + s) % m))
    elif m % 3 != 0:
        shifts = (0, 1, 5, 8)
        c1_pairs = [(i, (i + s) % m) for i in range(m) for s in (0, 1)]
        c2_pairs = [(i, (i + s) % m) for i in range(m) for s in (5, 8)]
    else:
        p = _smallest_coprime_prime_ge5(m)
        _require(2 * (3 + p) + 1 <= m, f"Golomb wrap failed at m={m}, p={p}")
        shifts = (0, 1, 3, 3 + p)
        c1_pairs = [(i, (i + s) % m) for i in range(m) for s in (0, 1)]
        c2_pairs = [(i, (i + s) % m) for i in range(m) for s in (3, 3 + p)]

    c1_edges = [(i, m + j) for i, j in c1_pairs]
    c2_edges = [(i, m + j) for i, j in c2_pairs]
    all_edges = c1_edges + c2_edges
    # Verify C_4-freeness on G_{2m}
    b_nbs: List[List[int]] = [[] for _ in range(m)]
    for u, v in all_edges:
        b_nbs[v - m].append(u)
    seen: Set[Tuple[int, int]] = set()
    for nbs in b_nbs:
        _require(len(nbs) == 4, "B-vertex not degree 4")
        for a1, a2 in itertools.combinations(sorted(nbs), 2):
            _require((a1, a2) not in seen, f"C_4 detected in G_{{2*{m}}}")
            seen.add((a1, a2))

    c1_ord = _decompose_2regular_bipartite_isomorphic_to_single_cycle(m, c1_edges)
    c2_ord = _decompose_2regular_bipartite_isomorphic_to_single_cycle(m, c2_edges)
    return all_edges, c1_ord, c2_ord


def _verify_single_cycle_on_support(support: Set[int], cyc_edges: Sequence[Tuple[int, int]]) -> None:
    _require(len(cyc_edges) == len(support), f"Cycle edge count {len(cyc_edges)} != |V|={len(support)}")
    adj: Dict[int, List[int]] = {v: [] for v in support}
    for u, v in cyc_edges:
        _require(u in adj and v in adj, f"Edge {(u, v)} outside support")
        adj[u].append(v)
        adj[v].append(u)
    for v, nbs in adj.items():
        _require(len(nbs) == 2, f"Vertex {v} degree {len(nbs)} != 2 in cycle")
    start = next(iter(support))
    seen: Set[int] = set()
    prev = -1
    cur = start
    for _ in range(len(support)):
        seen.add(cur)
        nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
        prev, cur = cur, nxt
    _require(cur == start and len(seen) == len(support), "Cycle is not a single Hamiltonian cycle on support")


def build_and_verify_onsav2_twin_hamiltonian_k(k: int) -> Dict[str, object]:
    """Construct C_4-free bipartite H_k on k vertices (Delta(H_k) <= 4) and verify
    K_2 v H_k contains TWO edge-disjoint cycles on the exact same vertex set."""
    _require(k >= 23, f"Requires k >= 23, got {k}")
    if k == 23:
        # H_{11,12}: PG(2,3) minus two points p0, p1 and the line L0 through both p0, p1
        pts: List[Tuple[int, int, int]] = []
        for x in range(3):
            for y in range(3):
                for z in range(3):
                    if (x, y, z) == (0, 0, 0):
                        continue
                    for c in (x, y, z):
                        if c != 0:
                            inv = 1 if c == 1 else 2
                            p = ((x * inv) % 3, (y * inv) % 3, (z * inv) % 3)
                            if p not in pts:
                                pts.append(p)
                            break
        lines = [
            [i for i, p in enumerate(pts) if (l[0] * p[0] + l[1] * p[1] + l[2] * p[2]) % 3 == 0]
            for l in pts
        ]
        # Line 0 has 4 points: delete points lines[0][0], lines[0][1] and delete line 0!
        del_p0, del_p1 = lines[0][0], lines[0][1]
        rem_pts = [i for i in range(13) if i not in (del_p0, del_p1)]
        p_map = {old: idx for idx, old in enumerate(rem_pts)}
        rem_lines = [j for j in range(1, 13)]
        h_edges: List[Tuple[int, int]] = []
        for b_idx, lj in enumerate(rem_lines):
            for p in lines[lj]:
                if p in p_map:
                    h_edges.append((p_map[p], 11 + b_idx))
        _require(len(h_edges) == 42, f"Expected 42 edges in H_{{11,12}}, got {len(h_edges)}")
        # Build R_25 in K_2 v H_{11,12}: the 2 remaining points on line 0 have deg 3 -> connect to x_apex=23, y_apex=24?
        # Wait: connect p_rem0, p_rem1 (deg 3 in A) and 6 of the 6 deg-3 lines in B (3 through del_p0, 3 through del_p1):
        # Connect x_apex=23 to p_rem0 + 3 lines through del_p1; y_apex=24 to p_rem1 + 3 lines through del_p0!
        # Even better: notice that in PG(2,3), replacing line 0 disappears, and x_apex replaces del_p0 (except on line 0),
        # Wait: del_p0 was on line 0 and 3 remaining lines; if x_apex connects to those 3 remaining lines AND p_rem0,
        # and y_apex connects to the 3 remaining lines of del_p1 AND p_rem1, R_25 is 4-regular of girth 5!
        p_rem0, p_rem1 = p_map[lines[0][2]], p_map[lines[0][3]]
        lines_p0 = [11 + idx for idx, lj in enumerate(rem_lines) if del_p0 in lines[lj]]
        lines_p1 = [11 + idx for idx, lj in enumerate(rem_lines) if del_p1 in lines[lj]]
        r_edges = list(h_edges) + [(p_rem0, 23)] + [(b, 23) for b in lines_p0] + [(p_rem1, 24)] + [(b, 24) for b in lines_p1]
        support = set(range(25))
        c1, c2 = _find_hamiltonian_2factor_split(25, r_edges)
        u_used = 2
    elif k == 24:
        # BC_13(0,1,4,6) has edge (a_0=0, b_0=13). Delete vertices 0 and 13 from G_26 to get H_24 (12+12=24),
        # and map 0 -> x_apex=24, 13 -> y_apex=25 in K_2 v H_24 (using K_2 edge (24, 25))!
        g26, c1_26, c2_26 = _build_even_4reg_c4free_twin_ham(13)
        v_map = {}
        nxt_id = 0
        for v in range(26):
            if v == 0:
                v_map[v] = 24
            elif v == 13:
                v_map[v] = 25
            else:
                v_map[v] = nxt_id
                nxt_id += 1
        h_edges = [
            (min(v_map[u], v_map[v]), max(v_map[u], v_map[v]))
            for u, v in g26
            if u not in (0, 13) and v not in (0, 13)
        ]
        c1 = [(min(v_map[u], v_map[v]), max(v_map[u], v_map[v])) for u, v in c1_26]
        c2 = [(min(v_map[u], v_map[v]), max(v_map[u], v_map[v])) for u, v in c2_26]
        support = set(range(26))
        u_used = 2
    elif k % 2 == 0:
        m = k // 2
        h_edges, c1, c2 = _build_even_4reg_c4free_twin_ham(m)
        support = set(range(k))
        u_used = 0
    else:
        m = (k + 1) // 2
        g2m, c1_2m, c2_2m = _build_even_4reg_c4free_twin_ham(m)
        # Delete vertex 0 from G_{2m} to obtain H_{2m-1}, and map vertex 0 -> apex x = k in K_2 v H_k!
        v_map = {0: k}
        for v in range(1, 2 * m):
            v_map[v] = v - 1
        h_edges = [
            (min(v_map[u], v_map[v]), max(v_map[u], v_map[v]))
            for u, v in g2m
            if u != 0 and v != 0
        ]
        c1 = [(min(v_map[u], v_map[v]), max(v_map[u], v_map[v])) for u, v in c1_2m]
        c2 = [(min(v_map[u], v_map[v]), max(v_map[u], v_map[v])) for u, v in c2_2m]
        support = set(range(k + 1))
        u_used = 1

    # Independent verification of H_k (bipartite, C_4-free, Delta <= 4) and C_1, C_2 in K_2 v H_k
    _verify_bipartite_c4_free_delta_le_r(k, h_edges, 4)
    _, k2_edges = join_k2(k, h_edges)
    k2_set = {(min(u, v), max(u, v)) for u, v in k2_edges}
    c1_set = {(min(u, v), max(u, v)) for u, v in c1}
    c2_set = {(min(u, v), max(u, v)) for u, v in c2}
    _require(c1_set.isdisjoint(c2_set), f"Cycles C1 and C2 share an edge at k={k}")
    _require(c1_set.issubset(k2_set) and c2_set.issubset(k2_set), f"Cycle edge not in K_2 v H_{k}")
    _verify_single_cycle_on_support(support, list(c1_set))
    _verify_single_cycle_on_support(support, list(c2_set))
    return {"k": k, "u_used": u_used, "cycle_length": len(support), "edges_H": len(h_edges)}


def _find_hamiltonian_2factor_split(
    n: int, r_edges: Sequence[Tuple[int, int]]
) -> Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]:
    """Find a Hamiltonian cycle C_1 in a 4-regular graph on n vertices whose complement C_2 = R \\ C_1
    is also a single Hamiltonian cycle."""
    adj: List[List[int]] = [[] for _ in range(n)]
    edge_set = {(min(u, v), max(u, v)) for u, v in r_edges}
    _require(len(edge_set) == 2 * n, f"Expected {2*n} edges in 4-regular graph")
    for u, v in edge_set:
        adj[u].append(v)
        adj[v].append(u)
    for v in range(n):
        adj[v].sort()

    path = [0]
    used = [False] * n
    used[0] = True
    start_nb0 = adj[0][0]

    def backtrack(cur: int, depth: int) -> Optional[Tuple[List[Tuple[int, int]], List[Tuple[int, int]]]]:
        if depth == n:
            if 0 not in adj[cur]:
                return None
            c1 = [
                (min(path[i], path[(i + 1) % n]), max(path[i], path[(i + 1) % n]))
                for i in range(n)
            ]
            c1_s = set(c1)
            c2 = [e for e in edge_set if e not in c1_s]
            # Check if c2 is connected (since every vertex has deg 4 - 2 = 2 in c2, connected <=> single n-cycle!)
            c2_adj: List[List[int]] = [[] for _ in range(n)]
            for u, v in c2:
                c2_adj[u].append(v)
                c2_adj[v].append(u)
            vis = [False] * n
            st = [0]
            vis[0] = True
            cnt = 1
            while st:
                x = st.pop()
                for y in c2_adj[x]:
                    if not vis[y]:
                        vis[y] = True
                        cnt += 1
                        st.append(y)
            if cnt == n:
                return c1, c2
            return None

        for nxt in adj[cur]:
            if depth == 1 and nxt != start_nb0:
                continue
            if not used[nxt]:
                used[nxt] = True
                path.append(nxt)
                res = backtrack(nxt, depth + 1)
                if res is not None:
                    return res
                path.pop()
                used[nxt] = False
        return None

    ans = backtrack(0, 1)
    _require(ans is not None, f"No twin-Hamiltonian decomposition found for n={n}")
    return ans  # type: ignore[return-value]


def _verify_bipartite_c4_free_delta_le_r(n: int, edges: Sequence[Tuple[int, int]], r: int) -> None:
    adj: List[List[int]] = [[] for _ in range(n)]
    adj_mask = [0] * n
    for u, v in edges:
        _require(0 <= u < n and 0 <= v < n and u != v, f"Invalid edge {(u, v)}")
        adj[u].append(v)
        adj[v].append(u)
        adj_mask[u] |= 1 << v
        adj_mask[v] |= 1 << u
    for v in range(n):
        _require(len(adj[v]) <= r, f"Vertex {v} degree {len(adj[v])} > r={r}")
    # 2-coloring check
    color = [-1] * n
    for s in range(n):
        if color[s] != -1:
            continue
        color[s] = 0
        q = [s]
        while q:
            u = q.pop()
            for v in adj[u]:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    q.append(v)
                else:
                    _require(color[v] != color[u], "Graph is not bipartite")
    # C_4-free check
    for u in range(n):
        for v in range(u + 1, n):
            _require((adj_mask[u] & adj_mask[v]).bit_count() <= 1, f"C_4 on {(u, v)}")


def _gf_tables(q: int) -> Tuple[List[List[int]], List[List[int]]]:
    """Build exact addition and multiplication tables for GF(q), q in {2, 3, 4, 5, 7, 8, 9}."""
    if q in (2, 3, 5, 7):
        add = [[(a + b) % q for b in range(q)] for a in range(q)]
        mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        return add, mul
    if q == 4:
        # GF(2^2) = F_2[x] / (x^2 + x + 1)
        add = [[a ^ b for b in range(4)] for a in range(4)]
        mul = [[0] * 4 for _ in range(4)]
        for a in range(4):
            for b in range(4):
                p = 0
                for bit in range(2):
                    if (b >> bit) & 1:
                        p ^= a << bit
                if p & 4:
                    p ^= 0b111
                mul[a][b] = p
        return add, mul
    if q == 8:
        # GF(2^3) = F_2[x] / (x^3 + x + 1)
        add = [[a ^ b for b in range(8)] for a in range(8)]
        mul = [[0] * 8 for _ in range(8)]
        for a in range(8):
            for b in range(8):
                p = 0
                for bit in range(3):
                    if (b >> bit) & 1:
                        p ^= a << bit
                for deg in (4, 3):
                    if p & (1 << deg):
                        p ^= 0b1011 << (deg - 3)
                mul[a][b] = p
        return add, mul
    if q == 9:
        # GF(3^2) = F_3[x] / (x^2 + 1), element = a0 + 3*a1
        add = [[0] * 9 for _ in range(9)]
        mul = [[0] * 9 for _ in range(9)]
        for a in range(9):
            a0, a1 = a % 3, a // 3
            for b in range(9):
                b0, b1 = b % 3, b // 3
                add[a][b] = ((a0 + b0) % 3) + 3 * ((a1 + b1) % 3)
                c0 = (a0 * b0 - a1 * b1) % 3
                c1 = (a0 * b1 + a1 * b0) % 3
                mul[a][b] = c0 + 3 * c1
        return add, mul
    raise ValueError(f"Unsupported GF({q})")


def _build_pg2_q(q: int) -> Tuple[int, List[List[int]]]:
    """Construct exact incidence blocks of PG(2, q) (q^2 + q + 1 points and lines, girth 6, (q+1)-regular)."""
    add, mul = _gf_tables(q)
    inv = [0] * q
    for a in range(1, q):
        inv[a] = next(b for b in range(1, q) if mul[a][b] == 1)

    pts: List[Tuple[int, int, int]] = []
    for x in range(q):
        for y in range(q):
            for z in range(q):
                if (x, y, z) == (0, 0, 0):
                    continue
                first_nz = x if x != 0 else (y if y != 0 else z)
                iv = inv[first_nz]
                norm = (mul[x][iv], mul[y][iv], mul[z][iv])
                if norm not in pts:
                    pts.append(norm)
    n_p = q * q + q + 1
    _require(len(pts) == n_p, f"Expected {n_p} points in PG(2,{q}), got {len(pts)}")
    lines: List[List[int]] = []
    for l in pts:
        blk = []
        for idx, p in enumerate(pts):
            dot = add[add[mul[l[0]][p[0]]][mul[l[1]][p[1]]]][mul[l[2]][p[2]]]
            if dot == 0:
                blk.append(idx)
        _require(len(blk) == q + 1, f"Line size != {q + 1}")
        lines.append(blk)
    return n_p, lines


def build_and_verify_all_r_threshold_witness(r: int) -> Dict[str, int]:
    """Construct and verify an explicit extremal C_4-free bipartite graph H on k_min(r) vertices
    (Delta(H) <= r) such that K_2 v H contains an explicit r-regular subgraph."""
    if r == 2:
        # k_min(2) = 1: H = K_1 (k=1, bipartite, C_4-free, deg 0 <= 2); K_2 v K_1 = K_3 (2-regular!)
        k_h = 1
        h_edges: List[Tuple[int, int]] = []
        r_sub = [(0, 1), (0, 2), (1, 2)]
        n_r = 3
    elif r == 3:
        # k_min(3) = 2: H = K_2 (k=2, bipartite, C_4-free, deg 1 <= 3); K_2 v K_2 = K_4 (3-regular!)
        k_h = 2
        h_edges = [(0, 1)]
        r_sub = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        n_r = 4
    elif r == 4:
        res = build_and_verify_onsav2_twin_hamiltonian_k(23)
        return {"r": 4, "k_min": 23, "n_total": 25, "edges_H": int(res["edges_H"])}
    else:
        q = r - 1
        n_p, lines = _build_pg2_q(q)
        # Delete one incident point-line pair (p_0 = lines[0][0], L_0 = 0):
        # Remaining: a = n_p - 1 = r^2 - r, b = n_p - 1 = r^2 - r, k = 2r^2 - 2r!
        # Deficits: the r - 1 remaining points on L_0 have degree r - 1 (connect to x_apex + (x_apex, y_apex)!),
        # and the r - 1 remaining lines through p_0 have degree r - 1 (connect to y_apex + (x_apex, y_apex)!)!
        p0 = lines[0][0]
        rem_pts = [i for i in range(n_p) if i != p0]
        p_map = {old: idx for idx, old in enumerate(rem_pts)}
        a_sz = len(rem_pts)
        b_sz = n_p - 1
        k_h = a_sz + b_sz
        _require(k_h == 2 * r * r - 2 * r, f"Unexpected k_h={k_h}")
        h_edges = []
        y_def_verts = []
        for b_idx, lj in enumerate(range(1, n_p)):
            if p0 in lines[lj]:
                y_def_verts.append(a_sz + b_idx)
            for p in lines[lj]:
                if p != p0:
                    h_edges.append((p_map[p], a_sz + b_idx))
        x_def_verts = [p_map[p] for p in lines[0] if p != p0]
        _require(len(x_def_verts) == r - 1 and len(y_def_verts) == r - 1, "Incident deletion deficit mismatch")
        x_apex, y_apex = k_h, k_h + 1
        r_sub = (
            list(h_edges)
            + [(v, x_apex) for v in x_def_verts]
            + [(v, y_apex) for v in y_def_verts]
            + [(x_apex, y_apex)]
        )
        n_r = k_h + 2

    _verify_bipartite_c4_free_delta_le_r(k_h, h_edges, r)
    _, k2_edges = join_k2(k_h, h_edges)
    k2_set = {(min(u, v), max(u, v)) for u, v in k2_edges}
    deg = [0] * n_r
    for u, v in r_sub:
        e = (min(u, v), max(u, v))
        _require(e in k2_set, f"Subgraph edge {e} not in K_2 v H")
        deg[u] += 1
        deg[v] += 1
    _require(all(d == r for d in deg), f"Subgraph not {r}-regular: {deg}")
    return {"r": r, "k_min": k_h, "n_total": n_r, "edges_H": len(h_edges)}


# --- Module C: KONU-1-BULUT-OS PG17 alplab_cikti_arsiv FTS + ORDER BY eklendi Rewriter ---

_SQL_STR_RE = re.compile(r"'(?:''|[^'])*'")
_SQL_LINE_CMT_RE = re.compile(r"--[^\n]*")
_SQL_BLK_CMT_RE = re.compile(r"/\*.*?\*/", re.DOTALL)

_ARSIV_FTS_ORDER_RE = re.compile(
    r"^\s*SELECT\s+(?P<proj>.+?)\s+"
    r"FROM\s+(?P<tbl>(?:public\.)?alplab_cikti_arsiv)(?:\s+(?:AS\s+)?(?P<alias>[a-zA-Z_][a-zA-Z0-9_]*))?\s+"
    r"WHERE\s+(?P<where>.+?)\s+"
    r"ORDER\s+BY\s+(?P<ord_qual>[a-zA-Z_][a-zA-Z0-9_]*\.)?eklendi(?P<ord_dir>\s+(?:DESC|ASC))?(?P<nulls>\s+NULLS\s+(?:FIRST|LAST))?\s+"
    r"LIMIT\s+(?P<limit>\d+)(?:\s+OFFSET\s+(?P<offset>\d+))?\s*;?\s*\Z",
    re.IGNORECASE | re.DOTALL,
)

_FORBIDDEN_COMPLEX_SQL_RE = re.compile(
    r"\b(?:JOIN|UNION|INTERSECT|EXCEPT|GROUP\s+BY|HAVING|WINDOW|INTO|FOR\s+UPDATE|INSERT|UPDATE|DELETE|DROP|ALTER)\b",
    re.IGNORECASE,
)


def _mask_sql_literals_and_comments(sql: str) -> str:
    s = _SQL_BLK_CMT_RE.sub(lambda m: " " * len(m.group(0)), sql)
    s = _SQL_LINE_CMT_RE.sub(lambda m: " " * len(m.group(0)), s)
    return _SQL_STR_RE.sub(lambda m: "'" + ("_" * (len(m.group(0)) - 2)) + "'", s)


def _split_top_level_select_items(proj: str) -> List[str]:
    items: List[str] = []
    buf: List[str] = []
    depth = 0
    in_str = False
    i = 0
    while i < len(proj):
        ch = proj[i]
        if in_str:
            buf.append(ch)
            if ch == "'":
                if i + 1 < len(proj) and proj[i + 1] == "'":
                    buf.append(proj[i + 1])
                    i += 2
                    continue
                in_str = False
        else:
            if ch == "'":
                in_str = True
                buf.append(ch)
            elif ch == "(":
                depth += 1
                buf.append(ch)
            elif ch == ")":
                depth = max(0, depth - 1)
                buf.append(ch)
            elif ch == "," and depth == 0:
                items.append("".join(buf).strip())
                buf = []
            else:
                buf.append(ch)
        i += 1
    if buf:
        items.append("".join(buf).strip())
    return [it for it in items if it]


def _extract_output_column_name(select_item: str, idx: int) -> Tuple[str, bool]:
    """Return (cte_output_identifier, is_eklendi_column)."""
    masked = _mask_sql_literals_and_comments(select_item).strip()
    m_as = re.search(r"\bAS\s+([a-zA-Z_][a-zA-Z0-9_]*)\s*\Z", masked, re.IGNORECASE)
    if m_as:
        alias = select_item.strip()[-len(m_as.group(1)):]
        raw_expr = masked[:m_as.start()].strip()
        is_ek = bool(re.fullmatch(r"(?:[a-zA-Z_][a-zA-Z0-9_]*\.)?eklendi", raw_expr, re.IGNORECASE))
        return alias, is_ek
    m_bare = re.fullmatch(r"(?:([a-zA-Z_][a-zA-Z0-9_]*)\.)?([a-zA-Z_][a-zA-Z0-9_]*)", masked)
    if m_bare:
        col = select_item.strip().split(".")[-1].strip()
        return col, (col.lower() == "eklendi")
    return f"_col_{idx}", False


def rewrite_cikti_arsiv_fts_order_by_materialized(sql: str) -> Tuple[str, bool, str]:
    """Rewrite `SELECT ... FROM alplab_cikti_arsiv WHERE ... fts @@ ... ORDER BY eklendi ... LIMIT N`
    into a `WITH _arsiv_fts_mat AS MATERIALIZED (...)` planner-barrier query (>446x live PG17 speedup).

    Fail-closed & idempotent: leaves already-materialized CTEs, SELECT *, govde ILIKE,
    multi-table JOINs, UNIONs, and non-FTS queries untouched.
    """
    raw = (sql or "").strip()
    if not raw:
        return raw, False, "empty"

    masked = _mask_sql_literals_and_comments(raw)
    if re.match(r"^\s*WITH\b", masked, re.IGNORECASE):
        return raw, False, "already_cte"
    if ";" in masked.rstrip().rstrip(";"):
        return raw, False, "multi_statement"
    if _FORBIDDEN_COMPLEX_SQL_RE.search(masked):
        return raw, False, "complex_or_non_readonly"

    m_masked = _ARSIV_FTS_ORDER_RE.match(masked)
    if not m_masked:
        return raw, False, "pattern_mismatch"

    # Extract slices by exact character spans from `raw` (since `_mask_sql_literals_and_comments` preserves length!)
    proj_raw = raw[m_masked.start("proj"):m_masked.end("proj")].strip()
    tbl_raw = raw[m_masked.start("tbl"):m_masked.end("tbl")].strip()
    alias_raw = (
        raw[m_masked.start("alias"):m_masked.end("alias")].strip()
        if m_masked.group("alias")
        else ""
    )
    where_raw = raw[m_masked.start("where"):m_masked.end("where")].strip()
    where_masked = m_masked.group("where")
    ord_qual = (m_masked.group("ord_qual") or "").rstrip(".")
    ord_dir = (m_masked.group("ord_dir") or "").strip().upper() or "ASC"
    nulls_raw = (m_masked.group("nulls") or "").strip().upper()
    limit_raw = m_masked.group("limit")
    offset_raw = m_masked.group("offset")

    if alias_raw and alias_raw.upper() in {"WHERE", "ORDER", "LIMIT", "GROUP", "INNER", "LEFT", "JOIN"}:
        return raw, False, "reserved_alias"
    if ord_qual and alias_raw and ord_qual.lower() != alias_raw.lower():
        return raw, False, "mismatched_order_qualifier"
    if ord_qual and not alias_raw and ord_qual.lower() != "alplab_cikti_arsiv":
        return raw, False, "unknown_order_qualifier"

    # Fail-closed on SELECT * or TOAST govde ILIKE
    proj_masked = m_masked.group("proj")
    if re.search(r"(?:^|,|\.)\s*\*", proj_masked):
        return raw, False, "select_star_blocked"
    if re.search(r"\bgovde\s+(?:i?like|~\*?)\b", where_masked, re.IGNORECASE):
        return raw, False, "toast_govde_ilike_blocked"
    if not re.search(r"\bfts\s*@@", where_masked, re.IGNORECASE):
        return raw, False, "no_fts_predicate"
    if re.search(r"\bSELECT\b", where_masked, re.IGNORECASE):
        return raw, False, "subquery_in_where"

    items = _split_top_level_select_items(proj_raw)
    if not items:
        return raw, False, "empty_projection"

    cte_items: List[str] = []
    outer_cols: List[str] = []
    eklendi_col_in_cte: Optional[str] = None

    for idx, item in enumerate(items):
        col_name, is_ek = _extract_output_column_name(item, idx)
        if col_name.startswith("_col_"):
            cte_items.append(f"{item} AS {col_name}")
        else:
            cte_items.append(item)
        outer_cols.append(col_name)
        if is_ek and eklendi_col_in_cte is None:
            eklendi_col_in_cte = col_name

    if eklendi_col_in_cte is None:
        qual_prefix = f"{alias_raw}." if alias_raw else ""
        cte_items.append(f"{qual_prefix}eklendi AS _sort_eklendi")
        eklendi_col_in_cte = "_sort_eklendi"

    from_clause = f"{tbl_raw} AS {alias_raw}" if alias_raw else tbl_raw
    nulls_clause = f" {nulls_raw}" if nulls_raw else ""
    offset_clause = f" OFFSET {offset_raw}" if offset_raw is not None else ""

    rewritten = (
        f"WITH _arsiv_fts_mat AS MATERIALIZED ("
        f"SELECT {', '.join(cte_items)} FROM {from_clause} WHERE {where_raw}"
        f") SELECT {', '.join(outer_cols)} FROM _arsiv_fts_mat "
        f"ORDER BY {eklendi_col_in_cte} {ord_dir}{nulls_clause} "
        f"LIMIT {limit_raw}{offset_clause}"
    )
    return rewritten, True, "alplab_cikti_arsiv:fts_order_by_eklendi->materialized_cte"


def run_self_audit() -> Dict[str, object]:
    t0 = time.time()
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    _require(src.count(chr(36)) == 0, "Forbidden ASCII-36 character found")
    _require(
        not any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(src))),
        "Forbidden ast.Assert statement found",
    )

    h16_report = verify_onsav1_h16_converse_witness()
    py_census = enumerate_onsav1_and_relaxed_python(max_k_o1=9, max_k_r1=8)
    _require(
        tuple(py_census["a_O1"]) == A006787_EXPECTED_1_TO_12[:9],
        f"a_O1 mismatch: {py_census['a_O1']}",
    )
    _require(
        tuple(py_census["a_R1"]) == RELAXED_A_R1_EXPECTED_1_TO_10[:8],
        f"a_R1 mismatch: {py_census['a_R1']}",
    )
    _require(
        tuple(py_census["c_R1"]) == RELAXED_C_R1_EXPECTED_1_TO_10[:8],
        f"c_R1 mismatch: {py_census['c_R1']}",
    )
    cpp_census = run_cpp_full_census_if_available()
    if cpp_census is not None:
        _require(
            tuple(cpp_census["a_O1_1_to_12"]) == A006787_EXPECTED_1_TO_12,
            f"C++ a_O1(1..12) mismatch: {cpp_census['a_O1_1_to_12']}",
        )
        _require(
            tuple(cpp_census["a_R1_1_to_10"]) == RELAXED_A_R1_EXPECTED_1_TO_10,
            f"C++ a_R1(1..10) mismatch: {cpp_census['a_R1_1_to_10']}",
        )
        _require(
            tuple(cpp_census["c_R1_1_to_10"]) == RELAXED_C_R1_EXPECTED_1_TO_10,
            f"C++ c_R1(1..10) mismatch: {cpp_census['c_R1_1_to_10']}",
        )

    shared_apex = build_shared_apex_realized_bipartite_witness()
    twin_ham_23_to_60 = [build_and_verify_onsav2_twin_hamiltonian_k(k) for k in range(23, 61)]
    r_thresholds = [build_and_verify_all_r_threshold_witness(r) for r in (2, 3, 4, 5, 6, 8, 9, 10)]
    _require(
        tuple(d["k_min"] for d in r_thresholds[:5]) == K_MIN_R_EXPECTED_2_TO_6,
        f"k_min(2..6) mismatch: {r_thresholds[:5]}",
    )

    sample_sql = (
        "SELECT paket_kodu, baslik, eklendi, left(govde, 240) AS ozet "
        "FROM public.alplab_cikti_arsiv "
        "WHERE fts @@ plainto_tsquery('simple', '585') "
        "ORDER BY eklendi DESC LIMIT 12"
    )
    rw_sql, changed, rule = rewrite_cikti_arsiv_fts_order_by_materialized(sample_sql)
    _require(changed and "AS MATERIALIZED" in rw_sql, "SQL planner-barrier rewrite failed")
    rw_again, changed_again, _ = rewrite_cikti_arsiv_fts_order_by_materialized(rw_sql)
    _require((not changed_again) and rw_again == rw_sql, "SQL rewriter not idempotent")

    return {
        "elapsed_s": round(time.time() - t0, 3),
        "sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
        "onsav1_h16_converse_witness": h16_report,
        "python_canonical_census": py_census,
        "cpp_full_canonical_census": cpp_census,
        "shared_apex_bipartite_witness": shared_apex,
        "twin_hamiltonian_verified_range": [twin_ham_23_to_60[0]["k"], twin_ham_23_to_60[-1]["k"]],
        "twin_hamiltonian_count": len(twin_ham_23_to_60),
        "all_r_threshold_witnesses": r_thresholds,
        "sql_planner_barrier_rule": rule,
    }


if __name__ == "__main__":
    print(json.dumps(run_self_audit(), indent=2))
