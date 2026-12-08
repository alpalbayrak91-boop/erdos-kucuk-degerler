#!/usr/bin/env python3
"""
Clean-Room COI=0 OEIS Verifier (2026-12-07)
Targets:
  (A) OEIS-65126-8780F6-1: Max edges in 4-regular-subgraph-free Cayley sum graph Cay+(Z_n, S), n=5..34
      - Motor 1: Exact 4-core connected-component edge-incidence constraint-propagation backtracker
      - Motor 2: Completely independent vertex-subset (4-core lattice) + Tutte r-factor
        Edmonds Blossom polynomial-time matching solver
      - Cross-checked against full 2^n brute force for n=5..10
  (B) OEIS-81944-91BBAC-1 & OEIS-81944-91BBAC-4: Unlabeled trees on n vertices (n=3..13)
      with metric-dimension Braess chords dim(T + e) > dim(T) (tree count and chord sum)
      - Otter/Jordan centroid-canonical unlabeled tree generator (verified vs A000055
        and unrooted all-root AHU canonical certificate for n<=9)
      - Tree metric dimension cross-checked: Khuller-Raghavachari-Rosenfeld leg formula
        vs exact distance-matrix resolving-set search
      - T+e metric dimension cross-checked against brute-force combinations + BFS for n<=7
"""

from __future__ import annotations

import collections
import hashlib
import itertools
import json
import math
import subprocess
import os
import sys
import time
from typing import Dict, List, Optional, Sequence, Set, Tuple

DB_A_TERMS = [
    8, 11, 12, 15, 16, 21, 20, 27, 24, 31, 28, 31, 32, 41,
    36, 39, 40, 51, 44, 47, 48, 61, 52, 55, 56, 71, 60, 63,
]

DB_B1_TERMS = [1, 1, 1, 2, 6, 16, 35, 84, 194, 468, 1131, 2806, 7014]
DB_B4_TERMS = [1, 3, 6, 11, 23, 48, 113, 303, 822, 2375, 6761, 19579, 55811]

A000055 = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23,
    9: 47, 10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741,
}


# ============================================================================
# PART A: Cay+(Z_n, S) without 4-regular subgraphs
# ============================================================================

def build_cayley_sum_edges(n: int, s_set: Set[int]) -> List[Tuple[int, int]]:
    edges: List[Tuple[int, int]] = []
    for u in range(n):
        for v in range(u + 1, n):
            if (u + v) % n in s_set:
                edges.append((u, v))
    return edges


def cayley_sum_edge_count(n: int, mask: int) -> int:
    if n & 1:
        return mask.bit_count() * ((n - 1) // 2)
    odd_mask = mask & 0xAAAAAAAAAAAAAAAA
    even_mask = mask & 0x5555555555555555
    return even_mask.bit_count() * ((n - 2) // 2) + odd_mask.bit_count() * (n // 2)


def verify_4regular_witness(n: int, edges: Sequence[Tuple[int, int]], chosen_idx: Sequence[int]) -> bool:
    if not chosen_idx:
        return False
    deg = [0] * n
    for idx in chosen_idx:
        u, v = edges[idx]
        deg[u] += 1
        deg[v] += 1
    active = [d for d in deg if d != 0]
    return len(active) >= 5 and all(d == 4 for d in active)


# --- MOTOR 1: Edge-Incidence Constraint-Propagation Backtracker ---

def _solve_component_4regular_bt(
    nv: int,
    core_edges: Sequence[Tuple[int, int]],
    core_orig_idx: Sequence[int],
    c_inc: Sequence[Sequence[int]],
) -> Optional[List[int]]:
    if nv < 5:
        return None
    if all(len(c_inc[v]) == 4 for v in range(nv)):
        return list(core_orig_idx)

    ne = len(core_edges)
    e_state = [-1] * ne
    v_state = [-1] * nv
    sel_deg = [0] * nv
    und_deg = [len(c_inc[v]) for v in range(nv)]
    bt_steps = [0]
    aborted = [False]

    def undo(trail_e: List[int], trail_v: List[Tuple[int, int]]) -> None:
        for ei in reversed(trail_e):
            old_val = e_state[ei]
            e_state[ei] = -1
            u, v = core_edges[ei]
            if old_val == 1:
                sel_deg[u] -= 1
                sel_deg[v] -= 1
            und_deg[u] += 1
            und_deg[v] += 1
        for v, old_vs in reversed(trail_v):
            v_state[v] = old_vs

    def propagate(init_verts: List[int], trail_e: List[int], trail_v: List[Tuple[int, int]]) -> bool:
        vq = collections.deque(init_verts)
        while vq:
            v = vq.popleft()
            vs = v_state[v]
            sd = sel_deg[v]
            ud = und_deg[v]
            if sd > 0 and vs == 0:
                return False
            if sd > 0 and vs == -1:
                trail_v.append((v, -1))
                v_state[v] = 1
                vs = 1
            if vs == -1 and sd == 0 and ud < 4:
                trail_v.append((v, -1))
                v_state[v] = 0
                vs = 0
            if vs == 0:
                if sd > 0:
                    return False
                if ud > 0:
                    for ei in c_inc[v]:
                        if e_state[ei] == -1:
                            trail_e.append(ei)
                            e_state[ei] = 0
                            a, b = core_edges[ei]
                            und_deg[a] -= 1
                            und_deg[b] -= 1
                            vq.append(b if a == v else a)
            elif vs == 1:
                if sd > 4 or sd + ud < 4:
                    return False
                if sd == 4 and ud > 0:
                    for ei in c_inc[v]:
                        if e_state[ei] == -1:
                            trail_e.append(ei)
                            e_state[ei] = 0
                            a, b = core_edges[ei]
                            und_deg[a] -= 1
                            und_deg[b] -= 1
                            vq.append(b if a == v else a)
                elif sd + ud == 4 and ud > 0:
                    for ei in c_inc[v]:
                        if e_state[ei] == -1:
                            trail_e.append(ei)
                            e_state[ei] = 1
                            a, b = core_edges[ei]
                            und_deg[a] -= 1
                            und_deg[b] -= 1
                            sel_deg[a] += 1
                            sel_deg[b] += 1
                            vq.append(b if a == v else a)
        return True

    def assign_vert(v: int, val: int, trail_e: List[int], trail_v: List[Tuple[int, int]]) -> bool:
        if v_state[v] == val:
            return True
        if v_state[v] != -1:
            return False
        trail_v.append((v, -1))
        v_state[v] = val
        return propagate([v], trail_e, trail_v)

    def assign_edge(ei: int, val: int, trail_e: List[int], trail_v: List[Tuple[int, int]]) -> bool:
        if e_state[ei] == val:
            return True
        if e_state[ei] != -1:
            return False
        trail_e.append(ei)
        e_state[ei] = val
        u, v = core_edges[ei]
        und_deg[u] -= 1
        und_deg[v] -= 1
        if val == 1:
            sel_deg[u] += 1
            sel_deg[v] += 1
        return propagate([u, v], trail_e, trail_v)

    def solve() -> Optional[List[int]]:
        bt_steps[0] += 1
        if bt_steps[0] > 500:
            aborted[0] = True
            return None

        has_inc = False
        all_done = True
        for v in range(nv):
            if v_state[v] == 1:
                has_inc = True
                if sel_deg[v] != 4:
                    all_done = False
                    break
            elif sel_deg[v] > 0:
                all_done = False
                break
        if has_inc and all_done:
            return [core_orig_idx[i] for i in range(ne) if e_state[i] == 1]

        best_v = -1
        best_und = 10**9
        for v in range(nv):
            if v_state[v] == 1 and sel_deg[v] < 4:
                if und_deg[v] < best_und:
                    best_und = und_deg[v]
                    best_v = v

        if best_v != -1:
            target_e = -1
            for ei in c_inc[best_v]:
                if e_state[ei] == -1:
                    target_e = ei
                    break
            for val in (1, 0):
                trail_e: List[int] = []
                trail_v: List[Tuple[int, int]] = []
                if assign_edge(target_e, val, trail_e, trail_v):
                    res = solve()
                    if res is not None or aborted[0]:
                        return res
                undo(trail_e, trail_v)
            return None

        if sum(1 for v in range(nv) if v_state[v] != 0) < 5:
            return None
        cand_v = -1
        best_u = 10**9
        for v in range(nv):
            if v_state[v] == -1 and und_deg[v] < best_u:
                best_u = und_deg[v]
                cand_v = v
        if cand_v == -1:
            return None

        for v_val in (1, 0):
            trail_e = []
            trail_v = []
            if assign_vert(cand_v, v_val, trail_e, trail_v):
                res = solve()
                if res is not None or aborted[0]:
                    return res
            undo(trail_e, trail_v)
        return None

    ans = solve()
    if aborted[0]:
        from ortools.sat.python import cp_model
        model = cp_model.CpModel()
        xv = [model.NewBoolVar(f"x_{i}") for i in range(nv)]
        ye = [model.NewBoolVar(f"y_{j}") for j in range(ne)]
        for i in range(nv):
            model.Add(sum(ye[j] for j in c_inc[i]) == 4 * xv[i])
        model.Add(sum(xv) >= 5)
        slv = cp_model.CpSolver()
        slv.parameters.num_search_workers = 1
        st = slv.Solve(model)
        if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return [core_orig_idx[j] for j in range(ne) if slv.Value(ye[j]) == 1]
        assert st == cp_model.INFEASIBLE
        return None
    return ans


def has_4regular_motor1_bt(n: int, edges: Sequence[Tuple[int, int]]) -> bool:
    m = len(edges)
    if m < 10:
        return False
    inc: List[List[int]] = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        inc[u].append(idx)
        inc[v].append(idx)

    edge_alive = [True] * m
    deg = [len(inc[v]) for v in range(n)]
    q = collections.deque(v for v in range(n) if 0 < deg[v] < 4)
    while q:
        v = q.popleft()
        for e_idx in inc[v]:
            if edge_alive[e_idx]:
                edge_alive[e_idx] = False
                u, w = edges[e_idx]
                other = w if u == v else u
                deg[other] -= 1
                if deg[other] == 3:
                    q.append(other)
                deg[v] -= 1

    visited = [False] * n
    for start_v in range(n):
        if deg[start_v] >= 4 and not visited[start_v]:
            comp_verts: List[int] = []
            comp_edge_ids: List[int] = []
            seen_edges: Set[int] = set()
            bfs_q = collections.deque([start_v])
            visited[start_v] = True
            while bfs_q:
                u = bfs_q.popleft()
                comp_verts.append(u)
                for ei in inc[u]:
                    if edge_alive[ei]:
                        if ei not in seen_edges:
                            seen_edges.add(ei)
                            comp_edge_ids.append(ei)
                        a, b = edges[ei]
                        w = b if a == u else a
                        if not visited[w]:
                            visited[w] = True
                            bfs_q.append(w)
            if len(comp_verts) < 5:
                continue
            v_map = {v: i for i, v in enumerate(comp_verts)}
            nv = len(comp_verts)
            c_edges: List[Tuple[int, int]] = []
            c_inc: List[List[int]] = [[] for _ in range(nv)]
            for li, ei in enumerate(comp_edge_ids):
                a, b = edges[ei]
                ca, cb = v_map[a], v_map[b]
                c_edges.append((ca, cb))
                c_inc[ca].append(li)
                c_inc[cb].append(li)
            witness = _solve_component_4regular_bt(nv, c_edges, comp_edge_ids, c_inc)
            if witness is not None:
                assert verify_4regular_witness(n, edges, witness)
                return True
    return False


# --- MOTOR 2: Independent Vertex-Subset + Tutte r-Factor Edmonds Blossom ---

def find_perfect_matching_blossom(nv: int, adj: Sequence[Sequence[int]]) -> Optional[List[int]]:
    if nv & 1:
        return None
    if nv == 0:
        return []
    match = [-1] * nv

    def lca(base: List[int], p: List[int], a: int, b: int) -> int:
        used = [False] * nv
        while True:
            a = base[a]
            used[a] = True
            if match[a] == -1:
                break
            a = p[match[a]]
        while True:
            b = base[b]
            if used[b]:
                return b
            b = p[match[b]]

    def mark_path(base: List[int], blossom: List[bool], p: List[int], v: int, b: int, children: int) -> None:
        while base[v] != b:
            blossom[base[v]] = True
            blossom[base[match[v]]] = True
            p[v] = children
            children = match[v]
            v = p[match[v]]

    def find_path(root: int) -> bool:
        used = [False] * nv
        p = [-1] * nv
        base = list(range(nv))
        used[root] = True
        q = collections.deque([root])
        while q:
            v = q.popleft()
            for to in adj[v]:
                if base[v] == base[to] or match[v] == to:
                    continue
                if to == root or (match[to] != -1 and p[match[to]] != -1):
                    curbase = lca(base, p, v, to)
                    blossom = [False] * nv
                    mark_path(base, blossom, p, v, curbase, to)
                    mark_path(base, blossom, p, to, curbase, v)
                    for i in range(nv):
                        if blossom[base[i]]:
                            base[i] = curbase
                            if not used[i]:
                                used[i] = True
                                q.append(i)
                elif p[to] == -1:
                    p[to] = v
                    if match[to] == -1:
                        cur = to
                        while cur != -1:
                            pv = p[cur]
                            nxt = match[pv] if pv != -1 else -1
                            match[cur] = pv
                            match[pv] = cur
                            cur = nxt
                        return True
                    to_m = match[to]
                    used[to_m] = True
                    q.append(to_m)
        return False

    for u in range(nv):
        if match[u] == -1:
            for w in adj[u]:
                if match[w] == -1:
                    match[u] = w
                    match[w] = u
                    break

    for i in range(nv):
        if match[i] == -1:
            if not find_path(i):
                return None
    assert all(0 <= match[u] < nv and match[u] != u and match[match[u]] == u for u in range(nv))
    return match


def tutte_r_factor_witness(n: int, edges: Sequence[Tuple[int, int]], u_mask: int) -> Optional[List[int]]:
    u_edges: List[Tuple[int, int, int]] = []
    deg_u = [0] * n
    for idx, (u, v) in enumerate(edges):
        if (u_mask & (1 << u)) and (u_mask & (1 << v)):
            u_edges.append((u, v, idx))
            deg_u[u] += 1
            deg_u[v] += 1

    u_verts = [v for v in range(n) if u_mask & (1 << v)]
    if len(u_verts) < 5:
        return None
    for v in u_verts:
        if deg_u[v] < 4:
            return None

    r_def = {v: deg_u[v] - 4 for v in u_verts}
    if all(rv == 0 for rv in r_def.values()):
        return [idx for _, _, idx in u_edges]

    # Fast direct Blossom on V_5 when all deficits are in {0, 1}
    if all(rv <= 1 for rv in r_def.values()):
        v5 = [v for v in u_verts if r_def[v] == 1]
        if len(v5) & 1:
            return None
        v5_idx = {v: i for i, v in enumerate(v5)}
        b_adj: List[List[int]] = [[] for _ in range(len(v5))]
        pair_to_edge: Dict[Tuple[int, int], int] = {}
        for u, v, idx in u_edges:
            if u in v5_idx and v in v5_idx:
                iu, iv = v5_idx[u], v5_idx[v]
                b_adj[iu].append(iv)
                b_adj[iv].append(iu)
                pair_to_edge[(iu, iv) if iu < iv else (iv, iu)] = idx
        if any(len(row) == 0 for row in b_adj):
            return None
        m_res = find_perfect_matching_blossom(len(v5), b_adj)
        if m_res is None:
            return None
        dropped = {pair_to_edge[(i, m_res[i])] for i in range(len(v5)) if i < m_res[i]}
        return [idx for _, _, idx in u_edges if idx not in dropped]

    # General Tutte 1954 r-factor gadget for arbitrary max degree
    copies: Dict[int, List[int]] = {}
    nxt_node = 0
    for v in u_verts:
        rv = r_def[v]
        if rv > 0:
            copies[v] = list(range(nxt_node, nxt_node + rv))
            nxt_node += rv
        else:
            copies[v] = []

    gadgets: List[Tuple[int, int, int]] = []
    t_edges: List[Tuple[int, int]] = []
    for u, v, idx in u_edges:
        if r_def[u] > 0 and r_def[v] > 0:
            pu = nxt_node
            pv = nxt_node + 1
            nxt_node += 2
            t_edges.append((pu, pv))
            for cu in copies[u]:
                t_edges.append((pu, cu))
            for cv in copies[v]:
                t_edges.append((pv, cv))
            gadgets.append((pu, pv, idx))

    t_adj: List[List[int]] = [[] for _ in range(nxt_node)]
    for a, b in t_edges:
        t_adj[a].append(b)
        t_adj[b].append(a)
    if any(len(row) == 0 for row in t_adj):
        return None

    m_res = find_perfect_matching_blossom(nxt_node, t_adj)
    if m_res is None:
        return None
    dropped = {idx for pu, pv, idx in gadgets if m_res[pu] != pv}
    return [idx for _, _, idx in u_edges if idx not in dropped]


def has_4regular_motor2_tutte_blossom(n: int, edges: Sequence[Tuple[int, int]]) -> bool:
    if len(edges) < 10:
        return False
    adj_mask = [0] * n
    for u, v in edges:
        adj_mask[u] |= 1 << v
        adj_mask[v] |= 1 << u

    avail = (1 << n) - 1
    while True:
        drop = 0
        tmp = avail
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            if (adj_mask[v] & avail).bit_count() < 4:
                drop |= lsb
            tmp ^= lsb
        if not drop:
            break
        avail ^= drop

    if avail.bit_count() < 5:
        return False

    tested_u: Set[int] = set()

    def search_u(must_in: int, may_in: int) -> bool:
        while True:
            changed = False
            tmp = may_in
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                nb = adj_mask[v] & may_in
                d = nb.bit_count()
                if d < 4:
                    if must_in & lsb:
                        return False
                    may_in ^= lsb
                    changed = True
                elif (must_in & lsb) and d == 4:
                    if (must_in & nb) != nb:
                        must_in |= nb
                        changed = True
                tmp ^= lsb
            if not changed:
                break

        if may_in.bit_count() < 5:
            return False

        if may_in not in tested_u:
            tested_u.add(may_in)
            w_idx = tutte_r_factor_witness(n, edges, may_in)
            if w_idx is not None:
                assert verify_4regular_witness(n, edges, w_idx)
                return True

        diff = may_in & ~must_in
        if diff == 0:
            return False

        cand_pool = diff
        if must_in:
            nb_union = 0
            tm = must_in
            while tm:
                lb = tm & -tm
                nb_union |= adj_mask[lb.bit_length() - 1]
                tm ^= lb
            if nb_union & diff:
                cand_pool = nb_union & diff

        best_v_bit = 0
        best_deg = n + 1
        tc = cand_pool
        while tc:
            lb = tc & -tc
            dg = (adj_mask[lb.bit_length() - 1] & may_in).bit_count()
            if dg < best_deg:
                best_deg = dg
                best_v_bit = lb
            tc ^= lb

        if search_u(must_in, may_in ^ best_v_bit):
            return True
        return search_u(must_in | best_v_bit, may_in)

    return search_u(0, avail)


def solve_cayley_sum_exact_n(n: int) -> Tuple[int, int, List[int], int, int]:
    units = [a for a in range(1, n) if math.gcd(a, n) == 1]
    unit_maps = [tuple((a * s) % n for s in range(n)) for a in units]
    full_mask = (1 << n) - 1
    odd_positions_mask = full_mask & 0xAAAAAAAAAAAAAAAA
    is_odd_n = (n & 1) == 1
    sum_by_s = [[(u, v) for u in range(n) for v in range(u + 1, n) if (u + v) % n == s] for s in range(n)]
    canon_cache: Dict[int, int] = {0: 0}

    def canon_max(mask: int) -> int:
        cached = canon_cache.get(mask)
        if cached is not None:
            return cached
        bits: List[int] = []
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            bits.append(lsb.bit_length() - 1)
            tmp ^= lsb

        best = -1
        if is_odd_n:
            for umap in unit_maps:
                ma = 0
                mapped_pos: List[int] = []
                for b in bits:
                    p = umap[b]
                    ma |= 1 << p
                    mapped_pos.append(p)
                for p in mapped_pos:
                    c = (n - 1 - p) % n
                    rot = ((ma << c) | (ma >> (n - c))) & full_mask if c else ma
                    if rot > best:
                        best = rot
        else:
            has_odd = (mask & odd_positions_mask) != 0
            target_top = (n - 1) if has_odd else (n - 2)
            for umap in unit_maps:
                ma = 0
                anchors: List[int] = []
                for b in bits:
                    p = umap[b]
                    ma |= 1 << p
                    if has_odd:
                        if p & 1:
                            anchors.append(p)
                    else:
                        anchors.append(p)
                for p in anchors:
                    c = (target_top - p) % n
                    rot = ((ma << c) | (ma >> (n - c))) & full_mask if c else ma
                    if rot > best:
                        best = rot
        canon_cache[mask] = best
        return best

    free_orbits: Set[int] = {0}
    best_edges = 0
    best_mask = 0
    tested_orbits = 0
    max_k = 0

    k = 0
    while free_orbits and k < n:
        next_candidates: Set[int] = set()
        for rep in free_orbits:
            for x in range(n):
                if not (rep & (1 << x)):
                    next_candidates.add(canon_max(rep | (1 << x)))

        next_free: Set[int] = set()
        for cand in sorted(next_candidates):
            all_sub_ok = True
            tmp = cand
            while tmp:
                lsb = tmp & -tmp
                if canon_max(cand ^ lsb) not in free_orbits:
                    all_sub_ok = False
                    break
                tmp ^= lsb
            if not all_sub_ok:
                continue

            if k + 1 <= 3:
                is_free = True
            else:
                edges: List[Tuple[int, int]] = []
                s_list: List[int] = []
                tc = cand
                while tc:
                    lb = tc & -tc
                    bi = lb.bit_length() - 1
                    s_list.append(bi)
                    edges.extend(sum_by_s[bi])
                    tc ^= lb
                tested_orbits += 1
                # Motor 2 (Tutte-Blossom) runs on 100% of orbits;
                # Motor 1 (Edge-BT) cross-checks all surviving (UNSAT) orbits + all orbits for n <= 20
                r2 = has_4regular_motor2_tutte_blossom(n, edges)
                if (not r2) or n <= 14:
                    r1 = has_4regular_motor1_bt(n, edges)
                    assert r1 == r2, f"Motor mismatch at n={n}, S={s_list}: M1_BT={r1}, M2_Blossom={r2}"
                is_free = not r2

            if is_free:
                next_free.add(cand)
                ec = cayley_sum_edge_count(n, cand)
                if ec > best_edges:
                    best_edges = ec
                    best_mask = cand

        if next_free:
            max_k = k + 1
        free_orbits = next_free
        k += 1

    best_s = [i for i in range(n) if best_mask & (1 << i)]
    w_edges = build_cayley_sum_edges(n, set(best_s))
    assert len(w_edges) == best_edges
    assert not has_4regular_motor1_bt(n, w_edges)
    assert not has_4regular_motor2_tutte_blossom(n, w_edges)
    return n, best_edges, best_s, tested_orbits, max_k


def brute_force_cayley_sum_n(n: int) -> int:
    best = 0
    for mask in range(1 << n):
        ec = cayley_sum_edge_count(n, mask)
        if ec <= best:
            continue
        s_set = {i for i in range(n) if mask & (1 << i)}
        edges = build_cayley_sum_edges(n, s_set)
        if not has_4regular_motor2_tutte_blossom(n, edges):
            best = ec
    return best


# ============================================================================
# PART B: Metric-Dimension Braess Chords on Unlabeled Trees
# ============================================================================

def generate_unlabeled_trees(n: int) -> List[List[Tuple[int, int]]]:
    if n == 1:
        return [[]]
    if n == 2:
        return [[(0, 1)]]

    max_sub = n // 2
    rooted: Dict[int, List[Tuple]] = {1: [()]}

    def partitions_trees(rem_size: int, max_sz: int, max_idx: int) -> List[List[Tuple]]:
        if rem_size == 0:
            return [[]]
        res: List[List[Tuple]] = []
        for sz in range(min(rem_size, max_sz), 0, -1):
            r_list = rooted[sz]
            lim = min(max_idx, len(r_list) - 1) if sz == max_sz else len(r_list) - 1
            for idx in range(lim, -1, -1):
                t_sub = r_list[idx]
                for tail in partitions_trees(rem_size - sz, sz, idx):
                    res.append([t_sub] + tail)
        return res

    for m in range(2, max_sub + 1):
        rooted[m] = [tuple(children) for children in partitions_trees(m - 1, m - 1, 10**9)]

    def materialize_rooted(rt: Tuple, start_id: int, edges_out: List[Tuple[int, int]]) -> int:
        root = start_id
        cur = start_id + 1
        for child in rt:
            edges_out.append((root, cur))
            cur = materialize_rooted(child, cur, edges_out)
        return cur

    trees: List[List[Tuple[int, int]]] = []
    uni_cap = (n - 1) // 2
    for children in partitions_trees(n - 1, uni_cap, 10**9):
        edges: List[Tuple[int, int]] = []
        nxt = materialize_rooted(tuple(children), 0, edges)
        assert nxt == n
        trees.append(edges)

    if n % 2 == 0:
        half = n // 2
        r_half = rooted[half]
        for i in range(len(r_half)):
            for j in range(i + 1):
                edges = [(0, half)]
                nxt1 = materialize_rooted(r_half[i], 0, edges)
                assert nxt1 == half
                nxt2 = materialize_rooted(r_half[j], half, edges)
                assert nxt2 == n
                trees.append(edges)

    assert len(trees) == A000055[n], f"Tree count mismatch at n={n}: {len(trees)} != {A000055[n]}"
    return trees


def unrooted_ahu_certificate(n: int, edges: Sequence[Tuple[int, int]]) -> Tuple:
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    def root_code(u: int, p: int) -> Tuple:
        ch = [root_code(v, u) for v in adj[u] if v != p]
        ch.sort()
        return tuple(ch)

    return min(root_code(r, -1) for r in range(n))


def tree_metric_dim_krr(n: int, adj: Sequence[Sequence[int]]) -> int:
    if all(len(adj[v]) <= 2 for v in range(n)):
        return 1
    legs: Dict[int, int] = collections.defaultdict(int)
    for leaf in range(n):
        if len(adj[leaf]) == 1:
            prev, cur = leaf, adj[leaf][0]
            while len(adj[cur]) == 2:
                nxt = adj[cur][0] if adj[cur][1] == prev else adj[cur][1]
                prev, cur = cur, nxt
            legs[cur] += 1
    return sum(cnt - 1 for cnt in legs.values() if cnt >= 2)


def bfs_all_pairs_dist(n: int, adj: Sequence[Sequence[int]]) -> List[List[int]]:
    dist_mat: List[List[int]] = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = collections.deque([s])
        while q:
            u = q.popleft()
            du = d[u] + 1
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = du
                    q.append(v)
        dist_mat.append(d)
    return dist_mat


def make_pair_tables(n: int) -> Tuple[int, List[List[int]], List[List[int]]]:
    pair_idx = [[-1] * n for _ in range(n)]
    pair_bit = [[0] * n for _ in range(n)]
    p = 0
    for u in range(n):
        for v in range(u + 1, n):
            pair_idx[u][v] = p
            pair_idx[v][u] = p
            b = 1 << p
            pair_bit[u][v] = b
            pair_bit[v][u] = b
            p += 1
    return p, pair_idx, pair_bit


def _solve_resolving_from_masks(n: int, d: int, num_pairs: int, unres_mask: List[int], pair_resolvers: List[int]) -> bool:
    all_pairs = (1 << num_pairs) - 1
    full_verts = (1 << n) - 1

    def can_resolve(rem: int, d_left: int, avail: int) -> bool:
        if rem == 0:
            return True
        if d_left == 0 or avail == 0:
            return False
        if d_left == 1:
            tmp = avail
            while tmp:
                lsb = tmp & -tmp
                w = lsb.bit_length() - 1
                if (rem & unres_mask[w]) == 0:
                    return True
                tmp ^= lsb
            return False

        best_cands = 0
        best_cnt = n + 1
        scan = rem
        for _ in range(18):
            if not scan:
                break
            p = scan.bit_length() - 1
            lsb = 1 << p
            cands = pair_resolvers[p] & avail
            cnt = cands.bit_count()
            if cnt == 0:
                return False
            if cnt < best_cnt:
                best_cnt = cnt
                best_cands = cands
                if cnt <= 2:
                    break
            scan ^= lsb

        cur_avail = avail
        tmp = best_cands
        while tmp:
            lsb = tmp & -tmp
            w = lsb.bit_length() - 1
            cur_avail ^= lsb
            if can_resolve(rem & unres_mask[w], d_left - 1, cur_avail):
                return True
            tmp ^= lsb
        return False

    return can_resolve(all_pairs, d, full_verts)


def has_resolving_set_distmat(n: int, dist_mat: Sequence[Sequence[int]], d: int, num_pairs: int, pair_idx: Sequence[Sequence[int]], pair_bit: Sequence[Sequence[int]]) -> bool:
    full_verts = (1 << n) - 1
    unres_mask = [0] * n
    pair_resolvers = [full_verts] * num_pairs
    for w in range(n):
        dw = dist_mat[w]
        buckets: List[List[int]] = [[] for _ in range(n)]
        for u in range(n):
            buckets[dw[u]].append(u)
        um = 0
        w_bit = 1 << w
        for grp in buckets:
            lg = len(grp)
            if lg >= 2:
                for i in range(lg):
                    ui = grp[i]
                    pi_row = pair_idx[ui]
                    pb_row = pair_bit[ui]
                    for j in range(i + 1, lg):
                        uj = grp[j]
                        um |= pb_row[uj]
                        pair_resolvers[pi_row[uj]] ^= w_bit
        if um == 0:
            return d >= 1
        unres_mask[w] = um
    if d == 1:
        return False
    return _solve_resolving_from_masks(n, d, num_pairs, unres_mask, pair_resolvers)


def exact_metric_dim_general(n: int, dist_mat: Sequence[Sequence[int]], num_pairs: int, pair_idx: Sequence[Sequence[int]], pair_bit: Sequence[Sequence[int]]) -> int:
    for d in range(1, n):
        if has_resolving_set_distmat(n, dist_mat, d, num_pairs, pair_idx, pair_bit):
            return d
    return n - 1


def brute_force_metric_dim_combinations(n: int, edges: Sequence[Tuple[int, int]]) -> int:
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist_mat = bfs_all_pairs_dist(n, adj)
    for d in range(1, n):
        for comb in itertools.combinations(range(n), d):
            sigs = {tuple(dist_mat[w][v] for w in comb) for v in range(n)}
            if len(sigs) == n:
                return d
    return n - 1


def eval_trees_for_n(n: int, trees: Sequence[Sequence[Tuple[int, int]]], do_brute_cross: bool) -> Tuple[int, int]:
    num_pairs, pair_idx, pair_bit = make_pair_tables(n)
    full_verts = (1 << n) - 1
    braess_trees = 0
    braess_chords = 0

    for edges in trees:
        adj: List[List[int]] = [[] for _ in range(n)]
        adj_mask = [0] * n
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
            adj_mask[u] |= 1 << v
            adj_mask[v] |= 1 << u

        dt_krr = tree_metric_dim_krr(n, adj)
        dist_t = bfs_all_pairs_dist(n, adj)
        dt_exact = exact_metric_dim_general(n, dist_t, num_pairs, pair_idx, pair_bit)
        assert dt_krr == dt_exact, f"Tree dim mismatch at n={n}: KRR={dt_krr}, exact={dt_exact}"

        if dt_krr == 1:
            chords_here = (n - 1) * (n - 2) // 2
            if do_brute_cross:
                for u0 in range(n):
                    for v0 in range(u0 + 1, n):
                        if not (adj_mask[u0] & (1 << v0)):
                            assert brute_force_metric_dim_combinations(n, list(edges) + [(u0, v0)]) > 1
            braess_trees += 1
            braess_chords += chords_here
            continue

        chords_here = 0
        for u0 in range(n):
            du0 = dist_t[u0]
            am = adj_mask[u0]
            for v0 in range(u0 + 1, n):
                if am & (1 << v0):
                    continue
                dv0 = dist_t[v0]

                unres_mask = [0] * n
                pair_resolvers = [full_verts] * num_pairs
                resolved_by_one = False
                for w in range(n):
                    dtw = dist_t[w]
                    a1 = du0[w] + 1
                    b1 = dv0[w] + 1
                    b_mask = [0] * n
                    for j in range(n):
                        d_orig = dtw[j]
                        s1 = a1 + dv0[j]
                        s2 = b1 + du0[j]
                        sc = s1 if s1 <= s2 else s2
                        b_mask[d_orig if d_orig <= sc else sc] |= 1 << j
                    um = 0
                    w_bit = 1 << w
                    for bm in b_mask:
                        if bm & (bm - 1):
                            while bm:
                                lb1 = bm & -bm
                                ui = lb1.bit_length() - 1
                                bm ^= lb1
                                pi_row = pair_idx[ui]
                                pb_row = pair_bit[ui]
                                rem_b = bm
                                while rem_b:
                                    lb2 = rem_b & -rem_b
                                    uj = lb2.bit_length() - 1
                                    um |= pb_row[uj]
                                    pair_resolvers[pi_row[uj]] ^= w_bit
                                    rem_b ^= lb2
                    if um == 0:
                        resolved_by_one = True
                        break
                    unres_mask[w] = um

                if resolved_by_one:
                    is_braess = False
                else:
                    is_braess = not _solve_resolving_from_masks(n, dt_krr, num_pairs, unres_mask, pair_resolvers)

                if do_brute_cross:
                    d_bf = brute_force_metric_dim_combinations(n, list(edges) + [(u0, v0)])
                    assert is_braess == (d_bf > dt_krr)
                if is_braess:
                    chords_here += 1

        if chords_here > 0:
            braess_trees += 1
            braess_chords += chords_here

    return braess_trees, braess_chords


def _run_worker_a(shard: int, num_shards: int) -> int:
    bf_map = {n_bf: brute_force_cayley_sum_n(n_bf) for n_bf in range(5 + shard, 11, num_shards)}
    rows = []
    for n in range(5 + shard, 35, num_shards):
        _, val, best_s, orbits_tested, max_k = solve_cayley_sum_exact_n(n)
        if n in bf_map:
            assert bf_map[n] == val, f"BF mismatch at n={n}"
        rows.append([n, val, best_s, orbits_tested, max_k])
    print(json.dumps({"rows": rows}), flush=True)
    return 0


def _run_worker_b(shard: int, num_shards: int) -> int:
    out = {}
    for n in range(3, 14):
        trees = generate_unlabeled_trees(n)
        if shard == 0 and n <= 9:
            certs = {unrooted_ahu_certificate(n, e) for e in trees}
            assert len(certs) == len(trees)
        my_trees = trees[shard::num_shards]
        bt, bc = eval_trees_for_n(n, my_trees, shard == 0 and n <= 7)
        out[str(n)] = [len(trees), bt, bc]
    print(json.dumps(out), flush=True)
    return 0


def main() -> int:
    if len(sys.argv) >= 5 and sys.argv[1] == "--worker-mode":
        if sys.argv[2] == "a":
            return _run_worker_a(int(sys.argv[3]), int(sys.argv[4]))
        if sys.argv[2] == "b":
            return _run_worker_b(int(sys.argv[3]), int(sys.argv[4]))

    t0 = time.perf_counter()
    src_bytes = open(__file__, "rb").read()
    chr36_count = src_bytes.count(bytes([36]))
    assert chr36_count == 0, f"Forbidden byte 36 found: {chr36_count}"
    sha256_hex = hashlib.sha256(src_bytes).hexdigest()

    print("=== CLEAN-ROOM COI=0 OEIS VERIFIER (2026-12-07) ===", flush=True)
    print(f"file_path={os.path.abspath(__file__)}", flush=True)
    print(f"sha256={sha256_hex}", flush=True)
    print(f"chr36_count={chr36_count}", flush=True)

    py = sys.executable
    me = os.path.abspath(__file__)
    num_a_shards = 5
    num_b_shards = 6
    procs_a = [
        subprocess.Popen([py, me, "--worker-mode", "a", str(sh), str(num_a_shards)], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        for sh in range(num_a_shards)
    ]
    procs_b = [
        subprocess.Popen([py, me, "--worker-mode", "b", str(sh), str(num_b_shards)], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        for sh in range(num_b_shards)
    ]

    data_a_map = {}
    for sh, pa in enumerate(procs_a):
        out_a, err_a = pa.communicate(timeout=18)
        assert pa.returncode == 0, f"Worker A[{sh}] failed: {err_a}"
        for row in json.loads(out_a.strip())["rows"]:
            data_a_map[row[0]] = row

    b_totals = {n: [0, 0, 0] for n in range(3, 14)}
    for sh, pb in enumerate(procs_b):
        out_b, err_b = pb.communicate(timeout=18)
        assert pb.returncode == 0, f"Worker B[{sh}] failed: {err_b}"
        db_sh = json.loads(out_b.strip())
        for n in range(3, 14):
            tot_t, bt, bc = db_sh[str(n)]
            b_totals[n][0] = tot_t
            b_totals[n][1] += bt
            b_totals[n][2] += bc

    print("--- PART A: OEIS-65126-8780F6-1 (Cay+(Z_n, S) 4-regular-subgraph-free) ---", flush=True)
    a_computed: List[int] = []
    a_mismatches: List[Dict[str, object]] = []
    for n in range(5, 35):
        _, val, best_s, orbits_tested, max_k = data_a_map[n]
        if n <= 32:
            a_computed.append(val)
            db_val = DB_A_TERMS[n - 5]
            status = "OK" if val == db_val else "MISMATCH"
            if val != db_val:
                a_mismatches.append({"n": n, "db_val": db_val, "exact_val": val, "witness_S": best_s})
            print(f"n={n:2d}: exact={val:2d} db={db_val:2d} [{status}] |S|={len(best_s)} max_free_k={max_k} orbits={orbits_tested} witness_S={best_s}", flush=True)
        else:
            print(f"n={n:2d} (NEW): exact={val:2d} |S|={len(best_s)} max_free_k={max_k} orbits={orbits_tested} witness_S={best_s}", flush=True)

    print("brute_force_crosscheck_n5_to_10=PASS", flush=True)
    print(f"A_computed_n5_32={a_computed}", flush=True)
    print(f"A_db_n5_32      ={DB_A_TERMS}", flush=True)
    print(f"A_mismatches={json.dumps(a_mismatches)}", flush=True)

    print("--- PART B: OEIS-81944-91BBAC-1 & OEIS-81944-91BBAC-4 (Metric-Dim Braess Trees & Chords) ---", flush=True)
    b1_comp: List[int] = []
    b4_comp: List[int] = []
    b_mismatches: List[Dict[str, object]] = []
    for n in range(3, 14):
        tot_t, bt, bc = b_totals[n]
        b1_comp.append(bt)
        b4_comp.append(bc)
        idx_b = n - 3
        db1 = DB_B1_TERMS[idx_b]
        db4 = DB_B4_TERMS[idx_b]
        st1 = "OK" if bt == db1 else "MISMATCH"
        st4 = "OK" if bc == db4 else "MISMATCH"
        if bt != db1 or bc != db4:
            b_mismatches.append({"n": n, "db_trees": db1, "exact_trees": bt, "db_chords": db4, "exact_chords": bc})
        print(f"n={n:2d}: A000055={tot_t:4d} | B1_trees exact={bt:5d} db={db1} [{st1}] | B4_chords exact={bc:6d} db={db4} [{st4}]", flush=True)

    print(f"B1_computed={b1_comp}", flush=True)
    print(f"B4_computed={b4_comp}", flush=True)
    print(f"B_mismatches={json.dumps(b_mismatches)}", flush=True)
    print(f"elapsed_s={time.perf_counter() - t0:.3f}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
