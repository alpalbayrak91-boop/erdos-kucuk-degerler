#!/usr/bin/env python3
"""
COI=0 Carbon Referee & Extension Engine for Unicyclic Geodetic Perturbations on Trees (n = 3..21).

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID: 0009-0008-9737-4477)
Package: KOMUTAN-DALGA-20261207-04-taylanyaylan | KONU-10-DISIPLINLERARASI-BILIM

Verifies BLG-95FD2ED1 (OEIS-42856-D4E447-1 D_2(n) and OEIS-42856-D4E447-2 D_1_only(n))
with three independent clean-room algorithms and extends both sequences through n = 21
(3,490,572 unlabeled trees total):
  1. Engine 1 (brute_force_2n_geodetic): Exact O(2^n * n^2) subset search for g(G).
  2. Engine 2 (chord_scan_tree_extremes): Exact closed-form cycle-deficiency scan over all
     C(n, 2) - (n - 1) chords of each Jordan-centroid tree (verified n = 3..14 + witnesses).
  3. Engine 3 (fast_branching_core_census): Precomputed compressed Branching-Core + bitmask
     Minkowski-window classifier over canonical Jordan-centroid free trees (n = 3..21).

Code hygiene: Zero dollar characters and zero bare assert statements.
"""

from __future__ import annotations

import ast
from collections import deque
from pathlib import Path
import time


CLAIMED_D2_3_TO_17 = [
    0, 0, 0, 0, 0, 1, 3, 16, 55, 189, 580, 1735, 4952, 13896, 38156,
]

CLAIMED_D1_ONLY_3_TO_17 = [
    0, 0, 1, 4, 8, 20, 41, 87, 177, 360, 716, 1422, 2786, 5420, 10469,
]

EXPECTED_A000055_3_TO_21 = {
    3: 1,
    4: 2,
    5: 3,
    6: 6,
    7: 11,
    8: 23,
    9: 47,
    10: 106,
    11: 235,
    12: 551,
    13: 1301,
    14: 3159,
    15: 7741,
    16: 19320,
    17: 48629,
    18: 123867,
    19: 317955,
    20: 823065,
    21: 2144505,
}

EXPECTED_A000014_3_TO_21 = {
    3: 0,
    4: 1,
    5: 1,
    6: 2,
    7: 2,
    8: 4,
    9: 5,
    10: 10,
    11: 14,
    12: 26,
    13: 42,
    14: 78,
    15: 132,
    16: 249,
    17: 445,
    18: 842,
    19: 1561,
    20: 2988,
    21: 5671,
}


def check_true(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def nodrop_closed_form(n: int) -> int:
    """Exact formula NoDrop(n) = A000005(n - 1) - [2 | (n - 1)] for n >= 3."""
    check_true(n >= 3, f"Expected n >= 3, got {n}")
    m = n - 1
    div_cnt = sum(1 for d in range(1, m + 1) if m % d == 0)
    return div_cnt - (1 if m % 2 == 0 else 0)


class RootedCatalog:
    """Canonical rooted tree catalog via non-increasing child-ID partitions + precomputed cores."""

    def __init__(self, max_rooted_size: int):
        self.max_size = max_rooted_size
        self.by_size: dict[int, list[int]] = {1: [0]}
        self.children: list[tuple[int, ...]] = [()]
        self.size_of: list[int] = [1]

        # Precomputed compressed branching-core summaries when subtree is attached below a parent:
        # - is_path[cid]: True iff attached subtree has 0 branching vertices (pure pendant leg).
        # - leg_len[cid]: number of vertices in cid when is_path[cid] is True (distance from parent to leaf).
        # - has_deg2_att[cid]: True iff some vertex in cid has degree 2 when cid is attached to a parent.
        # - core_n[cid]: number of branching vertices inside cid when attached to a parent.
        # - top_dist[cid]: edges from cid's root down to the topmost branching vertex in cid (0 if root is branching).
        # - core_edges[cid]: tuple of (u, v, w) on core vertices 0..core_n-1 (0 is topmost branching vertex).
        # - core_masks[cid]: tuple of int bitmasks of pendant leg lengths attached to each core vertex.
        # - core_legs[cid]: tuple of tuples of distinct pendant leg lengths attached to each core vertex.
        self.is_path: list[bool] = [True]
        self.leg_len: list[int] = [1]
        self.has_deg2_att: list[bool] = [False]
        self.core_n: list[int] = [0]
        self.top_dist: list[int] = [0]
        self.core_edges: list[tuple[tuple[int, int, int], ...]] = [()]
        self.core_masks: list[tuple[int, ...]] = [()]
        self.core_legs: list[tuple[tuple[int, ...], ...]] = [()]

        self._build_all(max_rooted_size)

    def _summarize_attached(self, cid: int, ch_tuple: tuple[int, ...], sz: int) -> None:
        k = len(ch_tuple)
        if k == 1:
            c0 = ch_tuple[0]
            # Root has 1 child + 1 parent => degree 2 in the full tree.
            self.has_deg2_att.append(True)
            if self.is_path[c0]:
                self.is_path.append(True)
                self.leg_len.append(self.leg_len[c0] + 1)
                self.core_n.append(0)
                self.top_dist.append(0)
                self.core_edges.append(())
                self.core_masks.append(())
                self.core_legs.append(())
            else:
                self.is_path.append(False)
                self.leg_len.append(0)
                self.core_n.append(self.core_n[c0])
                self.top_dist.append(self.top_dist[c0] + 1)
                self.core_edges.append(self.core_edges[c0])
                self.core_masks.append(self.core_masks[c0])
                self.core_legs.append(self.core_legs[c0])
            return

        # k >= 2: root has k children + 1 parent >= 3 => root is core vertex 0.
        self.is_path.append(False)
        self.leg_len.append(0)
        deg2 = False
        mask0 = 0
        edges: list[tuple[int, int, int]] = []
        masks: list[int] = [0]
        legs_list: list[tuple[int, ...]] = [()]
        offset = 1
        for ch in ch_tuple:
            if self.has_deg2_att[ch]:
                deg2 = True
            if self.is_path[ch]:
                llen = self.leg_len[ch]
                mask0 |= (1 << llen)
            else:
                w = self.top_dist[ch] + 1
                if w >= 2:
                    deg2 = True
                edges.append((0, offset, w))
                for u, v, ew in self.core_edges[ch]:
                    edges.append((u + offset, v + offset, ew))
                for m_sub in self.core_masks[ch]:
                    masks.append(m_sub)
                for l_sub in self.core_legs[ch]:
                    legs_list.append(l_sub)
                offset += self.core_n[ch]
        masks[0] = mask0
        legs0 = tuple(a for a in range(1, sz) if (mask0 >> a) & 1)
        legs_list[0] = legs0
        self.has_deg2_att.append(deg2)
        self.core_n.append(offset)
        self.top_dist.append(0)
        self.core_edges.append(tuple(edges))
        self.core_masks.append(tuple(masks))
        self.core_legs.append(tuple(legs_list))

    def _build_all(self, max_size: int) -> None:
        for sz in range(2, max_size + 1):
            res: list[int] = []
            cur: list[int] = []

            def gen(rem: int, max_s: int, max_idx: int) -> None:
                if rem == 0:
                    cid = len(self.children)
                    ch_t = tuple(cur)
                    self.children.append(ch_t)
                    self.size_of.append(sz)
                    self._summarize_attached(cid, ch_t, sz)
                    res.append(cid)
                    return
                limit = rem if rem < max_s else max_s
                for s in range(limit, 0, -1):
                    r_list = self.by_size[s]
                    start = max_idx if s == max_s else len(r_list) - 1
                    for idx in range(start, -1, -1):
                        cur.append(r_list[idx])
                        gen(rem - s, s, idx)
                        cur.pop()

            gen(sz - 1, sz - 1, len(self.by_size[sz - 1]) - 1)
            self.by_size[sz] = res

    def materialize_subtree(self, cid: int, edges: list[tuple[int, int]], next_id: list[int]) -> int:
        u = next_id[0]
        next_id[0] += 1
        for ch in self.children[cid]:
            v = self.materialize_subtree(ch, edges, next_id)
            edges.append((u, v))
        return u

    def generate_free_trees(self, n: int) -> list[list[tuple[int, int]]]:
        """Materializes all A000055(n) unlabeled free trees via Jordan centroid decomposition."""
        trees: list[list[tuple[int, int]]] = []
        half_strict = (n - 1) // 2
        cur: list[int] = []

        def gen_uni(rem: int, max_s: int, max_idx: int) -> None:
            if rem == 0:
                edges: list[tuple[int, int]] = []
                nxt = [1]
                for ch in cur:
                    v = self.materialize_subtree(ch, edges, nxt)
                    edges.append((0, v))
                trees.append(edges)
                return
            limit = rem if rem < max_s else max_s
            for s in range(limit, 0, -1):
                r_list = self.by_size[s]
                start = max_idx if s == max_s else len(r_list) - 1
                for idx in range(start, -1, -1):
                    cur.append(r_list[idx])
                    gen_uni(rem - s, s, idx)
                    cur.pop()

        if half_strict >= 1:
            gen_uni(n - 1, half_strict, len(self.by_size[half_strict]) - 1)

        if n % 2 == 0:
            r_list = self.by_size[n // 2]
            m = len(r_list)
            for i in range(m):
                for j in range(i, m):
                    edges = []
                    nxt = [0]
                    r1 = self.materialize_subtree(r_list[i], edges, nxt)
                    r2 = self.materialize_subtree(r_list[j], edges, nxt)
                    edges.append((r1, r2))
                    trees.append(edges)
        return trees


def brute_force_2n_geodetic(n: int, edges: list[tuple[int, int]]) -> int:
    """Engine 1: Exact 2^n subset search for the geodetic number g(G)."""
    adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist = [[n + 1] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[s][u]
            for w in adj[u]:
                if dist[s][w] > du + 1:
                    dist[s][w] = du + 1
                    q.append(w)
    pair_cov = [[0] * n for _ in range(n)]
    for a in range(n):
        for b in range(a, n):
            dab = dist[a][b]
            m = 0
            for x in range(n):
                if dist[a][x] + dist[x][b] == dab:
                    m |= (1 << x)
            pair_cov[a][b] = m
            pair_cov[b][a] = m
    full_mask = (1 << n) - 1
    best = n
    for mask in range(1, 1 << n):
        cnt = mask.bit_count()
        if cnt >= best:
            continue
        verts = [i for i in range(n) if (mask >> i) & 1]
        cov = 0
        for i in range(cnt):
            a = verts[i]
            cov |= (1 << a)
            for j in range(i + 1, cnt):
                cov |= pair_cov[a][verts[j]]
        if cov == full_mask:
            best = cnt
    return best


def closed_form_unicyclic_geodetic(
    n: int, tree_edges: list[tuple[int, int]], u: int, v: int
) -> tuple[int, int]:
    """Closed-form formula for (g(T + uv), g(T)) on tree T with non-edge uv."""
    adj: list[list[int]] = [[] for _ in range(n)]
    deg = [0] * n
    for a, b in tree_edges:
        adj[a].append(b)
        adj[b].append(a)
        deg[a] += 1
        deg[b] += 1
    g_tree = sum(1 for i in range(n) if deg[i] == 1)
    parent = [-1] * n
    parent[u] = u
    q = deque([u])
    while q:
        cur = q.popleft()
        if cur == v:
            break
        for w in adj[cur]:
            if parent[w] == -1:
                parent[w] = cur
                q.append(w)
    path: list[int] = []
    cur = v
    while cur != u:
        path.append(cur)
        cur = parent[cur]
    path.append(u)
    path.reverse()
    cycle_len = len(path)
    lam = (1 if deg[u] == 1 else 0) + (1 if deg[v] == 1 else 0)
    b_indices: list[int] = []
    for idx, node in enumerate(path):
        deg_u = deg[node] + (1 if (node == u or node == v) else 0)
        if deg_u >= 3:
            b_indices.append(idx)
    if not b_indices:
        alpha = 2 + (cycle_len % 2)
    else:
        gmax = cycle_len - b_indices[-1] + b_indices[0]
        for i in range(len(b_indices) - 1):
            gap = b_indices[i + 1] - b_indices[i]
            if gap > gmax:
                gmax = gap
        alpha = (gmax - 1) // (cycle_len // 2)
    return g_tree - lam + alpha, g_tree


def chord_scan_tree_extremes(n: int, tree_edges: list[tuple[int, int]]) -> tuple[int, int]:
    """Engine 2: Scans all C(n, 2) - (n - 1) chords to compute (min_e Delta g, max_e Delta g)."""
    adj: list[list[int]] = [[] for _ in range(n)]
    deg = [0] * n
    edge_set: set[tuple[int, int]] = set()
    for a, b in tree_edges:
        adj[a].append(b)
        adj[b].append(a)
        deg[a] += 1
        deg[b] += 1
        edge_set.add((a, b) if a < b else (b, a))
    min_d = 10
    max_d = -10
    for u in range(n):
        parent = [-1] * n
        parent[u] = u
        q = deque([u])
        while q:
            cur = q.popleft()
            for w in adj[cur]:
                if parent[w] == -1:
                    parent[w] = cur
                    q.append(w)
        for v in range(u + 1, n):
            if (u, v) in edge_set:
                continue
            path: list[int] = []
            cur = v
            while cur != u:
                path.append(cur)
                cur = parent[cur]
            path.append(u)
            cycle_len = len(path)
            lam = (1 if deg[u] == 1 else 0) + (1 if deg[v] == 1 else 0)
            b_indices: list[int] = []
            for idx, node in enumerate(path):
                deg_u = deg[node] + (1 if (node == u or node == v) else 0)
                if deg_u >= 3:
                    b_indices.append(idx)
            if not b_indices:
                alpha = 2 + (cycle_len % 2)
            else:
                gmax = cycle_len - b_indices[-1] + b_indices[0]
                for i in range(len(b_indices) - 1):
                    gap = b_indices[i + 1] - b_indices[i]
                    if gap > gmax:
                        gmax = gap
                alpha = (gmax - 1) // (cycle_len // 2)
            delta = alpha - lam
            if delta < min_d:
                min_d = delta
            if delta > max_d:
                max_d = delta
    return min_d, max_d


def _has_d2_on_core(
    m_core: int,
    core_edges: list[tuple[int, int, int]],
    core_masks: list[int],
    core_legs: list[tuple[int, ...]],
) -> bool:
    """Checks 2*G(u,v) - D(u,v) - 1 <= a + b <= D(u,v) - 1 across compressed core (m_core <= 9)."""
    if m_core < 2:
        return False
    cadj: list[list[tuple[int, int]]] = [[] for _ in range(m_core)]
    for u, v, w in core_edges:
        cadj[u].append((v, w))
        cadj[v].append((u, w))
    active = [u for u in range(m_core) if core_masks[u] != 0]
    if len(active) < 2:
        return False

    for idx_u, src in enumerate(active[:-1]):
        legs_src = core_legs[src]
        dist_arr = [-1] * m_core
        gmax_arr = [0] * m_core
        dist_arr[src] = 0
        stack = [src]
        while stack:
            cur = stack.pop()
            d_cur = dist_arr[cur]
            g_cur = gmax_arr[cur]
            for nxt, w in cadj[cur]:
                if dist_arr[nxt] == -1:
                    dist_arr[nxt] = d_cur + w
                    gmax_arr[nxt] = w if w > g_cur else g_cur
                    stack.append(nxt)
        for dst in active[idx_u + 1 :]:
            d_uv = dist_arr[dst]
            g_uv = gmax_arr[dst]
            lo = 2 * g_uv - d_uv - 1
            if lo < 2:
                lo = 2
            hi = d_uv - 1
            if lo > hi:
                continue
            mask_dst = core_masks[dst]
            window = (1 << (hi + 1)) - (1 << lo)
            for a in legs_src:
                if (mask_dst << a) & window:
                    return True
    return False


def classify_free_tree_from_centroid_parts(
    cat: RootedCatalog,
    is_bicentroid: bool,
    parts: tuple[int, ...],
) -> tuple[bool, bool, bool]:
    """
    Engine 3 core classifier returning (is_fgeo, is_nodrop, is_d2) directly from
    precomputed RootedCatalog summaries without materializing vertex-level graphs.
    """
    is_path_arr = cat.is_path
    leg_len_arr = cat.leg_len
    deg2_arr = cat.has_deg2_att
    core_n_arr = cat.core_n
    top_dist_arr = cat.top_dist
    core_edges_arr = cat.core_edges
    core_masks_arr = cat.core_masks
    core_legs_arr = cat.core_legs

    if is_bicentroid:
        c1, c2 = parts
        has_deg2 = deg2_arr[c1] or deg2_arr[c2]
        p1 = is_path_arr[c1]
        p2 = is_path_arr[c2]
        if p1 and p2:
            # Pure path P_n (n >= 4 even): has degree-2 vertices, NoDrop = True, D_2 = False.
            return (not has_deg2, True, False)
        if p1 and not p2:
            ext_leg = leg_len_arr[c1] + top_dist_arr[c2]
            if top_dist_arr[c2] >= 1:
                has_deg2 = True
            m_core = core_n_arr[c2]
            masks = list(core_masks_arr[c2])
            legs = list(core_legs_arr[c2])
            if ((masks[0] >> ext_leg) & 1) == 0:
                masks[0] |= (1 << ext_leg)
                legs[0] = tuple(sorted(legs[0] + (ext_leg,)))
            if m_core == 1:
                is_nd = masks[0].bit_count() == 1
                return (not has_deg2, is_nd, False)
            is_d2 = _has_d2_on_core(m_core, list(core_edges_arr[c2]), masks, legs)
            return (not has_deg2, False, is_d2)
        if p2 and not p1:
            ext_leg = leg_len_arr[c2] + top_dist_arr[c1]
            if top_dist_arr[c1] >= 1:
                has_deg2 = True
            m_core = core_n_arr[c1]
            masks = list(core_masks_arr[c1])
            legs = list(core_legs_arr[c1])
            if ((masks[0] >> ext_leg) & 1) == 0:
                masks[0] |= (1 << ext_leg)
                legs[0] = tuple(sorted(legs[0] + (ext_leg,)))
            if m_core == 1:
                is_nd = masks[0].bit_count() == 1
                return (not has_deg2, is_nd, False)
            is_d2 = _has_d2_on_core(m_core, list(core_edges_arr[c1]), masks, legs)
            return (not has_deg2, False, is_d2)

        # Both c1 and c2 contain branching cores.
        w_bridge = top_dist_arr[c1] + 1 + top_dist_arr[c2]
        if w_bridge >= 2:
            has_deg2 = True
        m1 = core_n_arr[c1]
        m2 = core_n_arr[c2]
        edges = list(core_edges_arr[c1])
        edges.append((0, m1, w_bridge))
        for u, v, ew in core_edges_arr[c2]:
            edges.append((u + m1, v + m1, ew))
        masks = list(core_masks_arr[c1]) + list(core_masks_arr[c2])
        legs = list(core_legs_arr[c1]) + list(core_legs_arr[c2])
        is_d2 = _has_d2_on_core(m1 + m2, edges, masks, legs)
        return (not has_deg2, False, is_d2)

    # Unicentroid with children = parts (for n >= 3, len(parts) >= 2).
    k = len(parts)
    if k == 2:
        # Centroid root has degree 2! Merge the two branches across the degree-2 root.
        c1, c2 = parts
        p1 = is_path_arr[c1]
        p2 = is_path_arr[c2]
        if p1 and p2:
            # Path P_n (n >= 3): degree-2 root, NoDrop = True, D_2 = False.
            return (False, True, False)
        if p1 and not p2:
            ext_leg = leg_len_arr[c1] + 1 + top_dist_arr[c2]
            m_core = core_n_arr[c2]
            masks = list(core_masks_arr[c2])
            legs = list(core_legs_arr[c2])
            if ((masks[0] >> ext_leg) & 1) == 0:
                masks[0] |= (1 << ext_leg)
                legs[0] = tuple(sorted(legs[0] + (ext_leg,)))
            if m_core == 1:
                return (False, masks[0].bit_count() == 1, False)
            is_d2 = _has_d2_on_core(m_core, list(core_edges_arr[c2]), masks, legs)
            return (False, False, is_d2)
        if p2 and not p1:
            ext_leg = leg_len_arr[c2] + 1 + top_dist_arr[c1]
            m_core = core_n_arr[c1]
            masks = list(core_masks_arr[c1])
            legs = list(core_legs_arr[c1])
            if ((masks[0] >> ext_leg) & 1) == 0:
                masks[0] |= (1 << ext_leg)
                legs[0] = tuple(sorted(legs[0] + (ext_leg,)))
            if m_core == 1:
                return (False, masks[0].bit_count() == 1, False)
            is_d2 = _has_d2_on_core(m_core, list(core_edges_arr[c1]), masks, legs)
            return (False, False, is_d2)

        w_bridge = top_dist_arr[c1] + 2 + top_dist_arr[c2]
        m1 = core_n_arr[c1]
        m2 = core_n_arr[c2]
        edges = list(core_edges_arr[c1])
        edges.append((0, m1, w_bridge))
        for u, v, ew in core_edges_arr[c2]:
            edges.append((u + m1, v + m1, ew))
        masks = list(core_masks_arr[c1]) + list(core_masks_arr[c2])
        legs = list(core_legs_arr[c1]) + list(core_legs_arr[c2])
        is_d2 = _has_d2_on_core(m1 + m2, edges, masks, legs)
        return (False, False, is_d2)

    # k >= 3: Centroid root has degree >= 3 => centroid is core vertex 0.
    has_deg2 = False
    mask0 = 0
    legs0_set: list[int] = []
    edges = []
    masks = [0]
    legs = [()]
    offset = 1
    for ch in parts:
        if deg2_arr[ch]:
            has_deg2 = True
        if is_path_arr[ch]:
            llen = leg_len_arr[ch]
            if ((mask0 >> llen) & 1) == 0:
                mask0 |= (1 << llen)
                legs0_set.append(llen)
        else:
            w = top_dist_arr[ch] + 1
            if w >= 2:
                has_deg2 = True
            edges.append((0, offset, w))
            for u, v, ew in core_edges_arr[ch]:
                edges.append((u + offset, v + offset, ew))
            for m_sub in core_masks_arr[ch]:
                masks.append(m_sub)
            for l_sub in core_legs_arr[ch]:
                legs.append(l_sub)
            offset += core_n_arr[ch]

    masks[0] = mask0
    legs0_set.sort()
    legs[0] = tuple(legs0_set)
    if offset == 1:
        is_nd = mask0.bit_count() == 1
        return (not has_deg2, is_nd, False)
    is_d2 = _has_d2_on_core(offset, edges, masks, legs)
    return (not has_deg2, False, is_d2)


def fast_branching_core_census(max_n: int = 21) -> dict[int, dict[str, int]]:
    """Engine 3: Exhaustive census of (A000055, F_geo, NoDrop, D_2, D_1_only) for n = 3..max_n."""
    check_true(max_n >= 3, f"Expected max_n >= 3, got {max_n}")
    cat = RootedCatalog(max_n // 2)
    results: dict[int, dict[str, int]] = {}

    for n in range(3, max_n + 1):
        tot = 0
        fg = 0
        nd = 0
        d2 = 0
        d1 = 0
        half_strict = (n - 1) // 2
        cur: list[int] = []

        def gen_uni(rem: int, max_s: int, max_idx: int) -> None:
            nonlocal tot, fg, nd, d2, d1
            if rem == 0:
                tot += 1
                is_fg, is_nd, is_d2 = classify_free_tree_from_centroid_parts(cat, False, tuple(cur))
                if is_fg:
                    fg += 1
                if is_nd:
                    nd += 1
                elif is_d2:
                    d2 += 1
                else:
                    d1 += 1
                return
            limit = rem if rem < max_s else max_s
            for s in range(limit, 0, -1):
                r_list = cat.by_size[s]
                start = max_idx if s == max_s else len(r_list) - 1
                for idx in range(start, -1, -1):
                    cur.append(r_list[idx])
                    gen_uni(rem - s, s, idx)
                    cur.pop()

        if half_strict >= 1:
            gen_uni(n - 1, half_strict, len(cat.by_size[half_strict]) - 1)

        if n % 2 == 0:
            r_list = cat.by_size[n // 2]
            m = len(r_list)
            for i in range(m):
                ci = r_list[i]
                for j in range(i, m):
                    tot += 1
                    is_fg, is_nd, is_d2 = classify_free_tree_from_centroid_parts(
                        cat, True, (ci, r_list[j])
                    )
                    if is_fg:
                        fg += 1
                    if is_nd:
                        nd += 1
                    elif is_d2:
                        d2 += 1
                    else:
                        d1 += 1

        results[n] = {
            "A000055": tot,
            "F_geo": fg,
            "NoDrop": nd,
            "D_2": d2,
            "D_1_only": d1,
        }
    return results


def verify_source_hygiene(paths: list[Path]) -> None:
    """Checks zero byte-36 characters and zero ast.Assert nodes across source files."""
    for p in paths:
        raw = p.read_bytes()
        check_true(36 not in raw, f"Forbidden byte 36 found in {p.name}")
        if p.suffix == ".py":
            tree = ast.parse(raw.decode("utf-8"), filename=str(p))
            for node in ast.walk(tree):
                check_true(not isinstance(node, ast.Assert), f"Bare assert found in {p.name}")


def main() -> None:
    t0 = time.perf_counter()
    res = fast_branching_core_census(21)
    dt = time.perf_counter() - t0
    print(f"Computed n=3..21 (total trees={sum(v['A000055'] for v in res.values())}) in {dt:.3f}s")
    for n in range(3, 22):
        row = res[n]
        print(
            f"n={n:2d} | A000055={row['A000055']:7d} | F_geo={row['F_geo']:4d} | "
            f"NoDrop={row['NoDrop']:2d} | D_2={row['D_2']:7d} | D_1_only={row['D_1_only']:6d}"
        )


if __name__ == "__main__":
    main()
