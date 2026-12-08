#!/usr/bin/env python3
"""Erdos Problem #1032: Extended Backtrack Refutation Engine and n=15..16 (delta >= 4) 4-Critical Witnesses.

Standalone zero-dependency Python 3.10+ verification suite (zero ASCII-36 bytes, zero assert statements).
Mirrors `formal/Erdos1032BacktrackN15N16Delta4Soundness.lean` 1-to-1 and cross-verifies every witness,
backtrack search node count, edge-deletion 3-coloring matrix, negative control, and group-cover census
across three independent 3-coloring / criticality engines:
  1. Exact Lean `evalOrder3ColorNodes` (BT) and `evalOrder3ColorFCNodes` (Forward-Checking + Triangle S_3-anchor)
     trace mirror with bit-for-bit node-count parity.
  2. Independent bitmask dynamic-MRV + saturation-degree (DSATUR) solver.
  3. Independent non-recursive iterative AC-3 arc-consistency + explicit stack 3-CSP solver.
"""

from __future__ import annotations

import hashlib
import json
from collections import deque
from itertools import combinations
from typing import Dict, List, Optional, Sequence, Tuple

Edge = Tuple[int, int]

GALLAI_12_EDGES: List[Edge] = [
    (0, 5), (0, 6), (0, 8), (0, 9),
    (1, 2), (1, 3), (1, 7), (1, 10),
    (2, 4), (2, 5), (2, 9),
    (3, 4), (3, 7), (3, 11),
    (4, 8), (4, 9),
    (5, 8), (5, 11),
    (6, 7), (6, 10), (6, 11),
    (7, 9),
    (8, 10),
    (10, 11),
]

N15_N16_DELTA4_WITNESSES: Dict[str, Dict[str, object]] = {
    "g15TriFreeZ5": {
        "n": 15,
        "description": "n=15, m=30, 4-regular (4^15), triangle-free Z_5-tricirculant",
        "regime": "4-regular-triangle-free-Z5",
        "edges": [
            (0, 5), (0, 6), (0, 8), (0, 10), (1, 6), (1, 7), (1, 9), (1, 11),
            (2, 5), (2, 7), (2, 8), (2, 12), (3, 6), (3, 8), (3, 9), (3, 13),
            (4, 5), (4, 7), (4, 9), (4, 14), (5, 11), (6, 12), (7, 13), (8, 14),
            (9, 10), (10, 11), (10, 14), (11, 12), (12, 13), (13, 14),
        ],
        "anchor_edge": (12, 13),
        "order": [2, 7, 1, 6, 3, 8, 0, 5, 11, 4, 9, 10, 14],
        "expected_bt_nodes": 153,
        "expected_fc_nodes": 103,
        "triangle_anchor": None,
        "triangle_order": None,
        "expected_tri_fc_nodes": None,
    },
    "g15Reg4": {
        "n": 15,
        "description": "n=15, m=30, 4-regular (4^15), 5-triangle witness",
        "regime": "4-regular-5-triangles",
        "edges": [
            (0, 1), (0, 2), (0, 8), (0, 10), (1, 2), (1, 7), (1, 12), (2, 3),
            (2, 14), (3, 4), (3, 8), (3, 11), (4, 6), (4, 11), (4, 12), (5, 6),
            (5, 8), (5, 10), (5, 14), (6, 7), (6, 9), (7, 12), (7, 13), (8, 12),
            (9, 10), (9, 11), (9, 13), (10, 14), (11, 13), (13, 14),
        ],
        "anchor_edge": (9, 11),
        "order": [13, 3, 4, 6, 7, 12, 1, 2, 0, 8, 5, 10, 14],
        "expected_bt_nodes": 68,
        "expected_fc_nodes": 52,
        "triangle_anchor": (9, 11, 13),
        "triangle_order": [3, 4, 6, 7, 12, 1, 2, 0, 8, 5, 10, 14],
        "expected_tri_fc_nodes": 51,
    },
    "g15NonReg31": {
        "n": 15,
        "description": "n=15, m=31, strictly non-regular (4^13 5^2), delta=4, Delta=5",
        "regime": "non-regular-delta4-Delta5-m31",
        "edges": [
            (0, 3), (0, 7), (0, 10), (0, 14), (1, 2), (1, 5), (1, 6), (1, 7),
            (2, 3), (2, 10), (2, 12), (3, 8), (3, 13), (4, 5), (4, 9), (4, 11),
            (4, 12), (5, 10), (5, 13), (6, 7), (6, 8), (6, 9), (6, 12), (7, 14),
            (8, 11), (8, 12), (9, 11), (9, 14), (10, 12), (11, 13), (13, 14),
        ],
        "anchor_edge": (1, 6),
        "order": [7, 12, 8, 2, 10, 0, 3, 14, 5, 13, 4, 9, 11],
        "expected_bt_nodes": 37,
        "expected_fc_nodes": 29,
        "triangle_anchor": (1, 6, 7),
        "triangle_order": [12, 8, 2, 10, 0, 3, 14, 5, 13, 4, 9, 11],
        "expected_tri_fc_nodes": 28,
    },
    "g15NonReg32": {
        "n": 15,
        "description": "n=15, m=32, strictly non-regular (4^11 5^4), delta=4, Delta=5",
        "regime": "non-regular-delta4-Delta5-m32",
        "edges": [
            (0, 4), (0, 5), (0, 9), (0, 10), (1, 2), (1, 7), (1, 8), (1, 9),
            (2, 4), (2, 5), (2, 7), (2, 12), (3, 10), (3, 11), (3, 12), (3, 14),
            (4, 6), (4, 9), (5, 11), (5, 12), (6, 7), (6, 8), (6, 10), (6, 14),
            (7, 13), (8, 10), (8, 11), (8, 13), (9, 14), (11, 13), (11, 14), (12, 13),
        ],
        "anchor_edge": (3, 11),
        "order": [14, 6, 8, 10, 13, 7, 1, 2, 12, 5, 0, 4, 9],
        "expected_bt_nodes": 41,
        "expected_fc_nodes": 32,
        "triangle_anchor": (3, 11, 14),
        "triangle_order": [6, 8, 10, 13, 7, 1, 2, 12, 5, 0, 4, 9],
        "expected_tri_fc_nodes": 31,
    },
    "g16QuadZ4": {
        "n": 16,
        "description": "n=16, m=32, 4-regular (4^16), Z_4-quadricirculant (4 triangles)",
        "regime": "4-regular-Z4-quadricirculant",
        "edges": [
            (0, 2), (0, 5), (0, 9), (0, 15), (1, 3), (1, 6), (1, 10), (1, 12),
            (2, 7), (2, 11), (2, 13), (3, 4), (3, 8), (3, 14), (4, 6), (4, 14),
            (4, 15), (5, 7), (5, 12), (5, 15), (6, 12), (6, 13), (7, 13), (7, 14),
            (8, 9), (8, 11), (8, 15), (9, 10), (9, 12), (10, 11), (10, 13), (11, 14),
        ],
        "anchor_edge": (0, 5),
        "order": [15, 2, 7, 13, 4, 6, 12, 1, 3, 14, 8, 9, 10, 11],
        "expected_bt_nodes": 111,
        "expected_fc_nodes": 77,
        "triangle_anchor": (0, 5, 15),
        "triangle_order": [2, 7, 13, 4, 6, 12, 1, 3, 14, 8, 9, 10, 11],
        "expected_tri_fc_nodes": 76,
    },
    "g16Reg4Seed": {
        "n": 16,
        "description": "n=16, m=32, 4-regular (4^16), asymmetric 3-triangle witness",
        "regime": "4-regular-3-triangles",
        "edges": [
            (0, 3), (0, 4), (0, 9), (0, 13), (1, 3), (1, 5), (1, 6), (1, 7),
            (2, 8), (2, 10), (2, 12), (2, 15), (3, 8), (3, 12), (4, 10), (4, 11),
            (4, 14), (5, 7), (5, 13), (5, 14), (6, 9), (6, 11), (6, 13), (7, 8),
            (7, 9), (8, 14), (9, 12), (10, 11), (10, 12), (11, 15), (13, 15), (14, 15),
        ],
        "anchor_edge": (4, 10),
        "order": [11, 0, 2, 12, 3, 8, 9, 6, 1, 7, 5, 13, 14, 15],
        "expected_bt_nodes": 100,
        "expected_fc_nodes": 80,
        "triangle_anchor": (4, 10, 11),
        "triangle_order": [0, 2, 12, 3, 8, 9, 6, 1, 7, 5, 13, 14, 15],
        "expected_tri_fc_nodes": 79,
    },
    "g16NonReg33": {
        "n": 16,
        "description": "n=16, m=33, strictly non-regular (4^14 5^2), delta=4, Delta=5",
        "regime": "non-regular-delta4-Delta5-m33",
        "edges": [
            (0, 1), (0, 4), (0, 5), (0, 10), (1, 3), (1, 13), (1, 15), (2, 3),
            (2, 5), (2, 10), (2, 14), (3, 9), (3, 11), (4, 7), (4, 8), (4, 12),
            (4, 13), (5, 7), (5, 11), (6, 8), (6, 9), (6, 14), (6, 15), (7, 14),
            (7, 15), (8, 9), (8, 11), (9, 10), (9, 12), (10, 15), (11, 13), (12, 13), (12, 14),
        ],
        "anchor_edge": (0, 10),
        "order": [4, 9, 8, 6, 12, 13, 1, 15, 3, 11, 2, 5, 7, 14],
        "expected_bt_nodes": 117,
        "expected_fc_nodes": 87,
        "triangle_anchor": None,
        "triangle_order": None,
        "expected_tri_fc_nodes": None,
    },
    "g16NonReg34": {
        "n": 16,
        "description": "n=16, m=34, strictly non-regular (4^13 5^2 6^1), delta=4, Delta=6",
        "regime": "non-regular-delta4-Delta6-m34",
        "edges": [
            (0, 3), (0, 4), (0, 9), (0, 10), (1, 4), (1, 6), (1, 7), (1, 14),
            (2, 7), (2, 9), (2, 13), (2, 15), (3, 5), (3, 9), (3, 12), (4, 5),
            (4, 8), (5, 6), (5, 8), (6, 7), (6, 13), (7, 8), (7, 10), (7, 15),
            (8, 12), (9, 11), (9, 13), (10, 11), (10, 12), (11, 12), (11, 14),
            (11, 15), (13, 14), (14, 15),
        ],
        "anchor_edge": (2, 7),
        "order": [15, 9, 13, 11, 14, 1, 6, 10, 12, 0, 3, 4, 5, 8],
        "expected_bt_nodes": 35,
        "expected_fc_nodes": 27,
        "triangle_anchor": (2, 7, 15),
        "triangle_order": [9, 13, 11, 14, 1, 6, 10, 12, 0, 3, 4, 5, 8],
        "expected_tri_fc_nodes": 26,
    },
}


def normalize_edges(edges: Sequence[Edge]) -> List[Edge]:
    out = set()
    for u, v in edges:
        if u == v:
            continue
        a, b = (u, v) if u < v else (v, u)
        out.add((a, b))
    return sorted(out)


def wheel_graph(n: int) -> List[Edge]:
    rim = n - 1
    edges: List[Edge] = []
    for i in range(rim):
        edges.append((i, (i + 1) % rim))
        edges.append((i, rim))
    return normalize_edges(edges)


def circulant_graph(n: int, steps: Sequence[int]) -> List[Edge]:
    edges: List[Edge] = []
    for i in range(n):
        for s in steps:
            edges.append((i, (i + s) % n))
    return normalize_edges(edges)


def bicirculant_graph(k: int, steps_a: Sequence[int], steps_b: Sequence[int], cross_shifts: Sequence[int]) -> List[Edge]:
    edges: List[Edge] = []
    for i in range(k):
        for s in steps_a:
            edges.append((i, (i + s) % k))
        for s in steps_b:
            edges.append((k + i, k + (i + s) % k))
        for s in cross_shifts:
            edges.append((i, k + (i + s) % k))
    return normalize_edges(edges)


def hajos_join(n1: int, e1: Sequence[Edge], n2: int, e2: Sequence[Edge]) -> Tuple[int, List[Edge]]:
    ne1 = normalize_edges(e1)
    ne2 = normalize_edges(e2)
    u1, v1 = ne1[0]
    u2, v2 = ne2[0]
    edges = list(ne1[1:])
    mp: Dict[int, int] = {}
    nxt = n1
    for x in range(n2):
        if x == u2:
            mp[x] = u1
        else:
            mp[x] = nxt
            nxt += 1
    for u, v in ne2[1:]:
        edges.append((mp[u], mp[v]))
    edges.append((v1, mp[v2]))
    return n1 + n2 - 1, normalize_edges(edges)


def to_graph6(n: int, edges: Sequence[Edge]) -> str:
    mat = [[0] * n for _ in range(n)]
    for u, v in edges:
        mat[u][v] = 1
        mat[v][u] = 1
    bits: List[int] = []
    for j in range(1, n):
        for i in range(j):
            bits.append(mat[i][j])
    pad = (6 - (len(bits) % 6)) % 6
    bits.extend([0] * pad)
    chars = [chr(n + 63)]
    for idx in range(0, len(bits), 6):
        val = 0
        for b in bits[idx : idx + 6]:
            val = (val << 1) | b
        chars.append(chr(val + 63))
    return "".join(chars)


def build_nbrs(n: int, edges: Sequence[Edge]) -> List[List[int]]:
    nbrs: List[List[int]] = [[] for _ in range(n)]
    for u, v in normalize_edges(edges):
        nbrs[u].append(v)
        nbrs[v].append(u)
    for i in range(n):
        nbrs[i].sort()
    return nbrs


def is_connected(n: int, edges: Sequence[Edge]) -> bool:
    if n <= 1:
        return True
    nbrs = build_nbrs(n, edges)
    seen = {0}
    q = deque([0])
    for _ in range(n + 1):
        if not q:
            break
        u = q.popleft()
        for w in nbrs[u]:
            if w not in seen:
                seen.add(w)
                q.append(w)
    return len(seen) == n


# ---------------------------------------------------------------------------
# Engine 1: Exact 1-to-1 Mirror of Lean 4 `evalOrder3ColorNodes` & `evalOrder3ColorFCNodes`
# ---------------------------------------------------------------------------

def lookup_assigned(u: int, assigned: Sequence[Tuple[int, int]]) -> int:
    for pv, pc in assigned:
        if pv == u:
            return pc
    return 99


def is_color_compat(nbrs: Sequence[Sequence[int]], v: int, col: int, assigned: Sequence[Tuple[int, int]]) -> bool:
    for u in nbrs[v]:
        if lookup_assigned(u, assigned) == col:
            return False
    return True


def has_avail_color(nbrs: Sequence[Sequence[int]], u: int, assigned: Sequence[Tuple[int, int]]) -> bool:
    for c in (0, 1, 2):
        if is_color_compat(nbrs, u, c, assigned):
            return True
    return False


def eval_order_3color_nodes(
    nbrs: Sequence[Sequence[int]],
    order: Sequence[int],
    assigned: Sequence[Tuple[int, int]],
) -> Tuple[bool, int]:
    if not order:
        return True, 1
    v = order[0]
    vs = order[1:]
    nodes = 1
    for col in (0, 1, 2):
        if is_color_compat(nbrs, v, col, assigned):
            sat, sub_nodes = eval_order_3color_nodes(nbrs, vs, [(v, col)] + list(assigned))
            nodes += sub_nodes
            if sat:
                return True, nodes
    return False, nodes


def eval_order_3color_fc_nodes(
    nbrs: Sequence[Sequence[int]],
    order: Sequence[int],
    assigned: Sequence[Tuple[int, int]],
) -> Tuple[bool, int]:
    if not order:
        return True, 1
    v = order[0]
    vs = order[1:]
    v_nbr_set = set(nbrs[v])
    nodes = 1
    for col in (0, 1, 2):
        if is_color_compat(nbrs, v, col, assigned):
            next_assigned = [(v, col)] + list(assigned)
            fc_ok = True
            for u in vs:
                if u in v_nbr_set and not has_avail_color(nbrs, u, next_assigned):
                    fc_ok = False
                    break
            if fc_ok:
                sat, sub_nodes = eval_order_3color_fc_nodes(nbrs, vs, next_assigned)
                nodes += sub_nodes
                if sat:
                    return True, nodes
    return False, nodes


def greedy_backtrack_order(n: int, edges: Sequence[Edge], fixed: Sequence[int]) -> List[int]:
    nbrs = [set(nb) for nb in build_nbrs(n, edges)]
    placed = set(fixed)
    order: List[int] = []
    for _ in range(n - len(placed)):
        best = max(
            (v for v in range(n) if v not in placed),
            key=lambda v: (
                sum(1 for u in placed if u in nbrs[v]),
                sum(
                    1
                    for u in placed
                    for w in placed
                    if u < w and u in nbrs[v] and w in nbrs[v] and w in nbrs[u]
                ),
                len(nbrs[v]),
                -v,
            ),
        )
        order.append(best)
        placed.add(best)
    return order


# ---------------------------------------------------------------------------
# Engine 2: Independent Bitmask Forward-Checking DSATUR 3-Coloring Solver
# ---------------------------------------------------------------------------

def dsatur_bitmask_3color(n: int, edges: Sequence[Edge]) -> Optional[List[int]]:
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    colors = [-1] * n
    avail = [7] * n

    def dfs(colored_count: int) -> bool:
        if colored_count == n:
            return True
        best_v = -1
        best_cnt = 4
        best_deg = -1
        for v in range(n):
            if colors[v] == -1:
                m = avail[v]
                if m == 0:
                    return False
                cnt = m.bit_count()
                deg = adj[v].bit_count()
                if cnt < best_cnt or (cnt == best_cnt and deg > best_deg):
                    best_cnt = cnt
                    best_deg = deg
                    best_v = v
                    if cnt == 1:
                        break
        mask = avail[best_v]
        max_col = 1 if colored_count == 0 else 3
        for c in range(max_col):
            bit = 1 << c
            if mask & bit:
                colors[best_v] = c
                changed: List[int] = []
                ok = True
                nb = adj[best_v]
                for u in range(n):
                    if (nb >> u) & 1 and colors[u] == -1 and (avail[u] & bit):
                        avail[u] &= ~bit
                        changed.append(u)
                        if avail[u] == 0:
                            ok = False
                            break
                if ok and dfs(colored_count + 1):
                    return True
                for u in changed:
                    avail[u] |= bit
                colors[best_v] = -1
        return False

    if dfs(0):
        for u, v in edges:
            if colors[u] < 0 or colors[u] >= 3 or colors[v] < 0 or colors[v] >= 3 or colors[u] == colors[v]:
                raise ValueError("Invalid 3-coloring produced by DSATUR engine")
        return colors
    return None


# ---------------------------------------------------------------------------
# Engine 3: Independent Iterative AC-3 Arc-Consistency + Explicit Stack 3-CSP Solver
# ---------------------------------------------------------------------------

def ac3_propagate(nbrs: Sequence[Sequence[int]], doms: List[int], seed_queue: Sequence[Tuple[int, int]]) -> bool:
    q = deque(seed_queue)
    max_steps = (len(doms) + 1) * (len(doms) + 1) * 16
    for _ in range(max_steps):
        if not q:
            return True
        xi, xj = q.popleft()
        dj = doms[xj]
        if dj == 0:
            return False
        # In != constraint over {0,1,2}, value c in doms[xi] has support in doms[xj]
        # iff doms[xj] contains at least one color != c (i.e. dj != (1 << c)).
        if dj in (1, 2, 4) and (doms[xi] & dj):
            doms[xi] &= ~dj
            if doms[xi] == 0:
                return False
            for xk in nbrs[xi]:
                if xk != xj:
                    q.append((xk, xi))
    raise RuntimeError("AC-3 step bound exceeded")


def ac3_iterative_3color(n: int, edges: Sequence[Edge]) -> Optional[List[int]]:
    if n == 0:
        return []
    norm = normalize_edges(edges)
    nbrs = build_nbrs(n, norm)
    init_doms = [7] * n
    if norm:
        u0, v0 = norm[0]
        init_doms[u0] = 1  # color 0
        init_doms[v0] = 2  # color 1
    else:
        init_doms[0] = 1
    init_arcs = [(u, v) for u in range(n) for v in nbrs[u]]
    if not ac3_propagate(nbrs, init_doms, init_arcs):
        return None

    stack: List[List[int]] = [init_doms]
    max_pops = 1 << 20
    for _ in range(max_pops):
        if not stack:
            return None
        doms = stack.pop()
        branch_v = -1
        best_cnt = 4
        for v in range(n):
            cnt = doms[v].bit_count()
            if cnt == 0:
                branch_v = -2
                break
            if cnt > 1 and cnt < best_cnt:
                best_cnt = cnt
                branch_v = v
        if branch_v == -2:
            continue
        if branch_v == -1:
            sol = [(doms[v].bit_length() - 1) for v in range(n)]
            for u, v in norm:
                if sol[u] == sol[v]:
                    raise ValueError("AC-3 solver produced improper coloring")
            return sol
        for c in (2, 1, 0):
            bit = 1 << c
            if doms[branch_v] & bit:
                child = list(doms)
                child[branch_v] = bit
                arcs = [(u, branch_v) for u in nbrs[branch_v]]
                if ac3_propagate(nbrs, child, arcs):
                    stack.append(child)
    raise RuntimeError("AC-3 stack bound exceeded")


def verify_4_colorable_explicit(n: int, edges: Sequence[Edge]) -> Optional[List[int]]:
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    colors = [-1] * n

    def bt(v: int) -> bool:
        if v == n:
            return True
        used = 0
        for u in range(v):
            if (adj[v] >> u) & 1:
                used |= 1 << colors[u]
        for c in range(4):
            if not ((used >> c) & 1):
                colors[v] = c
                if bt(v + 1):
                    return True
                colors[v] = -1
        return False

    return list(colors) if bt(0) else None


def compute_invariants(n: int, edges: Sequence[Edge]) -> Dict[str, object]:
    norm = normalize_edges(edges)
    nbrs = build_nbrs(n, norm)
    adj_sets = [set(nb) for nb in nbrs]
    degs = sorted(len(nb) for nb in nbrs)
    tris = sum(
        1
        for a, b, c in combinations(range(n), 3)
        if b in adj_sets[a] and c in adj_sets[a] and c in adj_sets[b]
    )
    c4 = 0
    for a in range(n):
        for b in range(a + 1, n):
            common = len(adj_sets[a] & adj_sets[b])
            c4 += common * (common - 1) // 2
    c4 //= 2
    # 3-round Weisfeiler-Lehman canonical color refinement digest
    labels = [str(len(nbrs[v])) for v in range(n)]
    for _ in range(3):
        nxt: List[str] = []
        for v in range(n):
            sig = labels[v] + ":" + ",".join(sorted(labels[u] for u in nbrs[v]))
            nxt.append(hashlib.sha256(sig.encode("utf-8")).hexdigest()[:16])
        labels = nxt
    wl3_digest = hashlib.sha256("|".join(sorted(labels)).encode("utf-8")).hexdigest()[:16]
    return {
        "n": n,
        "m": len(norm),
        "min_deg": degs[0] if degs else 0,
        "max_deg": degs[-1] if degs else 0,
        "is_regular": (degs[0] == degs[-1]) if degs else True,
        "degree_sequence": degs,
        "triangles": tris,
        "four_cycles": c4,
        "wl3_digest": wl3_digest,
        "graph6": to_graph6(n, norm),
    }


def verify_4_critical_triple_engine(n: int, edges: Sequence[Edge]) -> Dict[str, object]:
    norm = normalize_edges(edges)
    inv = compute_invariants(n, norm)
    conn = is_connected(n, norm)
    c3_dsatur = dsatur_bitmask_3color(n, norm)
    c3_ac3 = ac3_iterative_3color(n, norm)
    if (c3_dsatur is None) != (c3_ac3 is None):
        raise ValueError("Engine mismatch between DSATUR and AC-3 on base graph")

    nbrs = build_nbrs(n, norm)
    is_3col = c3_dsatur is not None
    if norm:
        u0, v0 = norm[0]
        ord0 = greedy_backtrack_order(n, norm, (u0, v0))
        bt_sat, bt_nodes = eval_order_3color_nodes(nbrs, ord0, [(v0, 1), (u0, 0)])
        fc_sat, fc_nodes = eval_order_3color_fc_nodes(nbrs, ord0, [(v0, 1), (u0, 0)])
        if bt_sat != is_3col or fc_sat != is_3col:
            raise ValueError("Engine mismatch between Lean backtrack mirror and DSATUR/AC-3")
        if not is_3col and fc_nodes > bt_nodes:
            raise ValueError("Violated universal FC node-dominance theorem")
    else:
        bt_nodes, fc_nodes = 1, 1

    c4_witness = verify_4_colorable_explicit(n, norm) if not is_3col else None
    crit_edges = 0
    for idx in range(len(norm)):
        sub = norm[:idx] + norm[idx + 1 :]
        s_ds = dsatur_bitmask_3color(n, sub)
        s_ac = ac3_iterative_3color(n, sub)
        if (s_ds is None) != (s_ac is None):
            raise ValueError("Engine mismatch between DSATUR and AC-3 on edge deletion")
        if s_ds is not None:
            crit_edges += 1

    crit_verts = 0
    for v in range(n):
        sub_v = [e for e in norm if e[0] != v and e[1] != v]
        if dsatur_bitmask_3color(n, sub_v) is not None:
            crit_verts += 1

    is_4crit = (
        conn
        and (not is_3col)
        and (c4_witness is not None)
        and (crit_edges == len(norm))
        and (crit_verts == n)
        and (inv["min_deg"] >= 3)
    )
    return {
        **inv,
        "connected": conn,
        "is_3_colorable": is_3col,
        "is_4_colorable": (c4_witness is not None) if not is_3col else True,
        "critical_edges": crit_edges,
        "critical_vertices": crit_verts,
        "default_bt_nodes": bt_nodes,
        "default_fc_nodes": fc_nodes,
        "is_4_critical": is_4crit,
    }


def verify_lean_backtrack_spec(name: str, spec: Dict[str, object]) -> Dict[str, object]:
    n = int(spec["n"])
    edges = normalize_edges(spec["edges"])  # type: ignore[arg-type]
    nbrs = build_nbrs(n, edges)
    eu, ev = spec["anchor_edge"]  # type: ignore[misc]
    order = list(spec["order"])  # type: ignore[arg-type]
    if (eu, ev) not in edges:
        raise ValueError(f"{name}: anchor_edge {(eu, ev)} not in normalized edges")
    if sorted(order + [eu, ev]) != list(range(n)):
        raise ValueError(f"{name}: order + anchor_edge is not a permutation of 0..{n-1}")

    sat_bt, nodes_bt = eval_order_3color_nodes(nbrs, order, [(ev, 1), (eu, 0)])
    sat_fc, nodes_fc = eval_order_3color_fc_nodes(nbrs, order, [(ev, 1), (eu, 0)])
    if sat_bt or sat_fc:
        raise ValueError(f"{name}: backtrack failed to refute 3-coloring")
    if nodes_bt != spec["expected_bt_nodes"]:
        raise ValueError(f"{name}: BT node mismatch {nodes_bt} != {spec['expected_bt_nodes']}")
    if nodes_fc != spec["expected_fc_nodes"]:
        raise ValueError(f"{name}: FC node mismatch {nodes_fc} != {spec['expected_fc_nodes']}")
    if nodes_fc > nodes_bt:
        raise ValueError(f"{name}: FC nodes exceeded BT nodes")

    tri_nodes_fc: Optional[int] = None
    if spec["triangle_anchor"] is not None:
        tu, tv, tw = spec["triangle_anchor"]  # type: ignore[misc]
        t_ord = list(spec["triangle_order"])  # type: ignore[arg-type]
        if (tu, tv) not in edges or (tu, tw) not in edges or (tv, tw) not in edges:
            raise ValueError(f"{name}: invalid triangle anchor {(tu, tv, tw)}")
        sat_t, tri_nodes_fc = eval_order_3color_fc_nodes(nbrs, t_ord, [(tw, 2), (tv, 1), (tu, 0)])
        if sat_t:
            raise ValueError(f"{name}: triangle FC failed to refute 3-coloring")
        if tri_nodes_fc != spec["expected_tri_fc_nodes"]:
            raise ValueError(f"{name}: triangle FC node mismatch {tri_nodes_fc} != {spec['expected_tri_fc_nodes']}")

    triple = verify_4_critical_triple_engine(n, edges)
    if not triple["is_4_critical"] or int(triple["min_deg"]) < 4:
        raise ValueError(f"{name}: failed triple-engine delta>=4 4-criticality verification")

    return {
        "name": name,
        "description": spec["description"],
        "regime": spec["regime"],
        "bt_nodes": nodes_bt,
        "fc_nodes": nodes_fc,
        "tri_fc_nodes": tri_nodes_fc,
        "node_reduction_pct": round(100.0 * (nodes_bt - nodes_fc) / nodes_bt, 2),
        "stats": triple,
    }


def build_orders_n4_to_n16_primary() -> Dict[int, Tuple[str, List[Edge]]]:
    k4 = normalize_edges(list(combinations(range(4), 2)))
    w6 = wheel_graph(6)
    moser = normalize_edges([
        (0, 1), (0, 2), (1, 2), (1, 3), (2, 3),
        (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6),
    ])
    w8 = wheel_graph(8)
    _, hajos9 = hajos_join(4, k4, 6, w6)
    w10 = wheel_graph(10)
    grotzsch = normalize_edges(
        [(i, (i + 1) % 5) for i in range(5)]
        + [(i, 5 + ((i + 1) % 5)) for i in range(5)]
        + [(i, 5 + ((i - 1) % 5)) for i in range(5)]
        + [(5 + i, 10) for i in range(5)]
    )
    return {
        4: ("K4", k4),
        6: ("W6 (C5 + K1)", w6),
        7: ("Moser spindle", moser),
        8: ("W8 (C7 + K1)", w8),
        9: ("Hajos(K4, W6)", hajos9),
        10: ("W10 (C9 + K1)", w10),
        11: ("Grotzsch graph", grotzsch),
        12: ("Gallai (1963) 4-regular 4-critical graph", normalize_edges(GALLAI_12_EDGES)),
        13: ("Circulant C13(1,5) [HOG 21065]", circulant_graph(13, (1, 5))),
        14: ("Bicirculant B14((1,), (2,), (0,3))", bicirculant_graph(7, (1,), (2,), (0, 3))),
        15: ("Z5-tricirculant g15TriFreeZ5 (triangle-free, 4-regular)", normalize_edges(N15_N16_DELTA4_WITNESSES["g15TriFreeZ5"]["edges"])),  # type: ignore[arg-type]
        16: ("Z4-quadricirculant g16QuadZ4 (4-regular)", normalize_edges(N15_N16_DELTA4_WITNESSES["g16QuadZ4"]["edges"])),  # type: ignore[arg-type]
    }


def build_negative_controls() -> List[Tuple[str, int, List[Edge], Edge]]:
    comp_c7 = normalize_edges(
        [(u, v) for u, v in combinations(range(7), 2) if (v - u) % 7 not in (1, 6)]
    )
    chvatal = normalize_edges([
        (0, 1), (0, 4), (0, 6), (0, 9),
        (1, 2), (1, 5), (1, 7),
        (2, 3), (2, 6), (2, 8),
        (3, 4), (3, 7), (3, 9),
        (4, 5), (4, 8),
        (5, 10), (5, 11),
        (6, 10), (6, 11),
        (7, 8), (7, 11),
        (8, 10),
        (9, 10), (9, 11),
    ])
    g15_neg = normalize_edges([
        (0, 5), (0, 6), (0, 7), (0, 10), (1, 6), (1, 7), (1, 8), (1, 11),
        (2, 7), (2, 8), (2, 9), (2, 12), (3, 5), (3, 8), (3, 9), (3, 13),
        (4, 5), (4, 6), (4, 9), (4, 14), (5, 10), (6, 11), (7, 12), (8, 13),
        (9, 14), (10, 11), (10, 14), (11, 12), (12, 13), (13, 14),
    ])
    g16_neg = circulant_graph(16, (1, 2))
    return [
        ("Complement(C7)", 7, comp_c7, (0, 3)),
        ("Chvatal graph (n=12, 4-regular)", 12, chvatal, (2, 3)),
        ("g15NegReg4 (n=15, 4-regular Z5-tricirculant)", 15, g15_neg, (0, 5)),
        ("g16NegCirc12 (n=16, 4-regular C16(1,2))", 16, g16_neg, (0, 2)),
    ]


def exhaustive_circulant_census(orders: Sequence[int] = (12, 13, 14, 15, 16), min_deg: int = 4) -> Dict[int, Dict[str, int]]:
    summary: Dict[int, Dict[str, int]] = {}
    for n in orders:
        half = n // 2
        all_steps = list(range(1, half + 1))
        tested = 0
        crit = 0
        wl_classes = set()
        for r in range(1, len(all_steps) + 1):
            for comb in combinations(all_steps, r):
                es = circulant_graph(n, comb)
                nbrs = build_nbrs(n, es)
                if min(len(nb) for nb in nbrs) < min_deg:
                    continue
                tested += 1
                if dsatur_bitmask_3color(n, es) is None:
                    all_del_ok = True
                    for idx in range(len(es)):
                        if dsatur_bitmask_3color(n, es[:idx] + es[idx + 1 :]) is None:
                            all_del_ok = False
                            break
                    if all_del_ok and is_connected(n, es):
                        crit += 1
                        wl_classes.add(compute_invariants(n, es)["wl3_digest"])
        summary[n] = {
            "tested_delta_ge_4": tested,
            "four_critical_jump_sets": crit,
            "four_critical_isomorphism_classes": len(wl_classes),
        }
    return summary


def exhaustive_bicirculant_n16_census() -> Dict[str, int]:
    """Exhaustively checks all 60,848 generalized 2x8 bicirculants on n=16 with delta >= 4."""
    total_d4 = 0
    after_k4_twin = 0
    non_3col = 0
    crit_d4 = 0

    def bitmask_3col_16(adj: List[int]) -> bool:
        u0 = 0
        v0 = (adj[0] & -adj[0]).bit_length() - 1
        t = adj[u0] & adj[v0]
        if t:
            w0 = (t & -t).bit_length() - 1
            init_col = (1 << u0) | (1 << v0) | (1 << w0)
            c0, c1, c2 = 1 << u0, 1 << v0, 1 << w0
        else:
            init_col = (1 << u0) | (1 << v0)
            c0, c1, c2 = 1 << u0, 1 << v0, 0

        def dfs(col: int, a0: int, a1: int, a2: int) -> bool:
            if col == 0xFFFF:
                return True
            rem = 0xFFFF ^ col
            bv, ba, bm = -1, 4, 0
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                av = adj[v]
                m = (0 if (av & a0) else 1) | (0 if (av & a1) else 2) | (0 if (av & a2) else 4)
                if m == 0:
                    return False
                cnt = m.bit_count()
                if cnt < ba:
                    ba, bv, bm = cnt, v, m
                    if cnt == 1:
                        break
            bit = 1 << bv
            if (bm & 1) and dfs(col | bit, a0 | bit, a1, a2):
                return True
            if (bm & 2) and dfs(col | bit, a0, a1 | bit, a2):
                return True
            if (bm & 4) and dfs(col | bit, a0, a1, a2 | bit):
                return True
            return False

        return dfs(init_col, c0, c1, c2)

    # Precompute internal masks on 8 vertices for sa, sb in 0..15
    in_a = [[0] * 16 for _ in range(16)]
    in_b = [[0] * 16 for _ in range(16)]
    deg_in = [0] * 16
    for s_mask in range(16):
        deg_in[s_mask] = (
            (2 if (s_mask & 1) else 0)
            + (2 if (s_mask & 2) else 0)
            + (2 if (s_mask & 4) else 0)
            + (1 if (s_mask & 8) else 0)
        )
        for i in range(8):
            for step in range(1, 5):
                if s_mask & (1 << (step - 1)):
                    j = (i + step) % 8
                    in_a[s_mask][i] |= 1 << j
                    in_a[s_mask][j] |= 1 << i
                    in_b[s_mask][8 + i] |= 1 << (8 + j)
                    in_b[s_mask][8 + j] |= 1 << (8 + i)

    cross_a = [[0] * 8 for _ in range(256)]
    cross_b = [[0] * 8 for _ in range(256)]
    for sc in range(256):
        for i in range(8):
            for s in range(8):
                if sc & (1 << s):
                    j = (i + s) % 8
                    cross_a[sc][i] |= 1 << (8 + j)
                    cross_b[sc][j] |= 1 << i

    for sa in range(16):
        dai = deg_in[sa]
        row_a = in_a[sa]
        for sb in range(16):
            dbi = deg_in[sb]
            row_b = in_b[sb]
            need_c = 4 - (dai if dai < dbi else dbi)
            for sc in range(256):
                if sc.bit_count() < need_c:
                    continue
                total_d4 += 1
                ca = cross_a[sc]
                cb = cross_b[sc]
                adj = [
                    row_a[i] | ca[i] if i < 8 else row_b[i] | cb[i - 8]
                    for i in range(16)
                ]
                # Symmetry: check K4 and non-adjacent twin on orbit representatives u=0 and u=8!
                bad = False
                for u in (0, 8):
                    nu = adj[u]
                    t1 = nu
                    while t1 and not bad:
                        l1 = t1 & -t1
                        v = l1.bit_length() - 1
                        t1 ^= l1
                        t2 = nu & adj[v] & ~((1 << (v + 1)) - 1)
                        while t2:
                            l2 = t2 & -t2
                            w = l2.bit_length() - 1
                            t2 ^= l2
                            if nu & adj[v] & adj[w] & ~((1 << (w + 1)) - 1):
                                bad = True
                                break
                    if bad:
                        break
                    for v in range(16):
                        if v != u and not ((nu >> v) & 1) and (nu & ~adj[v]) == 0:
                            bad = True
                            break
                    if bad:
                        break
                if bad:
                    continue
                # Connectivity BFS
                vis = 1
                q = 1
                while q:
                    lsb = q & -q
                    u = lsb.bit_length() - 1
                    q ^= lsb
                    nxt = adj[u] & ~vis
                    vis |= nxt
                    q |= nxt
                if vis != 0xFFFF:
                    continue
                after_k4_twin += 1
                if bitmask_3col_16(adj):
                    continue
                non_3col += 1
                # Because Z_8 acts transitively on A (0..7) and B (8..15), every edge lies in the Z_8-orbit
                # of an edge incident to u=0 or u=8!
                is_crit = True
                for u in (0, 8):
                    nu = adj[u]
                    while nu:
                        lsb = nu & -nu
                        v = lsb.bit_length() - 1
                        nu ^= lsb
                        if u == 8 and v < 8:
                            continue  # already tested from u=0 orbit
                        adj[u] ^= 1 << v
                        adj[v] ^= 1 << u
                        ok = bitmask_3col_16(adj)
                        adj[u] ^= 1 << v
                        adj[v] ^= 1 << u
                        if not ok:
                            is_crit = False
                            break
                    if not is_crit:
                        break
                if is_crit:
                    crit_d4 += 1
    return {
        "total_delta_ge_4": total_d4,
        "after_k4_twin_connected": after_k4_twin,
        "non_3_colorable": non_3col,
        "four_critical": crit_d4,
    }


def run_verification_suite(include_bicirculant_n16: bool = True) -> Dict[str, object]:
    # 1. Verify primary n=4..16 sequence witnesses
    primary = build_orders_n4_to_n16_primary()
    seq_lower_bounds: List[int] = []
    primary_report: Dict[str, object] = {}
    for n in range(4, 17):
        if n == 5:
            found5 = 0
            all_e5 = list(combinations(range(5), 2))
            for mask in range(1 << len(all_e5)):
                es = [all_e5[i] for i in range(len(all_e5)) if (mask >> i) & 1]
                nbrs5 = build_nbrs(5, es)
                if min(len(nb) for nb in nbrs5) < 3:
                    continue
                if verify_4_critical_triple_engine(5, es)["is_4_critical"]:
                    found5 += 1
            if found5 != 0:
                raise ValueError("Expected zero 4-critical graphs on n=5")
            seq_lower_bounds.append(0)
            primary_report["5"] = {"name": "NONE (exhaustive n=5 proof)", "min_deg": 0}
            continue
        w_name, w_edges = primary[n]
        res = verify_4_critical_triple_engine(n, w_edges)
        if not res["is_4_critical"]:
            raise ValueError(f"Primary witness failed 4-criticality at n={n}: {w_name}")
        seq_lower_bounds.append(int(res["min_deg"]))
        primary_report[str(n)] = {"name": w_name, "min_deg": res["min_deg"], "stats": res}

    expected_seq = [3, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4]
    if seq_lower_bounds != expected_seq:
        raise ValueError(f"Sequence mismatch: {seq_lower_bounds} != {expected_seq}")

    # 2. Verify all 8 n=15..16 delta>=4 witnesses + Lean 1-to-1 node trace parity + pairwise non-isomorphism
    extended_results: Dict[str, Dict[str, object]] = {}
    fingerprints_by_n: Dict[int, set] = {15: set(), 16: set()}
    for name, spec in N15_N16_DELTA4_WITNESSES.items():
        ver = verify_lean_backtrack_spec(name, spec)
        extended_results[name] = ver
        st = ver["stats"]  # type: ignore[assignment]
        n_val = int(st["n"])  # type: ignore[index]
        fp = (
            st["m"],  # type: ignore[index]
            tuple(st["degree_sequence"]),  # type: ignore[index]
            st["triangles"],  # type: ignore[index]
            st["four_cycles"],  # type: ignore[index]
            st["wl3_digest"],  # type: ignore[index]
        )
        if fp in fingerprints_by_n[n_val]:
            raise ValueError(f"Duplicate isomorphism fingerprint at n={n_val} for {name}")
        fingerprints_by_n[n_val].add(fp)

    # 3. Verify negative controls
    neg_report: List[Dict[str, object]] = []
    for name, n_neg, es_neg, bad_edge in build_negative_controls():
        res_neg = verify_4_critical_triple_engine(n_neg, es_neg)
        if res_neg["is_3_colorable"]:
            raise ValueError(f"Negative control {name} unexpectedly 3-colorable")
        if res_neg["is_4_critical"]:
            raise ValueError(f"Negative control {name} unexpectedly 4-critical")
        sub_bad = [e for e in es_neg if e != bad_edge]
        if dsatur_bitmask_3color(n_neg, sub_bad) is not None:
            raise ValueError(f"Negative control {name} edge {bad_edge} deletion unexpectedly 3-colorable")
        neg_report.append({"name": name, "noncritical_witness_edge": bad_edge, "stats": res_neg})

    # 4. Group-cover censuses
    circ_census = exhaustive_circulant_census((12, 13, 14, 15, 16), 4)
    if circ_census[13]["four_critical_jump_sets"] != 3 or circ_census[13]["four_critical_isomorphism_classes"] != 1:
        raise ValueError(f"Expected 3 jump sets / 1 isomorphism class C13(1,5) at n=13, got {circ_census[13]}")
    for n_zero in (12, 14, 15, 16):
        if circ_census[n_zero]["four_critical_jump_sets"] != 0:
            raise ValueError(f"Expected 0 delta>=4 4-critical circulants at n={n_zero}")

    bic16 = exhaustive_bicirculant_n16_census() if include_bicirculant_n16 else None
    if bic16 is not None and (bic16["total_delta_ge_4"] != 60848 or bic16["four_critical"] != 0):
        raise ValueError(f"Unexpected bicirculant n=16 census result: {bic16}")

    return {
        "sequence_n4_to_n16_lower_bounds": seq_lower_bounds,
        "exact_n4_to_n14": seq_lower_bounds[:11],
        "primary_witnesses_n4_to_n16": primary_report,
        "n15_n16_delta4_witnesses": extended_results,
        "pairwise_distinct_n15_classes": len(fingerprints_by_n[15]),
        "pairwise_distinct_n16_classes": len(fingerprints_by_n[16]),
        "negative_controls": neg_report,
        "circulant_census_n12_to_n16": circ_census,
        "bicirculant_2x8_n16_census": bic16,
        "status": "PASS",
    }


if __name__ == "__main__":
    print(json.dumps(run_verification_suite(include_bicirculant_n16=True), indent=2))
