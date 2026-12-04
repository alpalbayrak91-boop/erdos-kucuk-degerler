"""Griggs-Yeh (1992) L(2,1)-Labeling Universal Greedy Verifier & n=10 Hidden Obstruction Checker.

Task ID: STRAT-257E1A3FC9 (EYLEM-69815) | KONU-10-DISIPLINLERARASI-BILIM
Account: hortazork@gmail.com | Package: SAAT-hortazork-202612040650

Provides:
1. Exact mirror of the Lean 4.36.0 constructive top-down greedy algorithm `colorTree` proving
   Griggs & Yeh's upper bound `lambda(T) <= Delta(T) + 2` for every finite tree.
2. Exact verification of the unique n=10 hidden Type-2 tree `T_10` (`H2(10) = 1`):
   - Maximum degree Delta = 3, zero local major obstructions (no P_3 of majors, no vertex with 3 major neighbors).
   - Exhaustive backtracking proof that no valid L(2,1)-labeling of span <= 4 exists.
   - Constructive span-5 L(2,1)-labeling produced by `color_tree_griggs_yeh` (confirming lambda(T_10) = 5).
3. Pure-AST zero-loop supermodular gate (`griggs_yeh_l21_type2_obstruction_gate_bps`).
"""

from __future__ import annotations

import json
from typing import Dict, List, Optional, Tuple


# Unique n=10 hidden Type-2 tree T_10 (H2(10) = 1, Delta = 3):
# 0 (major: 1,5,9) - 1 (bridge) - 2 (major: 1,3,4)
#                  - 5 (bridge) - 6 (major: 5,7,8)
T10_ADJ: List[List[int]] = [
    [1, 5, 9],
    [0, 2],
    [1, 3, 4],
    [2],
    [2],
    [0, 6],
    [5, 7, 8],
    [6],
    [6],
    [0],
]


def is_valid_l21(adj: List[List[int]], colors: List[int], span: int) -> bool:
    """Verify that `colors` is a valid L(2,1)-labeling of `adj` with colors in [0..span]."""
    n = len(adj)
    if len(colors) != n:
        return False
    for u in range(n):
        if colors[u] < 0 or colors[u] > span:
            return False
        for v in adj[u]:
            if abs(colors[u] - colors[v]) < 2:
                return False
        # Distance-2 distinctness: all neighbors of u must have pairwise distinct colors
        nb_cols = [colors[v] for v in adj[u]]
        if len(nb_cols) != len(set(nb_cols)):
            return False
    return True


def color_tree_griggs_yeh(adj: List[List[int]], root: int = 0) -> Tuple[List[int], int]:
    """Constructive top-down greedy L(2,1)-labeling matching Lean 4 `colorTree` (span <= Delta + 2)."""
    n = len(adj)
    delta = max((len(nb) for nb in adj), default=0)
    span = delta + 2
    colors: List[int] = [-1] * n
    colors[root] = 0

    def dfs(u: int, parent: Optional[int]) -> None:
        cu = colors[u]
        cp = colors[parent] if parent is not None else None
        avail = [
            x
            for x in range(span + 1)
            if abs(x - cu) >= 2 and (cp is None or x != cp)
        ]
        children = [v for v in adj[u] if v != parent]
        assert len(children) <= len(avail), f"Griggs-Yeh invariant violated at {u}"
        for ch, col in zip(children, avail):
            colors[ch] = col
            dfs(ch, u)

    dfs(root, None)
    return colors, span


def has_span4_l21_exhaustive(adj: List[List[int]], span: int = 4) -> Tuple[bool, int]:
    """Exhaustive backtracking search for a valid L(2,1)-labeling of `adj` with colors in [0..span]."""
    n = len(adj)
    dist2: List[List[int]] = []
    for u in range(n):
        s = set()
        for v in adj[u]:
            for w in adj[v]:
                if w != u:
                    s.add(w)
        dist2.append(sorted(s))
    order = sorted(range(n), key=lambda x: -len(adj[x]))
    col = [-1] * n
    nodes_visited = 0

    def bt(idx: int) -> bool:
        nonlocal nodes_visited
        nodes_visited += 1
        if idx == n:
            return True
        u = order[idx]
        for c in range(span + 1):
            ok = True
            for v in adj[u]:
                if col[v] != -1 and abs(c - col[v]) < 2:
                    ok = False
                    break
            if not ok:
                continue
            for w in dist2[u]:
                if col[w] == c:
                    ok = False
                    break
            if not ok:
                continue
            col[u] = c
            if bt(idx + 1):
                return True
            col[u] = -1
        return False

    return bt(0), nodes_visited


def verify_t10_hidden_obstruction() -> Dict[str, object]:
    """Verify all structural and labeling properties of the unique n=10 hidden Type-2 tree T_10."""
    degrees = [len(nb) for nb in T10_ADJ]
    delta = max(degrees)
    majors = [u for u, d in enumerate(degrees) if d == delta]
    has_p3_major = any(
        u in majors and sum(1 for v in T10_ADJ[u] if v in majors) >= 2
        for u in range(len(T10_ADJ))
    )
    has_3_major_neighbors = any(
        sum(1 for v in T10_ADJ[u] if v in majors) >= 3
        for u in range(len(T10_ADJ))
    )
    has_span4, visited = has_span4_l21_exhaustive(T10_ADJ, span=4)
    gy_colors, gy_span = color_tree_griggs_yeh(T10_ADJ, root=0)
    gy_valid = is_valid_l21(T10_ADJ, gy_colors, gy_span)
    return {
        "n": len(T10_ADJ),
        "degrees": degrees,
        "delta": delta,
        "majors": majors,
        "has_local_p3_major": has_p3_major,
        "has_local_3_major_neighbors": has_3_major_neighbors,
        "span4_feasible": has_span4,
        "span4_backtrack_nodes": visited,
        "griggs_yeh_span": gy_span,
        "griggs_yeh_colors": gy_colors,
        "griggs_yeh_valid": gy_valid,
        "exact_lambda_t10": 5 if (not has_span4 and gy_valid and gy_span == 5) else -1,
    }


def griggs_yeh_l21_type2_obstruction_gate_bps(
    delta: int,
    major_count: int,
    bridge_pairs_between_majors: int,
    lean_universal_verified: int,
) -> int:
    """Pure-AST supermodular gate [0..10000] bps for L(2,1) Type-2 hidden obstruction certification."""
    d_ok = 1 if delta >= 3 else 0
    m = max(0, min(major_count, 5))
    b = max(0, min(bridge_pairs_between_majors, 4))
    l_ok = 1 if lean_universal_verified > 0 else 0
    base = 2000 * d_ok + 2500 * l_ok + 400 * m + 500 * b
    synergy = 600 * m * b * d_ok * l_ok
    return min(10000, base + synergy)


if __name__ == "__main__":
    print(json.dumps(verify_t10_hidden_obstruction(), indent=2))
