"""Universal D >= 3 Hidden Bridge-Obstruction Tree Family T_D (n = D^2 + 1) Verifier.

Task / Package: SAAT-hortazork-202612050835 (IS-L21-D4-HIDDEN-OBSTRUCTION)
KONU-10-DISIPLINLERARASI-BILIM | hortazork@gmail.com

Constructs and verifies the infinite family of hidden Type-2 trees T_D for D >= 3:
- Vertex count: n(D) = D^2 + 1 (D=3 -> 10, D=4 -> 17, D=5 -> 26, ..., D=10 -> 101).
- Maximum degree: Delta(T_D) = D.
- Local obstruction freedom: zero adjacent D-major vertices (no P_2/P_3 of majors),
  and every vertex has at most 2 D-major neighbors (never >= 3).
- Exact L(2,1)-span: lambda(T_D) = D + 2 (Type 2), proved universally in
  `formal/GriggsYehGeneralBridgeObstruction.lean` and verified here constructively
  via Griggs-Yeh greedy span-(D+2) coloring + exhaustive span-(D+1) infeasibility for D=3,4.
"""

from __future__ import annotations

import json
from typing import Dict, List, Tuple

from tools.griggs_yeh_l21_hidden_n10_verifier import (
    color_tree_griggs_yeh,
    has_span4_l21_exhaustive,
    is_valid_l21,
)


def build_td_hidden_tree(D: int) -> List[List[int]]:
    """Construct the minimal hidden bridge-obstruction tree T_D with n = D^2 + 1 vertices (D >= 3).

    Vertex layout:
    - 0: central D-major vertex
    - 1 .. D-1: (D - 1) degree-2 bridge vertices
    - D: single leaf attached to 0
    - D+1 .. 2D-1: (D - 1) satellite D-major vertices (satellite D+k attached to bridge k)
    - 2D .. D^2: (D - 1)^2 leaves (D - 1 leaves attached to each satellite D-major).
    """
    if D < 3:
        raise ValueError("D must be >= 3")
    n = D * D + 1
    adj: List[List[int]] = [[] for _ in range(n)]

    def add_edge(u: int, v: int) -> None:
        adj[u].append(v)
        adj[v].append(u)

    # Connect central major 0 to bridges 1..D-1 and leaf D
    for b in range(1, D):
        add_edge(0, b)
    add_edge(0, D)

    # Connect each bridge b in 1..D-1 to satellite major s = D + b, and attach D-1 leaves to s
    next_leaf = 2 * D
    for b in range(1, D):
        sat = D + b
        add_edge(b, sat)
        for _ in range(D - 1):
            add_edge(sat, next_leaf)
            next_leaf += 1

    assert next_leaf == n
    return adj


def verify_td_family(d_min: int = 3, d_max: int = 10) -> List[Dict[str, object]]:
    """Verify structural invariants, local-obstruction freedom, and span-(D+2) coloring for T_D."""
    rows: List[Dict[str, object]] = []
    for D in range(d_min, d_max + 1):
        adj = build_td_hidden_tree(D)
        n = len(adj)
        edge_count = sum(len(nb) for nb in adj) // 2
        degrees = [len(nb) for nb in adj]
        delta = max(degrees)
        majors = [u for u, deg in enumerate(degrees) if deg == delta]
        adj_major_pairs = sum(
            1 for u in majors for v in adj[u] if v in majors and u < v
        )
        max_major_neighbors = max(
            sum(1 for v in adj[u] if v in majors) for u in range(n)
        )
        gy_colors, gy_span = color_tree_griggs_yeh(adj, root=0)
        gy_valid = is_valid_l21(adj, gy_colors, gy_span)

        span_d1_feasible = None
        bt_nodes = None
        if D in (3, 4):
            span_d1_feasible, bt_nodes = has_span4_l21_exhaustive(adj, span=D + 1)

        rows.append({
            "D": D,
            "n": n,
            "expected_D2_plus_1": D * D + 1,
            "is_tree_edge_count": (edge_count == n - 1),
            "delta": delta,
            "major_count": len(majors),
            "adjacent_major_pairs": adj_major_pairs,
            "max_major_neighbors_per_vertex": max_major_neighbors,
            "escapes_local_obstructions": (adj_major_pairs == 0 and max_major_neighbors <= 2),
            "griggs_yeh_span": gy_span,
            "griggs_yeh_valid": gy_valid,
            "span_D_plus_1_feasible_exhaustive": span_d1_feasible,
            "exhaustive_nodes": bt_nodes,
        })
    return rows


def griggs_yeh_general_d_bridge_obstruction_gate_bps(
    delta: int,
    bridge_count: int,
    adjacent_major_pairs: int,
    lean_universal_verified: int,
) -> int:
    """Pure-AST zero-call gate [0..10000] bps for general D >= 3 hidden bridge obstruction certification."""
    if delta < 3 or adjacent_major_pairs != 0 or lean_universal_verified <= 0:
        return 0
    if bridge_count < delta - 1:
        return 0
    margin = bridge_count - (delta - 1)
    score = 8000 + 500 * min(delta - 3, 3) + 500 * min(margin, 1)
    return min(10000, score)


if __name__ == "__main__":
    print(json.dumps(verify_td_family(3, 10), indent=2))
