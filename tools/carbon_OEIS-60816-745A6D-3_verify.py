#!/usr/bin/env python3
"""
Independent Carbon Blind Referee Verification Script
Candidate: OEIS-60816-745A6D-3
Packet: OEIS-KOR-HAKEM-CARBON-60816-745A6D
Account: veira8897 (COI=0; producer code was NOT read)

Definition (Erdos Problem #600):
  e(n, r) is the smallest integer e such that every simple graph G on n vertices
  with at least e edges, in which every edge lies in at least 1 triangle,
  must contain an edge lying in at least r triangles.
  Equivalently, e(n, r) = 1 + max |E(G)| over n-vertex simple graphs G where
  every edge uv in E(G) satisfies 1 <= t_G(uv) <= r - 1.

Claimed sequence for diagonal r = n - 9 (s = 8), n = 12..22:
  [37, 46, 61, 76, 86, 98, 113, 129, 151, 166, 182]

Result:
  REFUTED (RED) at n = 22 (r = 13):
  We construct an explicit 22-vertex simple graph G_22 = complement(H_22)
  with |E(H_22)| = 49 and |E(G_22)| = C(22, 2) - 49 = 182 edges such that
  EVERY edge of G_22 lies in 10 or 12 triangles (1 <= t_G(e) <= 12 = r - 1).
  Hence e(22, 13) >= 183 > 182, refuting the 11th claimed term (182).
"""

import hashlib
import json


CLAIMED_TERMS = [37, 46, 61, 76, 86, 98, 113, 129, 151, 166, 182]
N_VALUES = list(range(12, 23))


def complement_edges(n, edges_h):
    """Return the edge list of G = complement(H) on vertices 0..n-1."""
    h_set = {(min(u, v), max(u, v)) for u, v in edges_h}
    g_edges = []
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) not in h_set:
                g_edges.append((u, v))
    return g_edges


def verify_erdos600_graph(n, r, edges_g):
    """
    Directly verify on G = (V, E) that:
      1. G is a simple undirected graph on {0, ..., n-1}.
      2. Every edge uv in E(G) lies in t_G(uv) triangles with 1 <= t_G(uv) <= r - 1.
    Returns a verification dictionary.
    """
    adj = [set() for _ in range(n)]
    edge_set = set()
    for u, v in edges_g:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError(f"Invalid edge ({u}, {v}) for n={n}")
        e = (min(u, v), max(u, v))
        if e in edge_set:
            raise ValueError(f"Duplicate edge {e}")
        edge_set.add(e)
        adj[u].add(v)
        adj[v].add(u)

    tri_counts = {}
    for u, v in edge_set:
        t = len(adj[u] & adj[v])
        tri_counts[t] = tri_counts.get(t, 0) + 1
        if t < 1 or t >= r:
            return {
                "valid": False,
                "n": n,
                "r": r,
                "edges_G": len(edge_set),
                "violation": f"edge {(u, v)} has t={t}, required 1 <= t <= {r - 1}",
            }

    return {
        "valid": True,
        "n": n,
        "r": r,
        "edges_G": len(edge_set),
        "edges_H": n * (n - 1) // 2 - len(edge_set),
        "lower_bound_e": len(edge_set) + 1,
        "min_triangles": min(tri_counts) if tri_counts else 0,
        "max_triangles": max(tri_counts) if tri_counts else 0,
        "triangle_histogram": dict(sorted(tri_counts.items())),
    }


def build_disjoint_cliques(sizes):
    """Build complement H as a disjoint union of cliques with given sizes."""
    edges = []
    offset = 0
    for sz in sizes:
        for i in range(offset, offset + sz):
            for j in range(i + 1, offset + sz):
                edges.append((i, j))
        offset += sz
    return offset, edges


def build_h14_k4_and_prism_k5():
    """H_14 = K_4 U (K_5 [] K_2) on 14 vertices, 6 + 25 = 31 edges => |E(G_14)| = 60."""
    edges = []
    # K_4 on 0..3
    for i in range(4):
        for j in range(i + 1, 4):
            edges.append((i, j))
    # First K_5 on 4..8
    for i in range(4, 9):
        for j in range(i + 1, 9):
            edges.append((i, j))
    # Second K_5 on 9..13
    for i in range(9, 14):
        for j in range(i + 1, 14):
            edges.append((i, j))
    # Perfect matching between 4..8 and 9..13
    for k in range(5):
        edges.append((4 + k, 9 + k))
    return 14, edges


def build_h22_counterexample():
    """
    Explicit counterexample for n = 22, r = 13 (s = 8):
      - Four disjoint K_5 blocks B_0, B_1, B_2, B_3 (4 * 10 = 40 edges),
        with designated hubs h_0 = 4, h_1 = 9, h_2 = 14, h_3 = 19.
      - Two extra vertices a = 20, b = 21 joined to each other (1 edge)
        and each joined to all four hubs {4, 9, 14, 19} (8 edges).
    Total: n = 22 vertices, |E(H_22)| = 40 + 1 + 8 = 49 edges.
    Complement G_22 has C(22, 2) - 49 = 231 - 49 = 182 edges.
    Every edge of G_22 lies in 10 or 12 triangles (1 <= t <= 12 < 13),
    proving e(22, 13) >= 183 > 182.
    """
    edges = []
    hubs = []
    for block in range(4):
        base = 5 * block
        for i in range(base, base + 5):
            for j in range(i + 1, base + 5):
                edges.append((i, j))
        hubs.append(base + 4)
    a, b = 20, 21
    edges.append((a, b))
    for h in hubs:
        edges.append((h, a))
        edges.append((h, b))
    return 22, edges


def main():
    witnesses = [
        ("n=14 exact witness K4 U (K5 [] K2)", 14, 5, build_h14_k4_and_prism_k5()[1], 61),
        ("n=15 exact witness 3*K5", 15, 6, build_disjoint_cliques([5, 5, 5])[1], 76),
        ("n=16 exact witness 2*K5 U K6", 16, 7, build_disjoint_cliques([5, 5, 6])[1], 86),
        ("n=20 exact witness 4*K5", 20, 11, build_disjoint_cliques([5, 5, 5, 5])[1], 151),
        ("n=21 exact witness 3*K5 U K6", 21, 12, build_disjoint_cliques([5, 5, 5, 6])[1], 166),
        ("n=22 COUNTEREXAMPLE (4*K5 hubs + K2)", 22, 13, build_h22_counterexample()[1], 182),
    ]

    results = []
    refuted = False
    for label, n, r, edges_h, claimed in witnesses:
        edges_g = complement_edges(n, edges_h)
        res = verify_erdos600_graph(n, r, edges_g)
        assert res["valid"], f"Witness {label} failed: {res}"
        res["label"] = label
        res["claimed_e"] = claimed
        res["disproves_claim"] = res["lower_bound_e"] > claimed
        if res["disproves_claim"]:
            refuted = True
        results.append(res)

    claimed_sha256 = hashlib.sha256(
        json.dumps(CLAIMED_TERMS, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    output = {
        "aday_id": "OEIS-60816-745A6D-3",
        "hakem_ailesi": "carbon",
        "karar": "RED" if refuted else "ONAY",
        "refutation_summary": (
            "Explicit 22-vertex simple graph G_22 has 182 edges with every edge in "
            "10 or 12 triangles (1 <= t <= 12 < 13), proving e(22, 13) >= 183 > 182."
        ),
        "claimed_terms": CLAIMED_TERMS,
        "claimed_terms_sha256": claimed_sha256,
        "witness_checks": results,
    }
    print(json.dumps(output, indent=2))
    assert refuted, "Expected counterexample at n=22!"


if __name__ == "__main__":
    main()
