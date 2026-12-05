#!/usr/bin/env python3
"""Independent verifier for Arxiv 1609.08688 (Gowers-Long) & FormalConjectures PR #9261.

Verifies:
1. Exact maximum length M(n) of a 2-increasing sequence of triples in {1..n}^3 for n=1..4.
2. PR #9261 8-coloring `color4` properness (0 monochromatic <_2 edges on {1..4}^3).
3. Lexicographic sequence product supermultiplicativity F(n*m) >= F(n)*F(m) (e.g. F(16) >= 64).
"""

from __future__ import annotations
import json
from typing import List, Tuple

Triple = Tuple[int, int, int]

PR9261_WITNESS_4: List[Triple] = [
    (1, 1, 1), (1, 2, 2), (2, 1, 3), (2, 2, 4),
    (3, 3, 1), (3, 4, 2), (4, 3, 3), (4, 4, 4),
]


def lt2(u: Triple, v: Triple) -> bool:
    return (
        (u[0] < v[0] and u[1] < v[1])
        or (u[0] < v[0] and u[2] < v[2])
        or (u[1] < v[1] and u[2] < v[2])
    )


def is_increasing2(seq: List[Triple]) -> bool:
    for i in range(len(seq)):
        for j in range(i + 1, len(seq)):
            if not lt2(seq[i], seq[j]):
                return False
    return True


def color4(u: Triple) -> int:
    x, y, z = u
    def eq2(a: int, b: int, c: int) -> bool:
        return (x == a and y == b) or (x == a and z == c) or (y == b and z == c)
    if eq2(1, 1, 1): return 0
    if eq2(4, 4, 4): return 7
    if eq2(1, 2, 2): return 1
    if eq2(2, 1, 2): return 2
    if eq2(2, 2, 1): return 3
    if eq2(3, 3, 4): return 4
    if eq2(3, 4, 3): return 5
    return 6


def verify_color4_proper() -> dict:
    triples = [(a, b, c) for a in range(1, 5) for b in range(1, 5) for c in range(1, 5)]
    mono = [(u, v) for u in triples for v in triples if lt2(u, v) and color4(u) == color4(v)]
    sizes = {c: sum(1 for u in triples if color4(u) == c) for c in range(8)}
    return {
        "triples": len(triples),
        "pairs_checked": len(triples) * len(triples),
        "monochromatic_lt2_edges": len(mono),
        "color_class_sizes": sizes,
    }


def seq_prod(m: int, s: List[Triple], t: List[Triple]) -> List[Triple]:
    return [
        ((u[0] - 1) * m + v[0], (u[1] - 1) * m + v[1], (u[2] - 1) * m + v[2])
        for u in s
        for v in t
    ]


def exact_maximal_length(n: int) -> Tuple[int, List[Triple]]:
    if n <= 0:
        return 0, []
    pts = [(a, b, c) for a in range(1, n + 1) for b in range(1, n + 1) for c in range(1, n + 1)]
    m = len(pts)
    adj = [0] * m
    for i in range(m):
        mask = 0
        for j in range(m):
            if lt2(pts[i], pts[j]):
                mask |= 1 << j
        adj[i] = mask
    best = [0]
    best_seq: List[List[int]] = [[]]

    def dfs(cand: int, cur: List[int]) -> None:
        if len(cur) + cand.bit_count() <= best[0]:
            return
        if not cand:
            if len(cur) > best[0]:
                best[0] = len(cur)
                best_seq[0] = list(cur)
            return
        rem = cand
        while rem:
            if len(cur) + rem.bit_count() <= best[0]:
                return
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            cur.append(v)
            dfs(cand & adj[v], cur)
            cur.pop()
            cand ^= lsb

    dfs((1 << m) - 1, [])
    return best[0], [pts[i] for i in best_seq[0]]


def build_report() -> dict:
    exact = {}
    for n in range(1, 5):
        val, wit = exact_maximal_length(n)
        assert is_increasing2(wit) and len(wit) == val
        exact[str(n)] = {"M": val, "witness": wit}
    w16 = seq_prod(4, PR9261_WITNESS_4, PR9261_WITNESS_4)
    assert is_increasing2(w16) and len(w16) == 64
    return {
        "exact_M_1_to_4": exact,
        "color4_audit": verify_color4_proper(),
        "pr9261_witness_valid": is_increasing2(PR9261_WITNESS_4),
        "product_16_len": len(w16),
        "product_16_valid": True,
    }


if __name__ == "__main__":
    print(json.dumps(build_report(), indent=2))
