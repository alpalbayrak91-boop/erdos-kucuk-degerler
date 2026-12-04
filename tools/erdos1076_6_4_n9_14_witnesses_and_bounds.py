#!/usr/bin/env python3
"""Erdos Problem 1076 (family 6_4: 3-uniform hypergraphs with <= 3 triples on every 6 vertices).

Provides:
1. Doubly independent verification of (6,4)-freeness (subset count check and 4-triple union popcount check).
2. Explicit verified witnesses for n = 3..14, including new records beating the initial 75s CP-SAT table:
   - n = 12: 21 triples (AG(2,3) + 3 infinity points orbit construction, beating Schönheim linear cap 20)
   - n = 13: 26 triples (Z_13 cyclic codegree-2 two-orbit construction {0,2,8} + {0,3,9} mod 13, beating 25)
   - n = 14: 30 triples (non-linear asymmetric and Z_3(4x3+2)+2swap witnesses, beating 28)
3. Katona double-counting upper-bound propagation helper.
"""
from __future__ import annotations

from itertools import combinations
from typing import Dict, Iterable, List, Sequence, Tuple

Triple = Tuple[int, int, int]

RECORD_WITNESSES_6_4: Dict[int, List[List[int]]] = {
    3: [[0, 1, 2]],
    4: [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]],
    5: [list(t) for t in combinations(range(5), 3)],
    6: [[2, 3, 5], [2, 4, 5], [3, 4, 5]],
    7: [[0, 2, 6], [0, 3, 6], [1, 2, 3], [1, 4, 5], [4, 5, 6]],
    8: [[0, 1, 6], [0, 2, 4], [0, 3, 5], [1, 2, 3], [1, 4, 7], [2, 5, 7], [3, 6, 7], [4, 5, 6]],
    9: [[0, 1, 8], [0, 2, 5], [0, 3, 4], [0, 6, 7], [1, 2, 7], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 8], [3, 7, 8], [4, 5, 7], [5, 6, 8]],
    10: [[0, 1, 2], [0, 2, 5], [0, 7, 8], [1, 3, 7], [1, 4, 8], [1, 6, 9], [2, 3, 6], [2, 4, 9], [3, 4, 5], [3, 6, 8], [4, 7, 9], [5, 6, 7], [5, 8, 9]],
    11: [[0, 1, 2], [0, 1, 10], [0, 3, 8], [0, 4, 5], [0, 4, 7], [1, 3, 5], [1, 6, 7], [2, 3, 7], [2, 5, 9], [2, 6, 8], [3, 4, 6], [3, 9, 10], [4, 8, 9], [5, 6, 10], [6, 7, 9], [7, 8, 10]],
    12: [[0, 3, 6], [0, 4, 11], [0, 5, 11], [0, 7, 9], [0, 8, 10], [1, 3, 9], [1, 4, 7], [1, 5, 9], [1, 6, 11], [1, 8, 10], [2, 3, 10], [2, 4, 10], [2, 5, 8], [2, 6, 11], [2, 7, 9], [3, 7, 11], [3, 8, 11], [4, 6, 9], [4, 8, 9], [5, 6, 10], [5, 7, 10]],
    13: [[0, 2, 8], [0, 3, 9], [0, 4, 7], [0, 5, 7], [0, 6, 10], [0, 6, 11], [1, 3, 9], [1, 4, 10], [1, 5, 8], [1, 6, 8], [1, 7, 11], [1, 7, 12], [2, 4, 10], [2, 5, 11], [2, 6, 9], [2, 7, 9], [2, 8, 12], [3, 5, 11], [3, 6, 12], [3, 7, 10], [3, 8, 10], [4, 6, 12], [4, 8, 11], [4, 9, 11], [5, 9, 12], [5, 10, 12]],
    14: [[0, 1, 12], [0, 2, 7], [0, 2, 13], [0, 3, 11], [0, 4, 8], [0, 5, 10], [0, 6, 9], [1, 3, 4], [1, 5, 8], [1, 5, 9], [1, 6, 13], [1, 7, 11], [1, 10, 11], [2, 3, 6], [2, 4, 11], [2, 8, 9], [2, 10, 12], [3, 5, 13], [3, 7, 8], [3, 9, 10], [3, 12, 13], [4, 5, 11], [4, 6, 10], [4, 7, 12], [5, 6, 7], [6, 8, 12], [7, 9, 12], [8, 10, 13], [8, 11, 12], [9, 11, 13]],
}

EXPECTED_COUNTS_6_4: Dict[int, int] = {
    3: 1, 4: 4, 5: 10, 6: 3, 7: 5, 8: 8,
    9: 12, 10: 13, 11: 16, 12: 21, 13: 26, 14: 30,
}


def verify_subset_definition(n: int, triples: Sequence[Sequence[int]], k: int = 6, s: int = 4) -> Tuple[bool, int, str]:
    """Check directly from C(n, k) subsets that every k-subset contains strictly fewer than s triples."""
    normalized: set[Triple] = set()
    for u in triples:
        if len(u) != 3 or any(not isinstance(x, int) or isinstance(x, bool) for x in u):
            return False, 0, "malformed_triple"
        if len(set(u)) != 3 or any(x < 0 or x >= n for x in u):
            return False, 0, "vertex_out_of_range_or_duplicate"
        t = tuple(sorted(u))
        if t in normalized:
            return False, 0, "duplicate_triple"
        normalized.add(t)  # type: ignore[arg-type]
    if n >= k:
        for subset in combinations(range(n), k):
            cnt = sum(1 for t in combinations(subset, 3) if t in normalized)
            if cnt >= s:
                return False, len(normalized), f"violation_on_{subset}_count_{cnt}"
    return True, len(normalized), "ok"


def verify_bitmask_union(n: int, triples: Sequence[Sequence[int]], k: int = 6, s: int = 4) -> bool:
    """Independent second check: if n >= k, no s distinct triples have union size <= k."""
    masks = []
    for u in triples:
        if len(u) != 3 or len(set(u)) != 3 or any(x < 0 or x >= n for x in u):
            return False
        m = (1 << u[0]) | (1 << u[1]) | (1 << u[2])
        masks.append(m)
    if len(set(masks)) != len(masks):
        return False
    if n < k:
        return True
    for comb in combinations(masks, s):
        union_mask = 0
        for m in comb:
            union_mask |= m
        if union_mask.bit_count() <= k:
            return False
    return True


def build_z13_cyclic_26() -> List[List[int]]:
    """Construct the 26-triple (6,4)-free 6-regular hypergraph on Z_13 from base blocks {0,2,8} and {0,3,9}."""
    triples = []
    for base in ((0, 2, 8), (0, 3, 9)):
        for shift in range(13):
            t = sorted((x + shift) % 13 for x in base)
            triples.append(t)
    triples.sort()
    return triples


def katona_one_step_upper_bound(n: int, prev_upper_bound: int, r: int = 3) -> int:
    """Upper bound floor(n * prev_upper_bound / (n - r)) from deleting each vertex once."""
    if n <= r:
        raise ValueError("n must exceed r")
    return (n * prev_upper_bound) // (n - r)


if __name__ == "__main__":
    for n_val, expected in sorted(EXPECTED_COUNTS_6_4.items()):
        ok1, deg, msg = verify_subset_definition(n_val, RECORD_WITNESSES_6_4[n_val])
        ok2 = verify_bitmask_union(n_val, RECORD_WITNESSES_6_4[n_val])
        assert ok1 and ok2 and deg == expected, (n_val, ok1, ok2, deg, expected, msg)
    print("ALL_WITNESSES_VERIFIED", EXPECTED_COUNTS_6_4)
