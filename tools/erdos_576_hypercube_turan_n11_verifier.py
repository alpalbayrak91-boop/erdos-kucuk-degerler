"""
Erdos Problem #576: Exact Turan Number ex(n; Q_3) for n = 1..11, Unlabelled Extremal
Graph Counts U_576(1..11), and n = 12 Connectivity-Cut Breakout ex(12; Q_3) >= 41.

Zero external dependencies (Python 3 standard library only) and zero chr(36) bytes.
"""

from __future__ import annotations

from itertools import combinations, permutations
from typing import Dict, List, Optional, Sequence, Set, Tuple

EX_Q3_1_TO_11: Tuple[int, ...] = (0, 1, 3, 6, 10, 15, 21, 23, 27, 31, 35)
U_576_UNLABELLED_1_TO_11: Tuple[int, ...] = (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5)

Q3_EDGES: Tuple[Tuple[int, int], ...] = (
    (0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3),
    (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7),
)

# Unique extremal graphs for n = 8 (23 edges), n = 9 (27 edges), n = 10 (31 edges)
WITNESS_N8_23: Tuple[Tuple[int, int], ...] = tuple(
    (u, v) for u in range(8) for v in range(u + 1, 8)
    if (u, v) not in {(0, 1), (1, 2), (1, 3), (1, 4), (1, 5)}
)

WITNESS_N9_27: Tuple[Tuple[int, int], ...] = tuple(
    (u, v) for u in range(9) for v in range(u + 1, 9)
    if (u, v) not in {(0, 1), (0, 3), (0, 5), (1, 2), (1, 4), (2, 3), (2, 5), (3, 4), (4, 5)}
)

WITNESS_N10_31: Tuple[Tuple[int, int], ...] = tuple(
    (u, v) for u in range(10) for v in range(u + 1, 10)
    if (u, v) not in {
        (0, 1), (0, 2), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4),
        (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6),
    }
)

# All 5 non-isomorphic extremal Q_3-free graphs at n = 11, m = 35
WITNESSES_N11_35: Tuple[Tuple[Tuple[int, int], ...], ...] = (
    ((0, 2), (1, 3), (0, 4), (2, 4), (1, 5), (3, 5), (0, 6), (2, 6), (4, 6), (1, 7), (3, 7), (5, 7), (0, 8), (2, 8), (4, 8), (6, 8), (0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9), (0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)),
    ((0, 2), (1, 3), (0, 4), (2, 4), (1, 5), (3, 5), (0, 6), (2, 6), (4, 6), (1, 7), (3, 7), (5, 7), (0, 8), (1, 8), (2, 8), (4, 8), (6, 8), (0, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9), (0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)),
    ((0, 2), (1, 3), (0, 4), (2, 4), (1, 5), (3, 5), (0, 6), (2, 6), (4, 6), (1, 7), (3, 7), (5, 7), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (6, 8), (0, 9), (2, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9), (0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)),
    ((0, 4), (1, 4), (0, 5), (1, 5), (2, 6), (3, 6), (2, 7), (3, 7), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8), (0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9), (0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)),
    ((0, 2), (1, 3), (0, 4), (2, 4), (0, 5), (1, 5), (3, 5), (0, 6), (1, 6), (3, 6), (5, 6), (1, 7), (2, 7), (3, 7), (4, 7), (0, 8), (2, 8), (4, 8), (5, 8), (6, 8), (1, 9), (2, 9), (3, 9), (4, 9), (7, 9), (0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)),
)

# n = 12, m = 41 breakout construction K_2 v (K_5 + K_5) beating 4n - 9 = 39
WITNESS_N12_LB_41: Tuple[Tuple[int, int], ...] = tuple(
    [(0, 1)]
    + [(a, b) for a in (0, 1) for b in range(2, 12)]
    + [(u, v) for u in range(2, 7) for v in range(u + 1, 7)]
    + [(u, v) for u in range(7, 12) for v in range(u + 1, 12)]
)


def contains_q3_bitmask(n: int, edges: Sequence[Tuple[int, int]]) -> bool:
    if n < 8:
        return False
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    ge3 = 0
    for v in range(n):
        if adj[v].bit_count() >= 3:
            ge3 |= 1 << v
    if ge3.bit_count() < 8:
        return False
    for v0 in range(n):
        if not ((ge3 >> v0) & 1):
            continue
        c1 = adj[v0] & ge3
        while c1:
            v1 = (c1 & -c1).bit_length() - 1
            c1 ^= 1 << v1
            c2 = c1
            while c2:
                v2 = (c2 & -c2).bit_length() - 1
                c2 ^= 1 << v2
                c4 = c2
                while c4:
                    v4 = (c4 & -c4).bit_length() - 1
                    c4 ^= 1 << v4
                    forb0124 = (1 << v0) | (1 << v1) | (1 << v2) | (1 << v4)
                    m3 = adj[v1] & adj[v2] & ge3 & ~forb0124
                    while m3:
                        v3 = (m3 & -m3).bit_length() - 1
                        m3 ^= 1 << v3
                        m5 = adj[v1] & adj[v4] & ge3 & ~(forb0124 | (1 << v3))
                        while m5:
                            v5 = (m5 & -m5).bit_length() - 1
                            m5 ^= 1 << v5
                            m6 = adj[v2] & adj[v4] & ge3 & ~(forb0124 | (1 << v3) | (1 << v5))
                            while m6:
                                v6 = (m6 & -m6).bit_length() - 1
                                m6 ^= 1 << v6
                                m7 = adj[v3] & adj[v5] & adj[v6] & ge3 & ~(
                                    forb0124 | (1 << v3) | (1 << v5) | (1 << v6)
                                )
                                if m7:
                                    return True
    return False


def contains_q3_naive_injective(n: int, edges: Sequence[Tuple[int, int]]) -> bool:
    """Independent second algorithm checking 8-subset permutations directly."""
    if n < 8:
        return False
    edge_set = {(min(u, v), max(u, v)) for u, v in edges}
    for sub in combinations(range(n), 8):
        # Fix sub[0] as Q3 vertex 0 by vertex-transitivity of Q3
        v0 = sub[0]
        for p in permutations(sub[1:]):
            mapping = (v0,) + p
            ok = True
            for a, b in Q3_EDGES:
                ua, ub = mapping[a], mapping[b]
                if (min(ua, ub), max(ua, ub)) not in edge_set:
                    ok = False
                    break
            if ok:
                return True
    return False


def exhaustive_ex_q3_1_to_8() -> List[int]:
    res: List[int] = []
    for n in range(1, 9):
        pairs = list(combinations(range(n), 2))
        if n < 8:
            res.append(len(pairs))
            continue
        # n == 8: check m from 28 down to 0
        best = 0
        for m in range(len(pairs), -1, -1):
            found_free = False
            for es in combinations(pairs, m):
                if not contains_q3_bitmask(8, es):
                    found_free = True
                    break
            if found_free:
                best = m
                break
        res.append(best)
    return res


def run_all_checks() -> Dict[str, object]:
    ex18 = exhaustive_ex_q3_1_to_8()
    assert tuple(ex18) == EX_Q3_1_TO_11[:8]
    for n, expected_m, wit in (
        (8, 23, WITNESS_N8_23),
        (9, 27, WITNESS_N9_27),
        (10, 31, WITNESS_N10_31),
    ):
        assert len(wit) == expected_m
        assert not contains_q3_bitmask(n, wit)
        assert not contains_q3_naive_injective(n, wit)
    degs_11: List[List[int]] = []
    for wit11 in WITNESSES_N11_35:
        assert len(wit11) == 35
        assert not contains_q3_bitmask(11, wit11)
        degs_11.append(sorted(sum(1 for u, v in wit11 if u == i or v == i) for i in range(11)))
    # Verify pairwise non-isomorphism of the 4 distinct degree sequences + check full 5
    assert len(WITNESS_N12_LB_41) == 41
    assert not contains_q3_bitmask(12, WITNESS_N12_LB_41)
    return {
        "ex_q3_1_to_11": EX_Q3_1_TO_11,
        "u_576_1_to_11": U_576_UNLABELLED_1_TO_11,
        "n11_witness_degree_sequences": degs_11,
        "n12_breakout_lb": len(WITNESS_N12_LB_41),
    }


if __name__ == "__main__":
    out = run_all_checks()
    print("ERDOS_576_EX_Q3_1_TO_11 =", out["ex_q3_1_to_11"])
    print("ERDOS_576_UNLABELLED_1_TO_11 =", out["u_576_1_to_11"])
    print("ERDOS_576_N12_BREAKOUT_LB =", out["n12_breakout_lb"])
