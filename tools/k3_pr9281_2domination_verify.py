#!/usr/bin/env python3
"""
Standalone stdlib-only Python 3 verification and unittest suite for graph
k-domination and 2-domination (gamma_2), related to
google-deepmind/formal-conjectures PR #9281 (WrittenOnTheWallII).
"""

import math
import unittest
from itertools import combinations, permutations
from typing import Dict, List, Tuple


def adj_masks_from_edges(n: int, edges: List[Tuple[int, int]]) -> List[int]:
    adj = [0] * n
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def is_connected_mask(adj: List[int]) -> bool:
    n = len(adj)
    if n == 0:
        return True
    visited = 1
    frontier = 1
    while frontier:
        nxt = 0
        tmp = frontier
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            nxt |= adj[v]
        frontier = nxt & (~visited)
        visited |= frontier
    return visited == (1 << n) - 1


def is_k_dominating_mask(adj: List[int], k: int, mask: int) -> bool:
    n = len(adj)
    for v in range(n):
        if not ((mask >> v) & 1):
            if (adj[v] & mask).bit_count() < k:
                return False
    return True


def exact_k_domination_number(adj: List[int], k: int) -> Tuple[int, int]:
    n = len(adj)
    mandatory = 0
    free_verts = []
    for v in range(n):
        if adj[v].bit_count() < k:
            mandatory |= 1 << v
        else:
            free_verts.append(v)
    if is_k_dominating_mask(adj, k, mandatory):
        return mandatory.bit_count(), mandatory
    m_cnt = mandatory.bit_count()
    for extra in range(1, len(free_verts) + 1):
        for comb in combinations(free_verts, extra):
            mask = mandatory
            for v in comb:
                mask |= 1 << v
            if is_k_dominating_mask(adj, k, mask):
                return m_cnt + extra, mask
    return n, (1 << n) - 1


def brute_force_k_domination_number(adj: List[int], k: int) -> int:
    n = len(adj)
    for size in range(n + 1):
        for comb in combinations(range(n), size):
            mask = 0
            for v in comb:
                mask |= 1 << v
            if is_k_dominating_mask(adj, k, mask):
                return size
    return n


def canonical_adj_mask(n: int, edges: List[Tuple[int, int]]) -> int:
    adj = [[0] * n for _ in range(n)]
    deg = [0] * n
    for u, v in edges:
        adj[u][v] = 1
        adj[v][u] = 1
        deg[u] += 1
        deg[v] += 1
    by_deg: Dict[int, List[int]] = {}
    for v in range(n):
        by_deg.setdefault(deg[v], []).append(v)
    groups = [by_deg[d] for d in sorted(by_deg.keys())]

    def gen_perms(idx: int) -> List[Tuple[int, ...]]:
        if idx == len(groups):
            return [()]
        rest = gen_perms(idx + 1)
        out = []
        for p in permutations(groups[idx]):
            for r in rest:
                out.append(p + r)
        return out

    best = None
    for perm in gen_perms(0):
        mask = 0
        bit = 0
        for i in range(n):
            row = adj[perm[i]]
            for j in range(i + 1, n):
                if row[perm[j]]:
                    mask |= 1 << bit
                bit += 1
        if best is None or mask < best:
            best = mask
    return best if best is not None else 0


def generate_connected_nonisomorphic(max_n: int) -> Dict[int, List[List[Tuple[int, int]]]]:
    all_by_n: Dict[int, List[List[Tuple[int, int]]]] = {1: [[]]}
    for n in range(2, max_n + 1):
        seen = set()
        nxt: List[List[Tuple[int, int]]] = []
        for prev in all_by_n[n - 1]:
            for mask in range(1 << (n - 1)):
                ne = list(prev)
                for u in range(n - 1):
                    if (mask >> u) & 1:
                        ne.append((u, n - 1))
                c = canonical_adj_mask(n, ne)
                if c not in seen:
                    seen.add(c)
                    nxt.append(ne)
        all_by_n[n] = nxt
    return {
        n: [e for e in gs if is_connected_mask(adj_masks_from_edges(n, e))]
        for n, gs in all_by_n.items()
    }


def make_complete(n: int) -> List[int]:
    return adj_masks_from_edges(n, [(i, j) for i in range(n) for j in range(i + 1, n)])


def make_star(n: int) -> List[int]:
    return adj_masks_from_edges(n, [(0, i) for i in range(1, n)])


def make_path(n: int) -> List[int]:
    return adj_masks_from_edges(n, [(i, i + 1) for i in range(n - 1)])


def make_cycle(n: int) -> List[int]:
    return adj_masks_from_edges(n, [(i, (i + 1) % n) for i in range(n)])


def make_complete_bipartite(a: int, b: int) -> List[int]:
    return adj_masks_from_edges(a + b, [(i, a + j) for i in range(a) for j in range(b)])


def expected_gamma2_complete_bipartite(a: int, b: int) -> int:
    lo, hi = min(a, b), max(a, b)
    if lo == 1:
        return max(2, hi)
    if lo == 2:
        return 2
    if lo == 3:
        return 3
    return 4


class TestTwoDominationPR9281(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.connected = generate_connected_nonisomorphic(6)

    def test_connected_counts_n3_to_6(self) -> None:
        self.assertEqual({n: len(self.connected[n]) for n in range(3, 7)}, {3: 2, 4: 6, 5: 21, 6: 112})

    def test_pruned_matches_brute_force(self) -> None:
        for n in range(3, 7):
            for edges in self.connected[n]:
                adj = adj_masks_from_edges(n, edges)
                for k in (1, 2, 3):
                    g_fast, w = exact_k_domination_number(adj, k)
                    g_brute = brute_force_k_domination_number(adj, k)
                    self.assertEqual(g_fast, g_brute)
                    self.assertTrue(is_k_dominating_mask(adj, k, w))

    def test_standard_families(self) -> None:
        for n in range(2, 12):
            self.assertEqual(exact_k_domination_number(make_complete(n), 2)[0], 2)
            self.assertEqual(exact_k_domination_number(make_path(n), 2)[0], (n + 2) // 2)
        for n in range(3, 12):
            self.assertEqual(exact_k_domination_number(make_star(n), 2)[0], n - 1)
            self.assertEqual(exact_k_domination_number(make_cycle(n), 2)[0], (n + 1) // 2)
        for a in range(1, 6):
            for b in range(a, 6):
                self.assertEqual(
                    exact_k_domination_number(make_complete_bipartite(a, b), 2)[0],
                    expected_gamma2_complete_bipartite(a, b),
                )

    def test_universal_bounds_all_connected_n3_to_6(self) -> None:
        for n in range(3, 7):
            for edges in self.connected[n]:
                m = len(edges)
                adj = adj_masks_from_edges(n, edges)
                degs = [x.bit_count() for x in adj]
                delta = max(degs)
                g1, _ = exact_k_domination_number(adj, 1)
                g2, w = exact_k_domination_number(adj, 2)
                self.assertGreaterEqual(g2, g1)
                if m == n - 1:
                    self.assertGreaterEqual(g2, g1 + 1)
                low_mask = sum(1 << v for v in range(n) if degs[v] < 2)
                self.assertEqual(w & low_mask, low_mask)
                sum_in = sum(degs[v] for v in range(n) if (w >> v) & 1)
                self.assertLessEqual(2 * (n - g2) + sum_in, 2 * m)
                self.assertLessEqual(2 * (2 * (n - g2)), 2 * m)
                self.assertLessEqual(2 * n, (delta + 2) * g2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
