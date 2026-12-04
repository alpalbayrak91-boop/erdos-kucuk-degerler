# SPDX-License-Identifier: MIT
"""Exact small-value verifier for Erdos Problem #712 (Katona-Nemetz-Simonovits 1964).

Checks exact values of ex_r(n, K_k^r) and verifies the averaging inequality
  (n + 1 - r) * ex_r(n + 1, K_k^r) <= (n + 1) * ex_r(n, K_k^r)
and monotonicity of ex_r(n, K_k^r) / C(n, r) in [0, 1] for:
  - r=2, k=3 (Mantel, n=2..8)
  - r=2, k=4 (Turan, n=2..8)
  - r=3, k=4 (Turan tetrahedron, n=3..6 exact branch-and-bound: 1, 3, 7, 14)
"""
from fractions import Fraction
from itertools import combinations
from math import comb
import unittest


def turan_graph_ex(n: int, k: int) -> int:
    """Exact Turan number ex_2(n, K_k) for k >= 2."""
    if k <= 1:
        return 0
    p = k - 1
    q, rem = divmod(n, p)
    sizes = [q + 1] * rem + [q] * (p - rem)
    return sum(sizes[i] * sizes[j] for i in range(p) for j in range(i + 1, p))


def exact_clique_extremal_3_4(n: int) -> int:
    """Exact ex_3(n, K_4^3) via branch-and-bound over all C(n,3) triples (n <= 6)."""
    if n < 3:
        return 0
    edges = list(combinations(range(n), 3))
    edge_idx = {e: i for i, e in enumerate(edges)}
    cliques = []
    for quad in combinations(range(n), 4):
        mask = 0
        for tri in combinations(quad, 3):
            mask |= 1 << edge_idx[tri]
        cliques.append(mask)
    m = len(edges)
    best = 0

    def dfs(idx: int, chosen: int, cnt: int) -> None:
        nonlocal best
        if cnt + (m - idx) <= best:
            return
        if idx == m:
            if cnt > best:
                best = cnt
            return
        nxt = chosen | (1 << idx)
        ok = True
        for cm in cliques:
            if (nxt & cm) == cm:
                ok = False
                break
        if ok:
            dfs(idx + 1, nxt, cnt + 1)
        dfs(idx + 1, chosen, cnt)

    dfs(0, 0, 0)
    return best


class TestErdos712KatonaNemetzSimonovits(unittest.TestCase):
    def test_mantel_r2_k3_monotonicity(self) -> None:
        r, k = 2, 3
        vals = [turan_graph_ex(n, k) for n in range(r, 9)]
        self.assertEqual(vals, [1, 2, 4, 6, 9, 12, 16])
        densities = [Fraction(turan_graph_ex(n, k), comb(n, r)) for n in range(r, 9)]
        for i in range(len(densities) - 1):
            n = r + i
            self.assertLessEqual((n + 1 - r) * vals[i + 1], (n + 1) * vals[i])
            self.assertLessEqual(densities[i + 1], densities[i])
            self.assertGreaterEqual(densities[i], Fraction(0))
            self.assertLessEqual(densities[i], Fraction(1))

    def test_turan_r2_k4_monotonicity(self) -> None:
        r, k = 2, 4
        vals = [turan_graph_ex(n, k) for n in range(r, 9)]
        self.assertEqual(vals, [1, 3, 5, 8, 12, 16, 21])
        densities = [Fraction(turan_graph_ex(n, k), comb(n, r)) for n in range(r, 9)]
        for i in range(len(densities) - 1):
            n = r + i
            self.assertLessEqual((n + 1 - r) * vals[i + 1], (n + 1) * vals[i])
            self.assertLessEqual(densities[i + 1], densities[i])

    def test_hypergraph_r3_k4_exact(self) -> None:
        # Exact values: ex_3(3,K_4^3)=1, ex_3(4,K_4^3)=3, ex_3(5,K_4^3)=7, ex_3(6,K_4^3)=14
        r = 3
        vals = [exact_clique_extremal_3_4(n) for n in range(3, 7)]
        self.assertEqual(vals, [1, 3, 7, 14])
        densities = [Fraction(vals[i], comb(3 + i, r)) for i in range(len(vals))]
        # Densities: 1, 3/4, 7/10, 14/20 = 7/10 (equality at n=5->6: 3*14 = 6*7 = 42)
        self.assertEqual(densities, [Fraction(1, 1), Fraction(3, 4), Fraction(7, 10), Fraction(7, 10)])
        for i in range(len(densities) - 1):
            n = 3 + i
            self.assertLessEqual((n + 1 - r) * vals[i + 1], (n + 1) * vals[i])
            self.assertLessEqual(densities[i + 1], densities[i])


if __name__ == "__main__":
    unittest.main(verbosity=2)
