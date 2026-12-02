#!/usr/bin/env python3
"""Unit tests for Power Domination Number census on unlabeled trees (n = 1..24)."""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from power_domination_trees_census import (
    OEIS_A000055,
    OEIS_A058984_SHIFTED,
    double_pendant_corona,
    gamma_p_bruteforce,
    gamma_p_tree_dp,
    gen_rooted_structures,
    gen_unlabeled_trees_adj,
    individual_tree_dp_census,
    is_power_dominating,
    polya_dp_census,
)


class TestPowerDominationTreesCensus(unittest.TestCase):
    def test_paths_and_spiders_have_gamma_p_one(self) -> None:
        for n in range(1, 16):
            adj = [[] for _ in range(n)]
            for i in range(n - 1):
                adj[i].append(i + 1)
                adj[i + 1].append(i)
            self.assertEqual(gamma_p_tree_dp(adj), 1)
            self.assertTrue(is_power_dominating(adj, [0]))

        legs = [1, 2, 3, 4, 5]
        adj = [[]]
        for length in legs:
            prev = 0
            for _ in range(length):
                v = len(adj)
                adj.append([])
                adj[prev].append(v)
                adj[v].append(prev)
                prev = v
        self.assertEqual(gamma_p_tree_dp(adj), 1)
        self.assertTrue(is_power_dominating(adj, [0]))

    def test_double_pendant_corona_exact_k(self) -> None:
        rooted = gen_rooted_structures(4)
        for k in range(1, 7):
            for base_adj in gen_unlabeled_trees_adj(k, rooted):
                c_adj = double_pendant_corona(base_adj)
                self.assertEqual(len(c_adj), 3 * k)
                self.assertEqual(gamma_p_tree_dp(c_adj), k)
                if k <= 3:
                    self.assertEqual(gamma_p_bruteforce(c_adj), k)

    def test_method_a_vs_method_c_bruteforce_n1_to_11(self) -> None:
        census_a = polya_dp_census(max_n=11)
        rooted = gen_rooted_structures(6)
        for n in range(1, 12):
            trees = gen_unlabeled_trees_adj(n, rooted)
            self.assertEqual(len(trees), OEIS_A000055[n])
            counts = {}
            for adj in trees:
                g_dp = gamma_p_tree_dp(adj)
                g_bf = gamma_p_bruteforce(adj)
                self.assertEqual(g_dp, g_bf)
                counts[g_bf] = counts.get(g_bf, 0) + 1
            self.assertEqual(dict(sorted(counts.items())), census_a[n])

    def test_method_a_vs_method_b_individual_n1_to_15(self) -> None:
        census_a = polya_dp_census(max_n=15)
        census_b = individual_tree_dp_census(max_n=15)
        for n in range(1, 16):
            self.assertEqual(census_a[n], census_b[n])

    def test_polya_dp_oeis_identities_n1_to_24(self) -> None:
        census = polya_dp_census(max_n=24)
        for n in range(1, 25):
            dist = census[n]
            self.assertEqual(sum(dist.values()), OEIS_A000055[n])
            self.assertEqual(dist.get(1, 0), OEIS_A058984_SHIFTED[n])
            self.assertLessEqual(max(dist.keys()), max(1, n // 3))
            if n % 3 == 0:
                self.assertEqual(dist.get(n // 3, 0), OEIS_A000055[n // 3])


if __name__ == "__main__":
    unittest.main()
