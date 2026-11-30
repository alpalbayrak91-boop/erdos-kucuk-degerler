#!/usr/bin/env python3
"""Unit tests for IS-ERDOS-OEIS-02 remaining problems (#810, #1158, #1201)."""
from __future__ import annotations
import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "tools")))
import is_erdos_oeis_02_remaining_810_1158_1201_verifier as mod


class TestErdosGroup02Remaining(unittest.TestCase):
    def test_erdos_810_rainbow_c4(self) -> None:
        res = mod.verify_erdos_810()
        self.assertEqual(res["M_gen_1_to_10"], [0, 1, 3, 5, 7, 11, 14, 17, 23, 30])
        self.assertEqual(res["M_bip_1_to_10"], [0, 1, 2, 4, 5, 8, 10, 13, 17, 21])
        self.assertEqual(res["codegree_bound_A004526"], [0, 1, 1, 2, 2, 3, 3, 4, 4, 5])
        self.assertEqual(res["conflict_clique_A002620"], [0, 1, 2, 4, 6, 9, 12, 16, 20, 25])

    def test_erdos_1158_hypergraph_turan(self) -> None:
        res = mod.verify_erdos_1158()
        self.assertEqual(res["ex2_K22_A006855_1_to_12"], [0, 1, 3, 4, 6, 7, 9, 11, 13, 16, 18, 21])
        self.assertEqual(res["ex3_K32_1_to_7"], [0, 0, 1, 4, 10, 16, 28])
        self.assertEqual(res["n6_octahedra_count"], 15)
        self.assertEqual(res["n6_min_hitting_number"], 4)

    def test_erdos_1201_gpf_consecutive_failures(self) -> None:
        res = mod.verify_erdos_1201()
        self.assertEqual(
            res["fail_k1_first_15"],
            [49, 63, 80, 125, 175, 195, 224, 242, 324, 350, 351, 363, 374, 384, 399],
        )
        self.assertEqual(
            res["fail_k2_first_12"],
            [350, 440, 1274, 1443, 1518, 1519, 1664, 1681, 1700, 1885, 2000, 2023],
        )


if __name__ == "__main__":
    unittest.main()
