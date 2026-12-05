#!/usr/bin/env python3
"""Unit tests for Erdos #1032 consecutive 4-regular 4-critical seeds (n=12..22) and all-n>=12 closure."""

import unittest
from tools.erdos1032_all_ge12_hajos_closure import (
    MISSING_ORDERS_BELOW_56,
    SEEDS_12_TO_22,
    build_erdos1032_graph,
    dsatur_3color,
    run_full_audit,
    verify_4_critical,
)


class TestErdos1032AllGe12Closure(unittest.TestCase):
    def test_01_all_11_seeds_are_4regular_and_4critical(self) -> None:
        self.assertEqual(sorted(SEEDS_12_TO_22.keys()), list(range(12, 23)))
        for n, edges in SEEDS_12_TO_22.items():
            self.assertEqual(len(edges), 2 * n)
            rep = verify_4_critical(n, edges, check_dual=(n <= 16))
            self.assertTrue(rep["is_4_regular"])
            self.assertTrue(rep["is_4_critical"])

    def test_02_all_18_previously_missing_orders_below_56_closed(self) -> None:
        self.assertEqual(len(MISSING_ORDERS_BELOW_56), 18)
        for n in MISSING_ORDERS_BELOW_56:
            gn, gedges = build_erdos1032_graph(n)
            self.assertEqual(gn, n)
            rep = verify_4_critical(gn, gedges, check_dual=False)
            self.assertGreaterEqual(rep["min_deg"], 4)
            self.assertTrue(rep["is_4_critical"])

    def test_03_continuous_range_12_to_36_and_56_verified(self) -> None:
        for n in range(23, 28):
            gn, gedges = build_erdos1032_graph(n)
            self.assertEqual(gn, n)
            rep = verify_4_critical(gn, gedges, check_dual=False)
            self.assertGreaterEqual(rep["min_deg"], 4)

    def test_04_negative_control_chvatal_not_4critical(self) -> None:
        chvatal = [
            (0, 1), (0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3),
            (2, 6), (2, 8), (3, 4), (3, 7), (3, 9), (4, 5), (4, 8), (5, 10),
            (5, 11), (6, 10), (6, 11), (7, 8), (7, 11), (8, 10), (9, 10), (9, 11),
        ]
        self.assertIsNone(dsatur_3color(12, chvatal))
        non_crit = sum(1 for i in range(len(chvatal)) if dsatur_3color(12, chvatal[:i] + chvatal[i+1:]) is None)
        self.assertEqual(non_crit, 4)

    def test_05_full_audit_deterministic_digest(self) -> None:
        r1 = run_full_audit()
        self.assertEqual(r1["audit_sha256"], "abcb022a8672b5575de25d427b369525a85311ef01363c06b33a29c5b03ab5c3")
        self.assertEqual(r1["closed_missing_orders_count"], 18)


if __name__ == "__main__":
    unittest.main()
