#!/usr/bin/env python3
"""Unit tests for GPT-FILO-20261201-67254E referee verifier and Erdos #954 interval integral excess S(k)."""
from __future__ import annotations

import unittest

from tools.erdos954_interval_integral_excess_and_311_audit import (
    compute_rosen_and_integral_excess,
    erdos311_954_integral_excess_gate_bps,
)


class TestErdos954IntervalIntegralExcessAnd311Audit(unittest.TestCase):
    def test_pure_ast_gate_invariants(self) -> None:
        self.assertEqual(erdos311_954_integral_excess_gate_bps.__code__.co_names, ())
        self.assertEqual(erdos311_954_integral_excess_gate_bps(True, 80, 80, 80, 80), -35000)
        self.assertEqual(erdos311_954_integral_excess_gate_bps(101, 80, 80, 80, 80), -31000)
        self.assertEqual(erdos311_954_integral_excess_gate_bps(59, 80, 80, 80, 80), -29000)
        self.assertEqual(erdos311_954_integral_excess_gate_bps(60, 60, 60, 60, 60), 9600)
        self.assertEqual(erdos311_954_integral_excess_gate_bps(80, 80, 80, 80, 80), 16800)
        self.assertEqual(erdos311_954_integral_excess_gate_bps(100, 100, 100, 100, 100), 32000)

    def test_rosen_a390642_and_integral_excess(self) -> None:
        res = compute_rosen_and_integral_excess(1200, 31)
        self.assertEqual(
            res["rosen_0_to_12"],
            [0, 1, 3, 5, 9, 13, 17, 24, 31, 38, 45, 53, 61],
        )
        self.assertTrue(res["oeis_a390642_tail_match"])
        self.assertEqual(
            res["interval_integral_excess_0_to_30"],
            [
                0, 0, 0, 1, 1, 1, 5, 2, 1, 1, 5, 9, 26, 14, 9, 18,
                10, 16, 9, 64, 5, 53, 20, 57, 35, 14, 74, 1, 138, 80, 6,
            ],
        )
        self.assertAlmostEqual(res["chebyshev_log4_minus_1"], 0.3862943611, places=9)


if __name__ == "__main__":
    unittest.main()
