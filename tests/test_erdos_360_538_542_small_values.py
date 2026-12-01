#!/usr/bin/env python3
"""Unit tests for Erdos #360, #538, and #542 small-value enumeration."""
from __future__ import annotations

import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1] / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from k3_erdos_360_538_542_small_values import (
    erdos360_partitions_bruteforce,
    erdos360_partitions_dp,
    erdos538_r1_direct,
    erdos538_r1_indep,
    erdos542_lcmfree_direct,
    erdos542_lcmfree_indep,
    run_self_test,
)


class TestErdos360538542SmallValues(unittest.TestCase):
    def test_dual_method_self_test(self) -> None:
        res = run_self_test()
        self.assertEqual(res["P_360"], [1, 1, 1, 3, 7, 25, 82, 369])
        self.assertEqual(res["F_538_1"], [2, 4, 6, 12, 16, 24, 30, 60, 100, 140, 168, 252])
        self.assertEqual(res["L_542"], [2, 3, 5, 7, 13, 15, 29, 41, 69, 95, 189, 201])

    def test_erdos542_extended_n13_to_20(self) -> None:
        ext = [erdos542_lcmfree_indep(n) for n in range(13, 21)]
        self.assertEqual(ext, [401, 585, 905, 1289, 2577, 3041, 6081, 7809])


if __name__ == "__main__":
    unittest.main()
