# SPDX-License-Identifier: MIT
"""Unit tests for Erdos #43 exact Sidon & disjoint-difference pair scanner (N = 1..13)."""

from __future__ import annotations

import unittest

from tools.erdos43_sidon_scan_n1_13_bridge import (
    is_sidon_in_range,
    pos_diffs,
    scan_range,
)


class TestErdos43SidonScanBridge(unittest.TestCase):
    def test_full_table_n1_to_n13(self) -> None:
        rows = scan_range(13)
        self.assertEqual(len(rows), 13)
        self.assertEqual([r["N"] for r in rows], list(range(1, 14)))
        expected_f = [1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5]
        self.assertEqual([r["f_N"] for r in rows], expected_f)
        for r in rows:
            n = int(r["N"])
            w_a = list(r["witness_A"])
            w_b = list(r["witness_B"])
            self.assertTrue(is_sidon_in_range(w_a, n))
            self.assertTrue(is_sidon_in_range(w_b, n))
            self.assertTrue(set(pos_diffs(w_a)).isdisjoint(pos_diffs(w_b)))
            pair_sum = len(w_a) * (len(w_a) - 1) // 2 + len(w_b) * (len(w_b) - 1) // 2
            self.assertEqual(pair_sum, int(r["max_pair_sum"]))
            self.assertLessEqual(pair_sum, n - 1)

    def test_n10_excess_plus_three(self) -> None:
        rows = scan_range(10)
        r10 = rows[-1]
        self.assertEqual(r10["N"], 10)
        self.assertEqual(r10["f_N"], 4)
        self.assertEqual(r10["C_fN_2"], 6)
        self.assertEqual(r10["max_pair_sum"], 9)
        self.assertEqual(r10["excess_over_C_fN_2"], 3)


if __name__ == "__main__":
    unittest.main()
