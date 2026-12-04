# SPDX-License-Identifier: MIT
"""Unit tests for Erdos #43 exact small-N Sidon pair scanner."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.erdos43_sidon_scan_20261204 import is_sidon_in_range, pos_diffs, scan_n


class TestErdos43SidonScan(unittest.TestCase):
    def test_exact_sequences_n1_to_14(self) -> None:
        rows = [scan_n(n) for n in range(1, 15)]
        self.assertEqual(
            [r["f_N"] for r in rows],
            [1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5],
        )
        self.assertEqual(
            [r["max_pair_sum"] for r in rows],
            [0, 1, 2, 3, 4, 4, 6, 7, 7, 9, 9, 11, 11, 12],
        )
        self.assertEqual(
            [r["max_equal_size_sum"] for r in rows],
            [0, 0, 2, 2, 2, 2, 2, 6, 6, 6, 6, 6, 6, 12],
        )

    def test_n10_and_n14_witnesses(self) -> None:
        r10 = scan_n(10)
        self.assertEqual(r10["excess"], 3)
        self.assertEqual(r10["max_pair_sum"], 9)
        r14 = scan_n(14)
        self.assertEqual(r14["equal_size_excess"], 2)
        self.assertEqual(r14["max_equal_size_sum"], 12)
        a_eq, b_eq = r14["equal_size_witness"]
        self.assertEqual(len(a_eq), 4)
        self.assertEqual(len(b_eq), 4)
        self.assertTrue(is_sidon_in_range(a_eq, 14))
        self.assertTrue(is_sidon_in_range(b_eq, 14))
        self.assertTrue(set(pos_diffs(a_eq)).isdisjoint(set(pos_diffs(b_eq))))


if __name__ == "__main__":
    unittest.main()
