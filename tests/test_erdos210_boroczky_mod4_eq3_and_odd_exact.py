#!/usr/bin/env python3
"""Unit tests for Erdos #210 deleted-infinity Boroczky n == 3 (mod 4) verifier."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent.parent / "tools"
sys.path.insert(0, str(TOOLS_DIR))
import erdos210_boroczky_mod4_eq3_and_odd_exact as mod


class TestErdos210Mod4Eq3DeletedBoroczky(unittest.TestCase):
    def test_r1_kelly_moser_seven_points(self) -> None:
        rec = mod.verify_deleted_boroczky_cyclotomic(1)
        self.assertEqual(rec["n_points"], 7)
        self.assertEqual(rec["n_mod_4"], 3)
        self.assertEqual(rec["ordinary_lines"], 3)
        self.assertEqual(rec["surviving_tangents"], 2)
        self.assertEqual(rec["antipodal_chords"], 1)
        self.assertTrue(rec["exact_match"])

    def test_r2_to_r6_exact_cyclotomic(self) -> None:
        for r in range(2, 7):
            rec = mod.verify_deleted_boroczky_cyclotomic(r)
            n = 4 * r + 3
            self.assertEqual(rec["n_points"], n)
            self.assertEqual(rec["ordinary_lines"], 3 * r)
            self.assertEqual(rec["ordinary_lines"], 3 * (n // 4))
            self.assertEqual(rec["total_lines"], (2 * r + 1) * (r + 2))
            self.assertTrue(rec["exact_match"])

    def test_invalid_r_raises(self) -> None:
        with self.assertRaises(ValueError):
            mod.verify_deleted_boroczky_cyclotomic(0)

    def test_zero_chr36_hygiene(self) -> None:
        src = Path(mod.__file__).read_bytes()
        self.assertEqual(src.count(bytes([36])), 0)


if __name__ == "__main__":
    unittest.main()
