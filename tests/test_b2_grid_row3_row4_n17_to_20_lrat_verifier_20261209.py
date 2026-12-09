#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for b2_grid_row3_row4_n17_to_20_lrat_verifier_20261209."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import b2_grid_row3_row4_n17_to_20_lrat_verifier_20261209 as mod


class TestB2GridRow3Row4N17To20(unittest.TestCase):
    def test_15_witnesses_dual_simulators(self) -> None:
        wits = mod.verify_all_witnesses()
        self.assertEqual(len(wits), 15)
        for name, rec in wits.items():
            self.assertEqual(rec["burned"], rec["total"], name)

    def test_10_pure_rup_lrat_certificates(self) -> None:
        certs = mod.verify_all_lrat_certificates()
        self.assertEqual(certs["count"], 10)
        self.assertEqual(certs["total_rat_steps"], 0)
        self.assertEqual(certs["total_rup_steps"], 73595)
        self.assertEqual(certs["total_hints"], 4628009)

    def test_row_formulas_and_hygiene(self) -> None:
        rep = mod.run_all(write_json=True)
        self.assertEqual(len(rep["row3_exact_n1_to_20"]), 20)
        self.assertEqual(len(rep["row4_exact_n1_to_20"]), 20)
        self.assertEqual(len(rep["row5_exact_n1_to_17"]), 17)
        for fname, h in rep["hygiene"].items():
            self.assertEqual(h["chr36"], 0, fname)
            self.assertEqual(h["ast_assert"], 0, fname)


if __name__ == "__main__":
    unittest.main()
