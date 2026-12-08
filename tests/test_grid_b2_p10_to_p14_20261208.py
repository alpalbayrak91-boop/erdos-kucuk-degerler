#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for tools/grid_b2_p10_to_p14_lrat_and_witnesses_20261208.py (pure stdlib, chr(36) == 0)."""
from __future__ import annotations

import ast
import sys
import unittest
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from tools import grid_b2_p10_to_p14_lrat_and_witnesses_20261208 as mod


class TestGridB2P10ToP14Bounds(unittest.TestCase):
    def test_witnesses_p10_to_p14_triple_simulator(self) -> None:
        recs = mod.verify_all_witnesses_and_oeis()
        self.assertEqual(recs["P_10xP_10"]["certified_upper_bound"], 14)
        self.assertEqual(recs["P_11xP_11"]["certified_upper_bound"], 16)
        self.assertEqual(recs["P_11xP_11"]["best_T15_negative_probe_burned"], 119)
        self.assertEqual(recs["P_12xP_12"]["certified_upper_bound"], 17)
        self.assertEqual(recs["P_12xP_12"]["a080036_formula_value"], 17)
        self.assertEqual(recs["P_13xP_13"]["certified_upper_bound"], 18)
        self.assertEqual(recs["P_13xP_13"]["a080036_formula_value"], 18)
        self.assertEqual(recs["P_14xP_14"]["certified_upper_bound"], 20)
        self.assertEqual(recs["P_14xP_14"]["burned_at_T_minus_1"], 195)

    def test_retraction_chain_and_deterministic_cnf_digests(self) -> None:
        retr = mod.verify_retraction_chain_p14_to_p10()
        self.assertEqual(len(retr), 4)
        cnfs = mod.verify_deterministic_cnf_headers_and_digests()
        self.assertEqual(cnfs["b2_p10x10_t13_4cut_d2"]["vars"], 32554)
        self.assertEqual(cnfs["b2_p10x10_t13_4cut_d2"]["clauses"], 100679)
        self.assertEqual(
            cnfs["b2_p10x10_t13_4cut_d2"]["cnf_sha256"],
            "0b4a2ccd2df1047269257125a7f78262776e37fc7c96cec1e1c08b0f4c0bf699",
        )
        self.assertEqual(cnfs["b2_p11x11_t14_4cut_d2"]["vars"], 43399)
        self.assertEqual(cnfs["b2_p11x11_t14_4cut_d2"]["clauses"], 135913)
        self.assertEqual(
            cnfs["b2_p11x11_t14_4cut_d2"]["cnf_sha256"],
            "08b57179b6462504e1cee633ff86a3b6e19e3706eb02370ec4b3edfa4fb4fe33",
        )

    def test_pure_rup_python_kernel_rejects_rat(self) -> None:
        cls = [(1, 2), (-1, 2), (1, -2), (-1, -2)]
        ok = mod.verify_lrat_pure_rup_python(2, cls, "5 2 0 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n")
        self.assertTrue(ok.verified)
        self.assertEqual(ok.rat_steps, 0)
        bad = mod.verify_lrat_pure_rup_python(2, cls, "5 2 0 1 -2 0\n")
        self.assertFalse(bad.verified)
        self.assertEqual(bad.rat_steps, 1)

    def test_hygiene_zero_chr36_and_zero_assert(self) -> None:
        for p in (Path(mod.__file__).resolve(), Path(__file__).resolve()):
            txt = p.read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0)
            tree = ast.parse(txt, filename=str(p))
            self.assertEqual(sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert)), 0)


if __name__ == "__main__":
    unittest.main()
