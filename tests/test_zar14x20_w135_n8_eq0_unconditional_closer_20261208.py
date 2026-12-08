#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for tools/zar14x20_w135_n8_eq0_unconditional_closer_20261208.py (pure stdlib, chr(36) == 0)."""
from __future__ import annotations

import ast
import sys
import unittest
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from tools import zar14x20_w135_n8_eq0_unconditional_closer_20261208 as mod


class TestZar14x20W135N8Eq0Closer(unittest.TestCase):
    def test_top_3block_automorphisms_and_254_orbits(self) -> None:
        aut = mod.verify_top_3block_automorphisms()
        self.assertEqual(aut["orders"], [6, 24, 4])
        self.assertEqual(aut["top2_aut_group"], [[0, 1, 2, 3], [0, 1, 3, 2], [1, 0, 2, 3], [1, 0, 3, 2]])
        self.assertEqual(aut["total_linear_4blocks"], 2310)
        orbs5, per_top = mod.enumerate_exact_caseB_254_orbits()
        self.assertEqual(len(orbs5), 254)
        self.assertEqual(per_top, [83, 31, 140])

    def test_strict_domain_guards_reject_invalid_venn_tags(self) -> None:
        cells = [(3, 4), (1, 3), (2, 3), (0, 4)]
        cols = [(2, 2, 2, 1)]
        col_cells = [[0, 1], [0, 2]]
        ov_fixed = [[0, 4], [4, 0]]
        ic_ov = [[4], [4]]
        oc_ov = [[3], [3]]
        tail = {7: 18}
        for bad_tag in (
            ["ic2", 2, 0, 1],
            ["oc2", 0, 0, 1],
            ["icm2", 1, 2, 0, 1],
            ["ocov", 1, 2, 0, 1],
            ["ocm2", 0, 1, 0, 1],
        ):
            with self.assertRaises(RuntimeError):
                mod.eval_venn_tag_strict(bad_tag, tail, [7, 7], cells, cols, [7], col_cells, ov_fixed, ic_ov, oc_ov)

    def test_full_bundle_strict_verification(self) -> None:
        rep = mod.verify_bundle()
        self.assertTrue(rep["all_verified"])
        self.assertTrue(rep["caseA_ov77_eq_5_closed_on_both_profiles"])
        self.assertEqual(rep["profiles_audited"], ["7:16,6:3,5:1", "7:15,6:5"])
        for pk in ("7:16,6:3,5:1", "7:15,6:5"):
            prec = rep["profiles"][pk]
            self.assertEqual(prec["caseA_ov77_eq_5_status"], "CLOSED_VERIFIED")
            self.assertEqual(prec["narrowed_allowed_overlaps"]["7_7"], [1, 2, 3, 4])
            self.assertEqual(prec["caseB_closed_mask5_farkas"] + prec["caseB_open_lp_survivors"], 254)
            self.assertGreater(prec["caseB_closed_mask5_farkas"], 150)

    def test_hygiene_zero_chr36_and_zero_assert(self) -> None:
        for p in (Path(mod.__file__).resolve(), Path(__file__).resolve()):
            txt = p.read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0)
            tree = ast.parse(txt, filename=str(p))
            self.assertEqual(sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert)), 0)


if __name__ == "__main__":
    unittest.main()
