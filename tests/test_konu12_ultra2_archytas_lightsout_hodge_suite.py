#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-12 Dalga-14 Archytas / Lights-Out / Hodge suite (-O safe)."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import konu12_ultra2_archytas_lightsout_hodge_suite as suite


class TestKonu12Dalga14Suite(unittest.TestCase):
    def test_archytas_splits_and_unique_witnesses(self) -> None:
        a_int = suite.max_avoiding_subset_sequence(36, "ap_int_gp")
        a_rat = suite.max_avoiding_subset_sequence(36, "ap_rat_gp")
        a_arch = suite.max_avoiding_subset_sequence(36, "archytas")
        self.assertEqual(a_rat, a_arch)
        self.assertEqual(a_int[:33], a_rat[:33])
        self.assertEqual(a_int[33], 13)
        self.assertEqual(a_rat[33], 12)
        self.assertEqual(a_int[34:36], [13, 13])
        self.assertEqual(a_rat[34:36], [13, 13])

        w34 = suite.enumerate_extremal_sets(34, 13, "ap_int_gp")
        self.assertEqual(w34, [[3, 4, 6, 10, 11, 13, 21, 24, 25, 28, 30, 33, 34]])

        r3 = suite.max_avoiding_subset_sequence(24, "ap_only")
        a_aphp = suite.max_avoiding_subset_sequence(24, "ap_hp")
        self.assertEqual(r3[:19], a_aphp[:19])
        self.assertEqual(r3[19], 9)
        self.assertEqual(a_aphp[19], 8)
        self.assertEqual(r3[20:24], a_aphp[20:24])
        w20 = suite.enumerate_extremal_sets(20, 9, "ap_only")
        self.assertEqual(len(w20), 2)

    def test_shifted_cantor_mod3_dichotomy(self) -> None:
        chk = suite.verify_shifted_cantor_dichotomy(60, 256)
        self.assertEqual(chk["violations"], 0)
        self.assertEqual(chk["sample_witnesses"][2], [2, 3, 6])
        self.assertEqual(chk["sample_witnesses"][3], [3, 4, 6])
        self.assertEqual(chk["sample_witnesses"][14], [14, 27, 378])

    def test_tree_lightsout_polya_otter_and_singularity(self) -> None:
        ot = suite.tree_lightsout_otter_bivariate(30)
        self.assertEqual(
            ot["inv_seq"][:14],
            [1, 0, 1, 1, 2, 3, 7, 12, 27, 54, 124, 274, 641, 1486],
        )
        self.assertEqual(
            ot["deg_seq"][:14],
            [0, 1, 0, 1, 1, 3, 4, 11, 20, 52, 111, 277, 660, 1673],
        )
        self.assertEqual(ot["tot_seq"][14], 7741)
        for n in range(7, 31):
            self.assertEqual(ot["max_null"][n - 1], (n - 3) // 2)
            self.assertEqual(ot["extremal_count"][n - 1], 1)
        sing = suite.solve_lightsout_singularity(75)
        self.assertTrue(sing["rho_LO"].startswith("0.34948353216583"))
        self.assertTrue(sing["alpha_LO"].startswith("2.86136515160745"))

    def test_hodge_tautology_and_skew_rank2_oos(self) -> None:
        res = suite.hodge_skew_rank2_oos_experiment(20261208)
        self.assertLess(res["tautology_max_diff"], 1e-14)
        self.assertLess(res["missing_edge_mincurl_max"], 1e-11)
        self.assertLess(res["brier_oos_skew_rank2"], res["brier_oos_hodge_grad"] * 0.10)


if __name__ == "__main__":
    unittest.main()
