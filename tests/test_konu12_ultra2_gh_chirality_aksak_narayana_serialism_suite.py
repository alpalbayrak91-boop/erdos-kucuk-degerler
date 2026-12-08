#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit test suite for KONU-12 Ultra-2 Dalga-21 (#65..#68) verification & discovery suite."""

from __future__ import annotations

import os
import sys
import unittest
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "tools"))
import konu12_ultra2_gh_chirality_aksak_narayana_serialism_suite as d21


class TestKonu12Ultra2Dalga21Suite(unittest.TestCase):
    def test_01_gh_exhaustive_matches_burnside_n3_to_9(self) -> None:
        bs = d21.gh_burnside_and_chiral_excess(20)
        for idx, n in enumerate(range(3, 10)):
            self.assertEqual(d21.gh_exhaustive_dn_attractors(n), bs["A_GH_3_to_max"][idx])

    def test_02_gh_c12_pt_chirality_refutes_dihedral_bracelet_conjecture(self) -> None:
        sp = d21.verify_c12_enantiomer_attractor_split()
        self.assertEqual(sp["cw_345_period"], 12)
        self.assertEqual(sp["dn_orbit_size_345"], 24)
        self.assertTrue(sp["refl_345_in_dn_orbit_345"])
        self.assertFalse(sp["cw_354_in_dn_orbit_345"])
        bs = d21.gh_burnside_and_chiral_excess(26)
        self.assertEqual(bs["A_GH_3_to_max"][9:12], [11, 12, 17])
        self.assertEqual(bs["B_dih_3_to_max"][9:12], [10, 11, 15])
        self.assertEqual(
            bs["C_chiral_12_to_max"],
            [1, 1, 2, 4, 6, 9, 15, 22, 34, 51, 74, 109, 161, 233, 337],
        )

    def test_03_aksak_sawtooth_universal_multi_valley_theorem(self) -> None:
        for k in range(4, 22):
            n_cyc = 2 * k + 1
            pulses = [2 * j for j in range(k)]
            iv = d21.geodesic_interval_vector(pulses, n_cyc)
            self.assertEqual(iv, d21.aksak_sawtooth_closed_form(k))
            self.assertEqual(sum(iv), k * (k - 1) // 2)
            self.assertEqual(d21.count_interior_valleys(iv), (k - 2) // 2)

    def test_04_usul_9_8_necklace_census_and_symbtr_2200_atlas(self) -> None:
        c9 = d21.usul_necklace_bimodality_census(9, 4)
        self.assertEqual(c9["total_necklaces"], 14)
        self.assertEqual(c9["unimodal"], 7)
        self.assertEqual(c9["non_unimodal"], 7)
        at = d21.SYMBTR_2200_ATLAS
        self.assertEqual(at["n_scores"], 2200)
        self.assertGreater(at["mi_makam_usul_bits"], 0.98)
        self.assertGreater(at["perplexity_reduction_factor"], 1.97)
        self.assertEqual(at["top10_usuls"][0], ("aksak", 319))

    def test_05_narayana_cube_isometry_bfs_and_kemeny_rationals(self) -> None:
        seqs = d21.narayana_cube_sequences(15)
        expected_k = [
            Fraction(1, 2),
            Fraction(3, 2),
            Fraction(5, 2),
            Fraction(31, 6),
            Fraction(740, 77),
            Fraction(34693, 2214),
            Fraction(1620116, 66275),
        ]
        for n in range(1, 8):
            words = [
                m for m in range(1 << n)
                if not any(((m >> i) & 1) and ((m >> j) & 1) and (j - i) < 3 for i in range(n) for j in range(i + 1, n))
            ]
            idx = {w: i for i, w in enumerate(words)}
            edges = [
                (idx[w], idx[w ^ (1 << b)])
                for w in words
                for b in range(n)
                if (w ^ (1 << b)) > w and (w ^ (1 << b)) in idx
            ]
            gm = d21.exact_graph_wiener_kemeny(len(words), edges)
            self.assertEqual(gm["E"], seqs["E_A291725"][n - 1])
            self.assertEqual(gm["W"], seqs["W_oeis_absent"][n - 1])
            self.assertEqual(gm["K"], expected_k[n - 1])

    def test_06_narayana_oeis_a291725_and_12th_order_wiener_recurrence(self) -> None:
        seqs = d21.narayana_cube_sequences(30)
        a291725_prefix = [2, 3, 6, 11, 18, 30, 50, 81, 130, 208, 330, 520, 816, 1275]
        self.assertEqual(seqs["E_A291725"][1:15], a291725_prefix)
        w = seqs["W_oeis_absent"]
        coeffs = d21.W_NARAYANA_RECURRENCE_12
        for idx in range(12, 30):
            pred = sum(coeffs[j] * w[idx - 1 - j] for j in range(12))
            self.assertEqual(w[idx], pred)

    def test_07_twelve_tone_moore_109_sharpness_and_chromatic_216(self) -> None:
        m109 = d21.evaluate_twelve_tone_row(d21.TWELVE_TONE_CORPUS["Moore_Optimal_109"])
        chrom = d21.evaluate_twelve_tone_row(d21.TWELVE_TONE_CORPUS["Chromatic_C12"])
        cof = d21.evaluate_twelve_tone_row(d21.TWELVE_TONE_CORPUS["Circle_of_Fifths"])
        self.assertEqual(m109["E"], 23)
        self.assertEqual(m109["diam"], 2)
        self.assertEqual(m109["W"], 109)
        self.assertEqual(m109["K_rational"], "1914303/162955")
        self.assertLess(m109["K_float"], cof["K_float"])
        self.assertEqual(chrom["W"], 216)
        self.assertEqual(chrom["K_rational"], "143/6")

    def test_08_webern_mature_corpus_and_op29_four_metric_braess_dominance(self) -> None:
        sch25 = d21.evaluate_twelve_tone_row(d21.TWELVE_TONE_CORPUS["Schoenberg_Op25"])
        web27 = d21.evaluate_twelve_tone_row(d21.TWELVE_TONE_CORPUS["Webern_Op27_Var"])
        web29 = d21.evaluate_twelve_tone_row(d21.TWELVE_TONE_CORPUS["Webern_Op29_Cant1"])
        self.assertEqual(web27["W"], 133)
        self.assertEqual(web27["K_rational"], "5759179/404662")
        self.assertLess(web29["E"], sch25["E"])
        self.assertLess(web29["diam"], sch25["diam"])
        self.assertLess(web29["W"], sch25["W"])
        self.assertLess(web29["non_geo"], sch25["non_geo"])
        self.assertLess(web29["K_float"], sch25["K_float"])

    def test_09_csw_truncated_forced_bit_and_pendant_parity_switch(self) -> None:
        def path_tree(length: int) -> list:
            t: list = []
            for _ in range(length):
                t = [t]
            return t

        for length in range(8):
            _, _, fb = d21.tree_mis_and_forced_bit(path_tree(length))
            self.assertEqual(fb, 1 - (length % 2))

    def test_10_csw_unicyclic_odd_vs_even_quenching_dichotomy(self) -> None:
        leaf: list = []
        pendant: list = [[]]
        c5_bare = d21.unicyclic_csw_gap_twice([leaf] * 5)
        self.assertEqual(c5_bare["twice_csw_gap"], 1)
        c5_quenched = d21.unicyclic_csw_gap_twice([pendant] + [leaf] * 4)
        self.assertEqual(c5_quenched["twice_csw_gap"], 0)
        c5_revived = d21.unicyclic_csw_gap_twice([[pendant]] + [leaf] * 4)
        self.assertEqual(c5_revived["twice_csw_gap"], 1)
        c6_even = d21.unicyclic_csw_gap_twice([leaf] * 6)
        self.assertEqual(c6_even["twice_csw_gap"], 0)

    def test_11_all_14_twelve_tone_corpus_rows_respect_moore_envelope(self) -> None:
        for name, row in d21.TWELVE_TONE_CORPUS.items():
            st = d21.evaluate_twelve_tone_row(row)
            self.assertGreaterEqual(st["W"], 109, msg=name)
            self.assertLessEqual(st["W"], 216, msg=name)

    def test_12_dalga21_summary_json_serializable(self) -> None:
        s = d21.run_dalga21_summary()
        self.assertIn("pillar1_c12_split", s)
        self.assertIn("pillar3_moore_109", s)


if __name__ == "__main__":
    unittest.main()
