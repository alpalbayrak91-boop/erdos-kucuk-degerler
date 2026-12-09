# SPDX-License-Identifier: MIT
"""Unit test suite for KONU-12 Ultra-2 Dalga-25 verification module."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

_REPO_ROOT = str(Path(__file__).resolve().parents[1])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from tools.konu12_ultra2_chemtree28_mostar_ca4_curvature_gp2_suite import (
    birkhoff_farkas_dual_certificate,
    build_gp_dist2_adj,
    build_octacosane_28_poly,
    build_subcubic_34_poly,
    classify_diam5_immune_trees,
    construct_gp2_optimal_coloring,
    construct_gp2_optimal_indep_set,
    count_q4_m4_r_sigma4_achiral_conserving,
    curvature_permutation_census,
    cycle_mostar_delta,
    dimer_rule_wolfram_duality,
    enumerate_binary_m4_conserving_rules,
    exhaustive_chemical_centroid_check,
    log_concavity_violations,
)


class TestKonu12Dalga25Suite(unittest.TestCase):
    def test_01_octacosane_28_exact_independence_poly_and_violation(self) -> None:
        poly = build_octacosane_28_poly()
        expected = [
            1, 28, 351, 2610, 12851, 44268, 109825, 198842,
            263007, 251373, 169117, 76143, 20765, 2703, 51, 1,
        ]
        self.assertEqual(poly, expected)
        viols = log_concavity_violations(poly)
        self.assertEqual(viols, [(14, 2703, 51, 1, 102)])

    def test_02_subcubic_34_exact_independence_poly_and_violation(self) -> None:
        poly = build_subcubic_34_poly()
        expected = [
            1, 34, 528, 4967, 31651, 144723, 490680, 1256998, 2456187, 3669088,
            4172235, 3571401, 2256341, 1018880, 311700, 58485, 5325, 72, 1,
        ]
        self.assertEqual(poly, expected)
        viols = log_concavity_violations(poly)
        self.assertEqual(viols, [(17, 5325, 72, 1, 141)])

    def test_03_exhaustive_small_chemical_trees_all_log_concave(self) -> None:
        counts = exhaustive_chemical_centroid_check(max_n=12)
        for n, cnt in counts.items():
            self.assertEqual(cnt, 0, msg=f"unexpected chemical violation at n={n}")

    def test_04_mostar_cycle_closed_form_identities(self) -> None:
        for n1 in range(4, 14):
            for n2 in range(n1, 15):
                for a in range(1, n1):
                    d3 = cycle_mostar_delta([a, n1 - a, n2])
                    self.assertEqual(d3, abs(2 * a - n1) + 2 * a - n1)
                for a in range(2, n1 // 2 + 1):
                    d4 = cycle_mostar_delta([1, a - 1, n1 - a, n2])
                    self.assertEqual(d4, n2 - n1 - 2 * a + 6)
        for n in range(12, 24):
            for x in range(2, n // 4 + 1):
                for y in range(1, n // 4 + 1):
                    if 2 * (x + y) <= n:
                        ds = cycle_mostar_delta([1, x - 1, n - x - y, y])
                        self.assertEqual(ds, n - 2 * (x + y) - 2)

    def test_05_mostar_diam5_uniqueness_and_odd_extinction_n6_to_26(self) -> None:
        for n in range(6, 27):
            surv = classify_diam5_immune_trees(n)
            if n < 14 or (n % 2 == 1):
                self.assertEqual(surv, [])
            else:
                m = n // 2
                bal = (m // 2, (m - 1) // 2)
                self.assertEqual(surv, [(m, m, bal, bal)])

    def test_06_binary_m4_conserving_ca_exact_22_fuks_census(self) -> None:
        rules = enumerate_binary_m4_conserving_rules()
        self.assertEqual(len(rules), 22)

    def test_07_q4_m4_r_sigma4_achiral_exact_zero(self) -> None:
        self.assertEqual(count_q4_m4_r_sigma4_achiral_conserving(), 0)

    def test_08_dimer_rule_wolfram_ascending_descending_duality(self) -> None:
        codes = dimer_rule_wolfram_duality()
        self.assertEqual(codes["asc_fwd"], 60200)
        self.assertEqual(codes["asc_rev"], 48770)
        self.assertEqual(codes["desc_fwd"], 5335)
        self.assertEqual(codes["desc_rev"], 16765)
        self.assertEqual(codes["asc_fwd"] + codes["desc_fwd"], 65535)

    def test_09_discrete_curvature_census_n1_to_8_obstruction(self) -> None:
        res = curvature_permutation_census(max_n=8)
        self.assertEqual(res["a_inc"], [1, 2, 6, 11, 13, 8, 4, 0])
        self.assertEqual(res["a_dist"], [1, 2, 6, 22, 110, 548, 3130, 21142])
        self.assertEqual(res["a_alt"], [1, 2, 4, 14, 44, 190, 904, 5028])

    def test_10_birkhoff_farkas_dual_threshold_at_n10(self) -> None:
        c8 = birkhoff_farkas_dual_certificate(8)
        c9 = birkhoff_farkas_dual_certificate(9)
        self.assertFalse(bool(c8["infeasible_on_permutahedron"]))
        self.assertFalse(bool(c9["infeasible_on_permutahedron"]))
        for n in range(10, 22):
            cert = birkhoff_farkas_dual_certificate(n)
            self.assertTrue(bool(cert["infeasible_on_permutahedron"]))
            self.assertTrue(all(w > 0 for w in cert["weights"]))

    def test_11_gp2_optimal_independent_sets_n7_to_24(self) -> None:
        for n in range(7, 25):
            d2 = build_gp_dist2_adj(n, 2)
            indep = construct_gp2_optimal_indep_set(n)
            self.assertEqual(len(indep), 2 * (n // 3))
            self.assertEqual(len(set(indep)), len(indep))
            for u in indep:
                for v in indep:
                    self.assertNotIn(v, d2[u])

    def test_12_gp2_optimal_colorings_n8_to_24(self) -> None:
        for n in range(8, 25):
            d2 = build_gp_dist2_adj(n, 2)
            k, col = construct_gp2_optimal_coloring(n)
            expected_k = 3 if (n % 3 == 0) else 4
            self.assertEqual(k, expected_k)
            self.assertEqual(len(col), 2 * n)
            for u in range(2 * n):
                self.assertGreaterEqual(col[u], 0)
                self.assertLess(col[u], k)
                for v in d2[u]:
                    self.assertNotEqual(col[u], col[v])


if __name__ == "__main__":
    unittest.main()
