# SPDX-License-Identifier: MIT
"""Unit tests for KONU-12 Dalga-23 (ultra-2) verification suite."""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from pathlib import Path
import sys
import unittest

_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from tools.konu12_ultra2_second_moore_window3_euclid_toxin_dna_suite import (
    WINDOW3_EXACT_COUNTS,
    WITNESS_16,
    WITNESS_18,
    WITNESS_19,
    WITNESS_20,
    WITNESS_22,
    count_window3_permutations_dp,
    dft_ac_power_spectrum,
    dft_spectral_entropy,
    dna_renewal_gc_variance_and_boost,
    enumerate_gc_balanced_homopolymer,
    euclidean_rhythm,
    evaluate_cycle_path_union,
    exact_bragg_energy_fraction,
    first_moore_wall_linear_bound,
    grifo_boundary_eigenvalue,
    grifo_saddle_node_gamma,
    grifo_transcritical_gamma,
    is_window3_valid,
    klein_v4_orbit,
    overlap_zagreb_wiener_double_bound,
    second_moore_wall_quadratic_bound,
    simulate_grifo_rk4,
    vacancy_crystal_rhythm,
    window_w_chen_stein_density,
)


class TestKonu12Dalga23Suite(unittest.TestCase):
    def test_01_second_moore_wall_dominates_first_wall_from_n18(self) -> None:
        self.assertEqual(second_moore_wall_quadratic_bound(17), 246)
        self.assertEqual(first_moore_wall_linear_bound(17), 246)
        for n in range(18, 45):
            self.assertGreater(
                second_moore_wall_quadratic_bound(n),
                first_moore_wall_linear_bound(n),
            )
            # Overlap e <= 2n - 2 has strictly larger double-Wiener floor than zero-overlap e = 2n - 1
            self.assertGreater(
                overlap_zagreb_wiener_double_bound(n, 2 * n - 2),
                3 * n * n - 23 * n + 16,
            )

    def test_02_zero_slack_girth5_global_optima_n19_n20_n22(self) -> None:
        cases = [
            (WITNESS_19, 19, 331),
            (WITNESS_20, 20, 378),
            (WITNESS_22, 22, 481),
        ]
        for row, n, expected_w in cases:
            m = evaluate_cycle_path_union(row)
            self.assertEqual(m.n, n)
            self.assertEqual(m.edges, 2 * n - 1)
            self.assertEqual(m.diameter, 3)
            self.assertEqual(m.girth, 5)
            self.assertEqual(m.first_zagreb_m1, 16 * n - 14)
            self.assertEqual(m.sum_ball2, 17 * n - 14)
            self.assertEqual(m.wiener, expected_w)
            self.assertEqual(m.wiener, second_moore_wall_quadratic_bound(n))

    def test_03_upper_bound_girth4_witnesses_n16_n18(self) -> None:
        m16 = evaluate_cycle_path_union(WITNESS_16)
        self.assertEqual((m16.wiener, m16.diameter, m16.girth), (216, 3, 4))
        self.assertGreater(m16.wiener, first_moore_wall_linear_bound(16))
        m18 = evaluate_cycle_path_union(WITNESS_18)
        self.assertEqual((m18.wiener, m18.diameter, m18.girth), (289, 3, 4))
        self.assertGreater(m18.wiener, second_moore_wall_quadratic_bound(18))

    def test_04_window3_exact_dp_and_klein_v4_free_orbits(self) -> None:
        for n in range(1, 9):
            self.assertEqual(count_window3_permutations_dp(n), WINDOW3_EXACT_COUNTS[n])
        for n in range(3, 15):
            self.assertEqual(WINDOW3_EXACT_COUNTS[n] % 4, 0)
        for n in (3, 4, 5, 6):
            valid = [p for p in itertools.permutations(range(n)) if is_window3_valid(p)]
            self.assertEqual(len(valid), WINDOW3_EXACT_COUNTS[n])
            for p in valid:
                self.assertEqual(len(klein_v4_orbit(p)), 4)

    def test_05_window3_sub_017_crossing_and_chen_stein_limit(self) -> None:
        r11 = WINDOW3_EXACT_COUNTS[11] / math.factorial(11)
        r12 = WINDOW3_EXACT_COUNTS[12] / math.factorial(12)
        r14 = WINDOW3_EXACT_COUNTS[14] / math.factorial(14)
        self.assertLess(r11, 0.17)
        self.assertGreater(r11, r12)
        self.assertGreater(r12, r14)
        lim3 = window_w_chen_stein_density(3)
        self.assertAlmostEqual(lim3, math.exp(-11.0 / 6.0), places=14)
        self.assertGreater(r14, lim3)
        self.assertAlmostEqual(window_w_chen_stein_density(2), math.exp(-0.5), places=14)

    def test_06_euclidean_entropy_refutation_mod2_odd_and_2vacancy(self) -> None:
        # n = 14 (14 % 4 == 2): E(6, 14) beaten by period-2 vacancy crystal (10)^6 00
        self.assertLess(
            dft_spectral_entropy(vacancy_crystal_rhythm(2, 7)),
            dft_spectral_entropy(euclidean_rhythm(6, 14)),
        )
        # Odd n = 15: E(4, 15) beaten by period-3 vacancy crystal (100)^4 000
        self.assertLess(
            dft_spectral_entropy(vacancy_crystal_rhythm(3, 5)),
            dft_spectral_entropy(euclidean_rhythm(4, 15)),
        )
        # 2-vacancy n = 18, k = 7: E(7, 18) beaten by (10)^7 0000
        self.assertLess(
            dft_spectral_entropy(vacancy_crystal_rhythm(2, 9, vacancies=2)),
            dft_spectral_entropy(euclidean_rhythm(7, 18)),
        )

    def test_07_vacancy_crystal_exact_parseval_bragg_fraction(self) -> None:
        for q, m in ((2, 6), (2, 7), (3, 5), (4, 5)):
            pat = vacancy_crystal_rhythm(q, m)
            powers = dft_ac_power_spectrum(pat)
            total_ac = sum(powers)
            n = q * m
            k = m - 1
            # DFT Parseval: sum_{r=1}^{n-1} |X[r]|^2 == n * k * (n - k) / n = k * (n - k) * n?
            # Wait: unnormalized DFT has sum_{r=0}^{n-1} |X[r]|^2 = n * k, minus DC k^2 = k*(n - k)!
            self.assertAlmostEqual(total_ac, float(k * (n - k)), places=9)
            bragg = sum(powers[j * m - 1] for j in range(1, q))
            frac = exact_bragg_energy_fraction(q, m)
            self.assertAlmostEqual(bragg / total_ac, float(frac), places=11)

    def test_08_grifo_exact_rational_thresholds_and_k10_eigenvalue(self) -> None:
        self.assertEqual(grifo_saddle_node_gamma(), Fraction(121, 1600))
        self.assertEqual(grifo_transcritical_gamma(6), Fraction(23, 360))
        self.assertEqual(grifo_transcritical_gamma(8), Fraction(17, 320))
        self.assertEqual(grifo_transcritical_gamma(10), Fraction(9, 200))
        self.assertEqual(grifo_transcritical_gamma(25), Fraction(51, 2500))
        self.assertEqual(grifo_transcritical_gamma(50), Fraction(53, 5000))
        eig = grifo_boundary_eigenvalue(Fraction(10), Fraction(1, 20))
        self.assertEqual(eig, Fraction(-1, 40))

    def test_09_grifo_k10_gamma005_long_horizon_extinction_refutation(self) -> None:
        for p0, h0 in ((2.0, 1.2), (8.5, 0.15)):
            p_end, h_mean, h_amp = simulate_grifo_rk4(10.0, 0.05, p0, h0, t_end=1100.0, dt=0.05)
            self.assertAlmostEqual(p_end, 10.0, places=3)
            self.assertLess(h_mean, 1e-4)
            self.assertLess(h_amp, 1e-4)

    def test_10_grifo_true_hopf_vs_extinction_bistability_k8(self) -> None:
        # At K = 8.0, gamma = 0.056 in (gamma_TC(8)=0.053125, gamma_hom(8)~0.0592):
        _, h_mean_hi, h_amp_hi = simulate_grifo_rk4(8.0, 0.056, 2.0, 1.2, t_end=700.0, dt=0.05)
        p_end_lo, h_mean_lo, h_amp_lo = simulate_grifo_rk4(8.0, 0.056, 7.9, 0.01, t_end=700.0, dt=0.05)
        self.assertGreater(h_mean_hi, 0.3)
        self.assertGreater(h_amp_hi, 0.5)
        self.assertAlmostEqual(p_end_lo, 8.0, places=2)
        self.assertLess(h_mean_lo, 1e-4)
        self.assertLess(h_amp_lo, 1e-4)

    def test_11_dna_watson_crick_midpoint_reset_and_enumerators(self) -> None:
        expected_r1 = [
            (8, 0, 4),
            (56, 8, 24),
            (424, 0, 212),
            (3352, 56, 1648),
            (27208, 0, 13604),
            (224760, 424, 112168),
        ]
        for idx, exp_tuple in enumerate(expected_r1, start=1):
            self.assertEqual(enumerate_gc_balanced_homopolymer(1, 2 * idx), exp_tuple)
        expected_r2 = [
            (8, 0, 4),
            (96, 8, 44),
            (1160, 0, 580),
            (14696, 96, 7300),
            (190848, 0, 95424),
            (2520888, 1160, 1259864),
        ]
        expected_r3 = [
            (8, 0, 4),
            (96, 8, 44),
            (1280, 0, 640),
            (17608, 96, 8756),
            (248360, 0, 124180),
            (3563392, 1280, 1781056),
        ]
        for idx, exp_tuple in enumerate(expected_r2, start=1):
            self.assertEqual(enumerate_gc_balanced_homopolymer(2, 2 * idx), exp_tuple)
        for idx, exp_tuple in enumerate(expected_r3, start=1):
            self.assertEqual(enumerate_gc_balanced_homopolymer(3, 2 * idx), exp_tuple)

    def test_12_dna_renewal_variance_radical_closed_form(self) -> None:
        _, sig1, f1 = dna_renewal_gc_variance_and_boost(1)
        self.assertAlmostEqual(sig1, 0.125, places=13)
        self.assertAlmostEqual(f1, math.sqrt(2.0), places=13)

        lam2, sig2, f2 = dna_renewal_gc_variance_and_boost(2)
        self.assertAlmostEqual(lam2, 0.5 * (3.0 + math.sqrt(21.0)), places=13)
        self.assertAlmostEqual(sig2, (7.0 + 3.0 * math.sqrt(21.0)) / 112.0, places=13)
        self.assertAlmostEqual(f2, math.sqrt((3.0 * math.sqrt(21.0) - 7.0) / 5.0), places=13)

        _, sig_big, f_big = dna_renewal_gc_variance_and_boost(40)
        self.assertAlmostEqual(sig_big, 0.25, places=10)
        self.assertAlmostEqual(f_big, 1.0, places=10)


if __name__ == "__main__":
    unittest.main()
