#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Standalone CWD-independent unit test suite for cayley_circulant_gossip_selector_v2.py
(Package: COI0-OEIS-CAYLEY-MP-LEAN-20261215).
Zero assert statements (python3 -O safe), zero chr(36).
"""

from __future__ import annotations

import ast
import math
import pathlib
import sys
import unittest

THIS_DIR = pathlib.Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

from cayley_circulant_gossip_selector_v2 import (  # noqa: E402
    C_HEX,
    VERIFIED_QUARTIC_REVERSALS_30000,
    compute_mp_sequence,
    gauss_reduce_dual_lattice_v2,
    is_degenerate_jump,
    is_worst_simple_orbit,
    select_optimal_gossip_jump_v2,
    spectral_gap_dft_v2,
    spectral_gap_gauss_v2,
    verify_lagrange_and_triad_invariants,
)

EXPECTED_MP_FIRST_40 = [
    5, 5, 10, 13, 17, 17, 25, 29, 29, 37,
    41, 41, 50, 58, 61, 65, 65, 73, 74, 82,
    85, 89, 101, 109, 106, 109, 113, 125, 145, 137,
    149, 145, 157, 169, 178, 173, 181, 185, 185, 202,
]


class TestCayleyCirculantGossipSelectorV2(unittest.TestCase):
    def test_01_dft_matches_gauss_across_primes_up_to_313(self) -> None:
        for p, _m in compute_mp_sequence(63):  # 5 <= p <= 313
            for g in range(2, (p + 1) // 2):
                v_g, _s1, _s2, _xy = spectral_gap_gauss_v2(p, g)
                v_d = spectral_gap_dft_v2(p, g)
                self.assertAlmostEqual(v_g, v_d, places=13)

    def test_02_exact_worst_simple_ratio_identity(self) -> None:
        for p in (7, 11, 13, 29, 101, 293, 1009, 4999, 15031, 22303):
            mu_2, s1_2, _s2_2, _xy = spectral_gap_gauss_v2(p, 2)
            self.assertEqual(s1_2, 5)
            mu_deg = 8.0 * (math.sin(math.pi / p) ** 2)
            expected_ratio = 2.5 - 2.0 * (math.sin(math.pi / p) ** 2)
            self.assertAlmostEqual(mu_2 / mu_deg, expected_ratio, places=13)

    def test_03_universal_non_orbit2_norm_ge_10_primes_and_coprime6_composites(self) -> None:
        # Theorem universal_non_orbit2_norm_ge_10 holds for ALL n >= 11 with gcd(n, 6) == 1!
        for n in (11, 13, 17, 19, 23, 25, 35, 49, 53, 55, 65, 101, 121):
            for g in range(2, n - 1):
                s1, _, _, _, _ = gauss_reduce_dual_lattice_v2(n, g)
                if g in (2, n - 2) or (2 * g) in (n - 1, n + 1):
                    self.assertEqual(s1, 5)
                else:
                    self.assertGreaterEqual(s1, 10)

    def test_04_lagrange_gram_and_minkowski2_invariants(self) -> None:
        for n in (11, 29, 107, 293, 769, 2027):
            for g in range(2, min(40, (n - 1) // 2 + 1)):
                inv = verify_lagrange_and_triad_invariants(n, g)
                self.assertTrue(inv["gram_ok"])
                self.assertTrue(inv["minkowski2_ok"])

    def test_05_hexagonal_triad_newton_quartic_shielding(self) -> None:
        for n in (13, 53, 241, 463, 1993, 4889, 7591):
            for g in range(2, min(50, (n - 1) // 2 + 1)):
                inv = verify_lagrange_and_triad_invariants(n, g)
                self.assertTrue(inv["triad_identity_ok"])
                self.assertTrue(inv["pigeonhole_ok"])

    def test_06_mp_first_40_and_120_terms(self) -> None:
        mp_120 = [m for _p, m in compute_mp_sequence(120)]
        self.assertEqual(len(mp_120), 120)
        self.assertEqual(mp_120[:40], EXPECTED_MP_FIRST_40)
        self.assertEqual(mp_120[59], 314)   # p_62 = 293 -> M(293) = 314
        self.assertEqual(mp_120[119], 761)  # 120th term (p_122 = 673) -> M(673) = 761

    def test_07_all_9_quartic_anisotropy_reversals_up_to_30000(self) -> None:
        self.assertEqual(len(VERIFIED_QUARTIC_REVERSALS_30000), 9)
        for p, g_s, exp_s1, exp_s2, g_l, exp_mp in VERIFIED_QUARTIC_REVERSALS_30000:
            mu_s, s1_s, s2_s, _ = spectral_gap_gauss_v2(p, g_s)
            mu_l, s1_l, _s2_l, _ = spectral_gap_gauss_v2(p, g_l)
            self.assertEqual(s1_s, exp_s1)
            self.assertEqual(s2_s, exp_s2)
            self.assertEqual(s1_l, exp_mp)
            self.assertEqual(exp_mp - s1_s, 1)
            self.assertGreaterEqual(s2_s - s1_s, 9)
            self.assertGreater(mu_s, mu_l)
            # Cross-verify by direct O(p) DFT on all 9 primes
            dft_s = spectral_gap_dft_v2(p, g_s)
            dft_l = spectral_gap_dft_v2(p, g_l)
            self.assertGreater(dft_s, dft_l)
            self.assertAlmostEqual(mu_s, dft_s, places=13)
            self.assertAlmostEqual(mu_l, dft_l, places=13)

    def test_08_box_radius_1_vs_3_exactness(self) -> None:
        for p in (11, 53, 107, 293, 769, 1307):
            for g in range(2, min(80, (p - 1) // 2 + 1)):
                v1, _, _, _ = spectral_gap_gauss_v2(p, g, box_radius=1)
                v3, _, _, _ = spectral_gap_gauss_v2(p, g, box_radius=3)
                self.assertAlmostEqual(v1, v3, places=14)

    def test_09_v2_adaptive_fast_selector_recovers_p7187_dip_and_scales_100k(self) -> None:
        res_fast_7187 = select_optimal_gossip_jump_v2(7187, mode="fast")
        res_exact_7187 = select_optimal_gossip_jump_v2(7187, mode="exact")
        self.assertTrue(res_fast_7187["adaptive_shell_triggered"])
        self.assertAlmostEqual(
            float(res_fast_7187["spectral_gap"]),
            float(res_exact_7187["spectral_gap"]),
            places=14,
        )
        res_100k = select_optimal_gossip_jump_v2(100003, mode="fast")
        self.assertFalse(res_100k["is_degenerate"])
        self.assertFalse(res_100k["is_worst_orbit"])
        self.assertGreater(float(res_100k["hex_ceiling_pct"]), 99.5)
        self.assertLess(float(res_100k["p_times_gap"]), C_HEX)

    def test_10_degenerate_and_invalid_input_guards(self) -> None:
        self.assertTrue(is_degenerate_jump(293, 0))
        self.assertTrue(is_degenerate_jump(293, 1))
        self.assertTrue(is_degenerate_jump(293, 292))
        self.assertFalse(is_degenerate_jump(293, 2))
        self.assertTrue(is_worst_simple_orbit(293, 146))
        self.assertTrue(is_worst_simple_orbit(293, 147))
        with self.assertRaises(ValueError):
            select_optimal_gossip_jump_v2(15)
        with self.assertRaises(ValueError):
            select_optimal_gossip_jump_v2(11, mode="invalid")

    def test_11_static_ast_zero_assert_and_zero_chr36_hygiene(self) -> None:
        for fname in (
            "cayley_circulant_gossip_selector_v2.py",
            "test_cayley_circulant_gossip_selector_v2.py",
            "Konu9CayleyCirculantCoi0CarbonAudit20261219.lean",
        ):
            src = (THIS_DIR / fname).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src)
            if fname.endswith(".py"):
                tree = ast.parse(src)
                assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(len(assert_nodes), 0)

    def test_12_bfile_120_parity(self) -> None:
        bfile = THIS_DIR / "b_cayley_mp_120.txt"
        self.assertTrue(bfile.exists())
        rows = []
        for line in bfile.read_text(encoding="utf-8").splitlines():
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split()
            self.assertEqual(len(parts), 2)
            rows.append((int(parts[0]), int(parts[1])))
        self.assertEqual(len(rows), 120)
        mp_120 = [m for _p, m in compute_mp_sequence(120)]
        for idx, (n_idx, val) in enumerate(rows, start=1):
            self.assertEqual(n_idx, idx)
            self.assertEqual(val, mp_120[idx - 1])


if __name__ == "__main__":
    unittest.main()
