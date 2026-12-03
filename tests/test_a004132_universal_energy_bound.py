# SPDX-License-Identifier: Apache-2.0
"""Unit tests for OEIS A004132 universal additive-difference energy bound and m=14 search space."""
from __future__ import annotations

import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import a004132_energy_and_colab_scanner as mod  # noqa: E402


class TestA004132UniversalEnergyBound(unittest.TestCase):
    def test_energy_identity_random_sets(self) -> None:
        rng = random.Random(20261203)
        for N in (13, 19, 30, 80, 99):
            for _ in range(10):
                m = min(14, N - 1)
                S = rng.sample(range(N), m)
                ep, em = mod.compute_additive_and_difference_energy(S, N)
                self.assertEqual(ep, em)

    def test_reverse_inequality_tight_for_m2_to_6(self) -> None:
        for m in range(2, 7):
            self.assertEqual(mod.energy_upper_bound(m), mod.OEIS_A004132_KNOWN[m])

    def test_universal_energy_bound_holds_for_all_known_oeis(self) -> None:
        for m, val in mod.OEIS_A004132_KNOWN.items():
            self.assertLessEqual(val, mod.energy_upper_bound(m))

    def test_m14_search_space_analytic_reduction(self) -> None:
        rep = mod.m14_search_space_report()
        self.assertEqual(rep["universal_energy_ub"], 99)
        self.assertEqual(rep["analytically_eliminated_moduli"], [100, 101, 102, 103, 104, 105])
        self.assertEqual(rep["open_moduli"], list(range(81, 100)))
        self.assertGreater(rep["eliminated_fraction_pct"], 58.0)

    def test_m14_witness_valid_and_energy_consistent(self) -> None:
        n_val, shift, marks = mod.VERIFIED_LOWER_BOUND_WITNESSES_M14_18[14]
        self.assertEqual(n_val, 80)
        self.assertEqual(len(set(marks)), 14)
        self.assertTrue(mod.is_add_basis(marks, n_val))
        self.assertTrue(mod.is_diff_basis(marks, n_val))
        self.assertTrue(mod.is_reflection_symmetric(marks, n_val, shift))
        ep, em = mod.compute_additive_and_difference_energy(marks, n_val)
        self.assertEqual(ep, em)

    def test_colab_cpp_template_nonempty(self) -> None:
        self.assertIn("#pragma omp parallel for", mod.COLAB_SHARDED_CPP_TEMPLATE)
        self.assertIn("max_dup", mod.COLAB_SHARDED_CPP_TEMPLATE)

    def test_all_m14_to_18_witnesses_valid(self) -> None:
        expected_n = {14: 80, 15: 90, 16: 105, 17: 112, 18: 130}
        for m, (n_val, shift, marks) in mod.VERIFIED_LOWER_BOUND_WITNESSES_M14_18.items():
            self.assertEqual(n_val, expected_n[m])
            self.assertEqual(len(set(marks)), m)
            self.assertTrue(mod.is_add_basis(marks, n_val))
            self.assertTrue(mod.is_diff_basis(marks, n_val))
            self.assertTrue(mod.is_reflection_symmetric(marks, n_val, shift))
            ep, em = mod.compute_additive_and_difference_energy(marks, n_val)
            self.assertEqual(ep, em)


if __name__ == "__main__":
    unittest.main()
