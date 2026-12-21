# SPDX-License-Identifier: MIT
"""Unit tests for Erdos #572 (IS-ERDOS-OEIS-04-N10-SIMETRI / KONU-10-DISIPLINLERARASI-BILIM)."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
import unittest

_REPO_ROOT = Path(__file__).resolve().parents[1]
_TOOLS_DIR = _REPO_ROOT / "tools"
if _TOOLS_DIR.is_dir() and str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))
if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import k10_erdos572_c6_c8_symmetry_phase_solver as mod


class TestKonu10Erdos572SymmetryAndPhaseTransition(unittest.TestCase):
    def test_engine_a_c6_n1_to_14_and_multiplicity_transitions(self) -> None:
        res = mod.solve_even_cycle_engine_a(6, mod.A402872_EX_C6_N1_17[:14])
        self.assertEqual(res["ex"], mod.A402872_EX_C6_N1_17[:14])
        self.assertEqual(res["ng"], mod.EXPECTED_NG_C6_N1_17[:14])
        self.assertEqual(res["ng"][9:14], (3, 3, 3, 2, 7))

    def test_engine_a_c8_n1_to_11_woodall_regime(self) -> None:
        res = mod.solve_even_cycle_engine_a(8, mod.EXPECTED_EX_C8_N1_19[:11])
        self.assertEqual(res["ex"], mod.EXPECTED_EX_C8_N1_19[:11])
        self.assertEqual(res["ng"], mod.EXPECTED_NG_C8_N1_19[:11])

    def test_engine_b_independent_degree_symmetry_breaking(self) -> None:
        ex_c6_b = mod.solve_even_cycle_engine_b(6, 9)
        self.assertEqual(ex_c6_b, mod.A402872_EX_C6_N1_17[:9])
        ex_c8_b = mod.solve_even_cycle_engine_b(8, 8)
        self.assertEqual(ex_c8_b, mod.EXPECTED_EX_C8_N1_19[:8])

    def test_universal_chorded_ring_and_kirchhoff_kemeny_inversion(self) -> None:
        phase = mod.verify_phase_transitions_and_spectral_inversions()
        self.assertEqual(len(phase["ring_checks"]), 5)
        nv16, edges16 = mod.build_chorded_ring_r_kr(3, 5)
        self.assertEqual(nv16, 16)
        self.assertEqual(len(edges16), 37)
        self.assertTrue(mod.is_two_vertex_connected(16, edges16))
        self.assertFalse(mod.has_cycle_bruteforce_oracle(16, edges16, 6))
        self.assertEqual(phase["n10_classes"]["barbell"]["R_tot"], str(Fraction(49, 1)))
        self.assertEqual(phase["n10_classes"]["barbell"]["Kemeny"], str(Fraction(4253, 210)))
        self.assertEqual(phase["n15_tie_inversion"]["ring_R34_33e"]["R_tot"], "35743/492")
        self.assertEqual(phase["n16_breakout_inversion"]["unique_ring_R3_37e"]["R_tot"], "10486/135")
        self.assertEqual(phase["n16_breakout_inversion"]["unique_ring_R3_37e"]["Kemeny"], "23789/1110")


if __name__ == "__main__":
    unittest.main()
