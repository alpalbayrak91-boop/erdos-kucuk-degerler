#!/usr/bin/env python3
"""Unittest suite for KONU-4 Erdos #282 & #929 Vendi AST operators and Lean parity."""
from __future__ import annotations

import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parents[1]
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from tools.konu4_erdos282_929_vendi_ast_operators import (
    audit_lean_decl_axiom_parity,
    compute_erdos282_odd_tables,
    op_distinct_odd_lazy_cancel_greedy,
    op_fibonacci_unrestricted_greedy,
    op_odd_quotient_bitmask_cover,
    op_primorial_run_spectrum_sieve,
    op_pure_ast_6ring_zero_conames,
    op_schur_vendi_diversity_auditor,
)


class TestKonu4Erdos282And929VendiAstOperators(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.r929 = op_primorial_run_spectrum_sieve(19)
        cls.r929_bit = op_odd_quotient_bitmask_cover(23)
        cls.r282_tables = compute_erdos282_odd_tables(61)

    def test_01_erdos929_dual_algorithm_parity_and_s_table(self) -> None:
        self.assertEqual(self.r929["max_k"], 33)
        self.assertEqual(self.r929_bit["max_k"], 39)
        self.assertEqual(self.r929["S"], self.r929_bit["S"][:33])
        expected_s_prefix = [2, 3, 3, 5, 5, 7, 7, 7, 7, 11, 11, 11, 11, 13]
        self.assertEqual(self.r929["S"][:14], expected_s_prefix)
        self.assertEqual(self.r929_bit["S"][33:39], [23, 23, 23, 23, 23, 23])

    def test_02_erdos929_c_sequence_palindromic_evenness_and_convexity(self) -> None:
        expected_c = [
            1, 2, 1, 4, 2, 12, 8, 4, 2, 24, 14, 4, 2,
            72, 50, 28, 18, 8, 6, 4, 2, 48, 26, 4, 2,
            240, 146, 52, 30, 8, 6, 4, 2,
        ]
        self.assertEqual(self.r929["C_929"], expected_c)
        for k_idx, val in enumerate(expected_c, start=1):
            if k_idx in (1, 3):
                self.assertEqual(val % 2, 1)
            else:
                self.assertEqual(val % 2, 0)
        # Verify discrete second difference convexity on p=13 plateau (k=14..21)
        spec13 = self.r929["plateau_spectra"][13]
        c13 = [
            sum((length - k + 1) * mult for length, mult in spec13.items() if length >= k)
            for k in range(14, 24)
        ]
        for idx, k in enumerate(range(14, 22)):
            sec_diff = c13[idx] - 2 * c13[idx + 1] + c13[idx + 2]
            self.assertEqual(sec_diff, spec13.get(k, 0))
            self.assertGreaterEqual(sec_diff, 0)

    def test_03_erdos929_nonmonotonic_witness_resets_and_k33_twins(self) -> None:
        n_min = self.r929["n_min"]
        self.assertEqual(n_min[11], 113)   # k=12
        self.assertEqual(n_min[12], 113)   # k=13
        self.assertEqual(n_min[13], 1)     # k=14 non-monotonic drop 113 -> 1
        self.assertEqual(n_min[15], 2183)  # k=16
        self.assertEqual(n_min[24], 217127)  # k=25
        self.assertEqual(n_min[25], 60043)   # k=26 non-monotonic drop 217127 -> 60043
        self.assertEqual(n_min[32], 60043)   # k=33 minimal witness
        self.assertEqual(60043 + 9639613 + 34, 9699690)

    def test_04_erdos282_fibonacci_unrestricted_monotone_descent(self) -> None:
        for a in range(1, 18):
            for b in range(a + 1, 19):
                res = op_fibonacci_unrestricted_greedy(a, b)
                self.assertTrue(res["strictly_increasing_dens"])
                nums = res["unreduced_numerators"]
                for i in range(len(nums) - 1):
                    self.assertGreater(nums[i], nums[i + 1])
                total = sum(Fraction(1, d) for d in res["denominators"])
                self.assertEqual(total, Fraction(a, b))

    def test_05_erdos282_odd_greedy_collision_and_numerator_climb(self) -> None:
        r23 = op_distinct_odd_lazy_cancel_greedy(2, 3)
        self.assertTrue(r23["terminated"])
        self.assertEqual(r23["denominators"], [3, 5, 9, 45])
        self.assertEqual(r23["used_collisions"], 1)
        self.assertEqual(sum(Fraction(1, d) for d in r23["denominators"]), Fraction(2, 3))

        r35 = op_distinct_odd_lazy_cancel_greedy(3, 5)
        self.assertEqual(r35["denominators"], [3, 5, 15])
        self.assertEqual(r35["numerators"], [3, 4, 1, 0])
        self.assertEqual(r35["peak_numerator"], 4)

    def test_06_erdos282_odd_tables_exact_values(self) -> None:
        expected_t = [
            4, 6, 6, 8, 8, 12, 10, 10, 10, 9,
            12, 10, 10, 14, 12, 10, 10, 12, 12, 14,
            12, 10, 13, 10, 16, 17, 11, 12, 15, 14,
        ]
        expected_p = [
            2, 13, 34, 67, 422, 2021, 404, 3709, 4553, 257,
            6241, 1417, 1058, 21829, 17606,
        ]
        self.assertEqual(self.r282_tables["T_odd_3_to_61"], expected_t)
        self.assertEqual(self.r282_tables["N_peak_3_to_31"], expected_p)

    def test_07_pure_ast_6ring_zero_conames_and_supermodularity(self) -> None:
        self.assertEqual(op_pure_ast_6ring_zero_conames.__code__.co_names, ())
        self.assertEqual(op_pure_ast_6ring_zero_conames(True, 80, 80, 80, 80, 80), -32000)
        self.assertEqual(op_pure_ast_6ring_zero_conames(80.5, 80, 80, 80, 80, 80), -34000)
        self.assertEqual(op_pure_ast_6ring_zero_conames(59, 80, 80, 80, 80, 80), -30000)
        self.assertEqual(op_pure_ast_6ring_zero_conames(101, 80, 80, 80, 80, 80), -30000)
        self.assertEqual(op_pure_ast_6ring_zero_conames(60, 60, 60, 60, 60, 60), 34200)
        self.assertEqual(op_pure_ast_6ring_zero_conames(80, 80, 80, 80, 80, 80), 84600)
        self.assertEqual(op_pure_ast_6ring_zero_conames(100, 100, 100, 100, 100, 100), 144600)
        # Adjacent mixed Hessian = +2 bps, non-adjacent (0, 2) = 0 bps
        g00 = op_pure_ast_6ring_zero_conames(75, 82, 70, 85, 90, 68)
        g10 = op_pure_ast_6ring_zero_conames(76, 82, 70, 85, 90, 68)
        g01 = op_pure_ast_6ring_zero_conames(75, 83, 70, 85, 90, 68)
        g11 = op_pure_ast_6ring_zero_conames(76, 83, 70, 85, 90, 68)
        self.assertEqual(g11 - g10 - g01 + g00, 2)
        h01 = op_pure_ast_6ring_zero_conames(75, 82, 71, 85, 90, 68)
        h11 = op_pure_ast_6ring_zero_conames(76, 82, 71, 85, 90, 68)
        self.assertEqual(h11 - g10 - h01 + g00, 0)

    def test_08_vendi_diversity_gate_above_konu4_thresholds(self) -> None:
        vendi = op_schur_vendi_diversity_auditor()
        self.assertEqual(vendi["operator_count"], 6)
        self.assertGreaterEqual(vendi["vs1"], 3.0)
        self.assertGreaterEqual(vendi["qvs2"], 2.5)
        self.assertGreater(vendi["min_loo_vas2"], 0.0)

    def test_09_lean_decl_axiom_parity_and_zero_chr36(self) -> None:
        lean_pure = ROOT_DIR / "formal" / "Erdos282_929_GreedyAndPalindromicParitySoundness.lean"
        if lean_pure.exists():
            par = audit_lean_decl_axiom_parity(lean_pure)
            self.assertEqual(par["theorem_count"], 14)
            self.assertTrue(par["exact_1to1_match"])
            self.assertNotIn(chr(36), lean_pure.read_text(encoding="utf-8"))
        lean_up = ROOT_DIR / "formal" / "Erdos282VariantsFibonacciProof.lean"
        if lean_up.exists():
            self.assertNotIn(chr(36), lean_up.read_text(encoding="utf-8"))
        mod_path = ROOT_DIR / "tools" / "konu4_erdos282_929_vendi_ast_operators.py"
        self.assertNotIn(chr(36), mod_path.read_text(encoding="utf-8"))
        self.assertNotIn(chr(36), Path(__file__).resolve().read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
