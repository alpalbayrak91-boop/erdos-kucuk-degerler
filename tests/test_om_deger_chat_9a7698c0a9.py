#!/usr/bin/env python3
"""`-O`-safe unittest suite for OM-DEGER-chat-9a7698c0a9 (Erdos Problem 301)."""

import importlib.util
import os
import unittest
from fractions import Fraction


def _load_verifier():
    here = os.path.dirname(os.path.abspath(__file__))
    candidates = [
        os.path.join(here, "verify_om_deger_chat_9a7698c0a9.py"),
        os.path.join(here, "..", "tools", "verify_om_deger_chat_9a7698c0a9.py"),
    ]
    for path in candidates:
        if os.path.isfile(path):
            spec = importlib.util.spec_from_file_location("verify_om_deger_chat_9a7698c0a9", path)
            if spec is not None and spec.loader is not None:
                module = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(module)
                return module
    raise FileNotFoundError("verify_om_deger_chat_9a7698c0a9.py not found")


mod = _load_verifier()


class TestOM73Erdos301Audit(unittest.TestCase):
    def test_01_h3_arithmetic_and_zero_counterexample(self) -> None:
        N, a, b, c = 1, 1, 0, 0
        self.assertTrue(N < 2 * a and b <= N and c <= N)
        self.assertFalse(b * c < a * (b + c))
        for N in range(1, 26):
            for a in range(N // 2 + 1, N + 1):
                for b in range(1, N + 1):
                    for c in range(1, N + 1):
                        self.assertLess(b * c, a * (b + c))

    def test_02_h1_f_1_36_and_n60_small9_relations(self) -> None:
        f36 = mod.solve_exact_f_prefix(36)
        self.assertEqual(f36, mod.OEIS_A390394_1_63[:36])
        all60, min60, dist60 = mod.enumerate_relations_exact(60, 9)
        self.assertEqual(len(all60), 5177)
        self.assertEqual(len(min60), 1031)
        self.assertEqual(dist60, {3: 31, 4: 68, 5: 109, 6: 154, 7: 187, 8: 230, 9: 252})

    def test_03_m5_non_minimality_refutation_up_to_48(self) -> None:
        expected_pairs = [
            (6, 2, 1),
            (30, 324, 58),
            (40, 2189, 186),
            (42, 3820, 259),
            (46, 6989, 363),
            (48, 12427, 471),
        ]
        for n_val, exp_all, exp_min in expected_pairs:
            all_r, min_r, dist_r = mod.enumerate_relations_exact(n_val, 64)
            self.assertEqual(len(all_r), exp_all)
            self.assertEqual(len(min_r), exp_min)
            if n_val == 48:
                self.assertEqual(dist_r, mod.MIN_DIST_N48_EXACT)

    def test_04_h2_divisor_box_and_m2_lp_gap(self) -> None:
        self.assertEqual(mod.solve_divisor_box_exact(12)["UB"], Fraction(25, 28))
        self.assertEqual(mod.solve_divisor_box_exact(60)["UB"], Fraction(145, 168))
        self.assertEqual(mod.solve_divisor_box_exact(720)["UB"], Fraction(667, 806))
        self.assertEqual(Fraction(667, 806) - Fraction(839, 1040), Fraction(671, 32240))
        self.assertEqual(Fraction(667, 806) - Fraction(7759, 9672), Fraction(245, 9672))

    def test_05_m4_padic_constants_and_minmax_45_48(self) -> None:
        m4 = mod.compute_m4_constants_exact()
        self.assertEqual(m4["C_42"], Fraction(63609165, 63556064))
        self.assertEqual(m4["C_inact_42"], Fraction(1362368127, 2224462240))
        mm = mod.verify_minmax_witnesses_45_48()
        self.assertEqual(mm, {45: 30, 46: 31, 47: 32, 48: 32})

    def test_06_m3_179_240_audit(self) -> None:
        m3 = mod.verify_m3_179_240_and_marginals()
        self.assertEqual(m3["bound"], "179/240")
        self.assertEqual(m3["gp_generic"][3][1], "5")
        self.assertGreater(m3["off_diag"][200], 1e33)


if __name__ == "__main__":
    unittest.main()
