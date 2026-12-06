#!/usr/bin/env python3
"""Unit tests for clean-room 1-Naples L1 displacement Carbon referee & bivariate suite."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from tools import carbon_naples_05056_bivariate_verifier as verifier


class TestCarbonNaples05056Bivariate(unittest.TestCase):
    def test_conservation_and_candidate_05056_terms(self) -> None:
        bf = verifier.engine1_bruteforce_census(max_n=6)
        self.assertEqual(bf['B'], [0, 0, 1, 18, 299, 5304])
        self.assertEqual(bf['E'], [1, 3, 15, 107, 997, 11503])
        self.assertEqual(bf['S'], [0, 0, 1, 19, 331, 6166])
        self.assertEqual(bf['T1'], [0, 0, 1, 17, 268, 4496])

    def test_four_engine_agreement_and_theorems(self) -> None:
        res = verifier.run_full_verification(dp_max_n=11, egf_max_n=20)
        self.assertEqual(res['status'], 'OK')
        self.assertEqual(res['verified_B_1_7'], [0, 0, 1, 18, 299, 5304, 103613])
        self.assertEqual(res['verified_E_1_7'], [1, 3, 15, 107, 997, 11503, 158531])
        self.assertEqual(
            res['T_nm3_near_max_4_to_dp'],
            [17, 30, 52, 91, 163, 300, 566, 1089],
        )

    def test_unique_extremal_avalanche_witness(self) -> None:
        for n in range(3, 9):
            prefs = (n - 1, n - 1) + tuple(range(n - 2, 0, -1))
            ok, disp0, disp1, b_cnt, _, _, last_back, spot_n_back = (
                verifier.simulate_classical_and_1naples(prefs)
            )
            self.assertTrue(ok)
            self.assertFalse(last_back)
            self.assertFalse(spot_n_back)
            self.assertEqual(b_cnt, n - 2)
            self.assertEqual(disp1 - disp0, 2 * (n - 2))

    def test_non_classical_pf_rejected(self) -> None:
        ok, *_ = verifier.simulate_classical_and_1naples((2, 3, 2))
        self.assertFalse(ok)
        ok2, *_ = verifier.simulate_classical_and_1naples((3, 3, 1))
        self.assertFalse(ok2)


if __name__ == '__main__':
    unittest.main()
