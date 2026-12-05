import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "tools")))

from konu12_naples_oeis_neon_n9_and_egf_20261205 import (
    compute_asymptotic_decay_rate,
    compute_e_bitmask_dp,
    compute_e_via_exp_transform,
    compute_f_e_b_poly,
)


class TestNaplesOeisNeonAndEgf(unittest.TestCase):
    def test_exact_recurrence_matches_bitmask_dp_n1_to_10(self):
        _, E, _ = compute_f_e_b_poly(10)
        for n in range(1, 11):
            self.assertEqual(E[n], compute_e_bitmask_dp(n), f"mismatch at n={n}")

    def test_exp_transform_identity_n0_to_20(self):
        F, E, _ = compute_f_e_b_poly(20)
        self.assertEqual(E, compute_e_via_exp_transform(F))

    def test_known_terms_and_partition(self):
        F, E, B = compute_f_e_b_poly(15)
        self.assertEqual(F[:10], [1, 1, 2, 8, 50, 426, 4606, 60418, 932282, 16547562])
        self.assertEqual(
            E[1:15],
            [
                1, 3, 15, 107, 997, 11503, 158531, 2543355,
                46588833, 959845623, 21975642711, 553649507883,
                15224100231357, 453768102477567,
            ],
        )
        self.assertEqual(
            B[:14],
            [
                0, 0, 1, 18, 299, 5304, 103613, 2239614,
                53411167, 1398102068, 39941721513, 1238510886154,
                41469812143939, 1492426965881808,
            ],
        )
        for n in range(1, 16):
            self.assertEqual(E[n] + B[n - 1], (n + 1) ** (n - 1))

    def test_majority_phase_transition_and_asymptotic_decay(self):
        _, _, B = compute_f_e_b_poly(10)
        self.assertLess(2 * B[7], 9 ** 7)
        self.assertGreater(2 * B[8], 10 ** 8)
        asymp = compute_asymptotic_decay_rate()
        self.assertAlmostEqual(asymp["y_star"], 2.34090414382, places=7)
        self.assertAlmostEqual(asymp["rho"], 0.42718536880, places=7)
        self.assertAlmostEqual(asymp["decay_base_y_star_over_e"], 0.86117050826, places=7)
        self.assertLess(asymp["decay_base_y_star_over_e"], 1.0)


if __name__ == "__main__":
    unittest.main()
