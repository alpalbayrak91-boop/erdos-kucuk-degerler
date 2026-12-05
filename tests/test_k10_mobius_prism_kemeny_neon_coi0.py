"""Unit tests for COI=0 Neon verifier of Mobius ladder M_{2n} vs prism Y_n Kemeny constants."""
from fractions import Fraction
import sys
from pathlib import Path
import unittest

TOOLS_DIR = Path(__file__).resolve().parents[1] / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import k10_mobius_prism_kemeny_neon_coi0_verifier as mod  # noqa: E402


class TestMobiusPrismKemenyNeonCOI0(unittest.TestCase):
    def test_exact_candidate_terms_n3_to_13(self) -> None:
        res = mod.verify_all(mfpt_max_n=13, closed_max_n=20)
        expected_num = [9, 201, 227, 725, 1481, 8799, 945, 24189, 45139, 249353, 226987]
        expected_den = [2, 28, 22, 52, 82, 388, 34, 724, 1142, 5404, 4262]
        self.assertEqual(res["nums_m"][:11], expected_num)
        self.assertEqual(res["dens_m"][:11], expected_den)

    def test_n9_denominator_cancellation_reason(self) -> None:
        t_seq, u_seq = mod.cheb_sequences(12)
        # n = 9 = 2*4 + 1 => U_4(2) - U_3(2) = 209 - 56 = 153 = 9 * 17
        self.assertEqual(u_seq[4] - u_seq[3], 153)
        km9 = mod.kemeny_mobius_parity_factored(9, t_seq, u_seq)
        self.assertEqual(km9, Fraction(945, 34))

    def test_extension_n14_to_20(self) -> None:
        res = mod.verify_all(mfpt_max_n=14, closed_max_n=20)
        self.assertEqual(
            res["nums_m"][11:18],
            [613857, 365787, 5841279, 5148017, 13530929, 23584139, 122730633],
        )
        self.assertEqual(
            res["dens_m"][11:18],
            [10084, 5302, 75268, 59362, 140452, 221542, 1048348],
        )


if __name__ == "__main__":
    unittest.main()
