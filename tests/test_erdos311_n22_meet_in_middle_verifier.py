import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.erdos311_n22_meet_in_middle_verifier import (
    CANONICAL_E311_N1_TO_22,
    compute_erdos311_exact,
    verify_all_n1_to_22,
)


class TestErdos311PhaseTransition(unittest.TestCase):
    def test_exact_mitm_n1_to_18_unit_fractions(self) -> None:
        for n_val in range(1, 19):
            res = compute_erdos311_exact(n_val)
            self.assertEqual(res["reduced_num"], 1, f"N={n_val} expected unit fraction")
            self.assertGreaterEqual(int(res["scaled_num"]), 1)

    def test_n19_first_non_unit_fraction_phase_transition(self) -> None:
        res18 = compute_erdos311_exact(18)
        res19 = compute_erdos311_exact(19)
        self.assertEqual(res18["reduced_num"], 1)
        self.assertEqual(res18["reduced_den"], 30940)
        self.assertEqual(res19["reduced_num"], 5)
        self.assertEqual(res19["reduced_den"], 298452)
        self.assertLess(Fraction(5, 298452), Fraction(1, 30940))

    def test_all_canonical_witnesses_n1_to_22_and_zero_chr36(self) -> None:
        summary = verify_all_n1_to_22(max_exact_n=19)
        self.assertEqual(summary["first_non_unit_n"], 19)
        self.assertEqual(summary["n19_fraction"], "5/298452")
        self.assertEqual(summary["n22_fraction"], "23/17907120")
        self.assertEqual(summary["chr36_count"], 0)
        self.assertEqual(len(CANONICAL_E311_N1_TO_22), 22)


if __name__ == "__main__":
    unittest.main()
