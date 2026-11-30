import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))

from tools.erdos_576_hypercube_turan_n11_verifier import (
    EX_Q3_1_TO_11,
    Q3_EDGES,
    U_576_UNLABELLED_1_TO_11,
    WITNESS_N8_23,
    WITNESS_N9_27,
    WITNESS_N10_31,
    WITNESS_N12_LB_41,
    WITNESSES_N11_35,
    contains_q3_bitmask,
    contains_q3_naive_injective,
    exhaustive_ex_q3_1_to_8,
)


class TestErdos576HypercubeTuranN11(unittest.TestCase):
    def test_q3_self_detection(self) -> None:
        self.assertTrue(contains_q3_bitmask(8, Q3_EDGES))
        self.assertTrue(contains_q3_naive_injective(8, Q3_EDGES))

    def test_exhaustive_ex_q3_1_to_8(self) -> None:
        self.assertEqual(tuple(exhaustive_ex_q3_1_to_8()), (0, 1, 3, 6, 10, 15, 21, 23))
        self.assertEqual(EX_Q3_1_TO_11, (0, 1, 3, 6, 10, 15, 21, 23, 27, 31, 35))
        self.assertEqual(U_576_UNLABELLED_1_TO_11, (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5))

    def test_dual_algorithm_extremals_8_9_10(self) -> None:
        for n, m, wit in ((8, 23, WITNESS_N8_23), (9, 27, WITNESS_N9_27), (10, 31, WITNESS_N10_31)):
            self.assertEqual(len(wit), m)
            self.assertFalse(contains_q3_bitmask(n, wit))
            self.assertFalse(contains_q3_naive_injective(n, wit))

    def test_five_extremal_witnesses_at_n11_35(self) -> None:
        self.assertEqual(len(WITNESSES_N11_35), 5)
        for wit in WITNESSES_N11_35:
            self.assertEqual(len(wit), 35)
            self.assertFalse(contains_q3_bitmask(11, wit))

    def test_n12_breakout_41_beats_linear_progression(self) -> None:
        self.assertEqual(len(WITNESS_N12_LB_41), 41)
        self.assertGreater(len(WITNESS_N12_LB_41), 4 * 12 - 9)
        self.assertFalse(contains_q3_bitmask(12, WITNESS_N12_LB_41))


if __name__ == "__main__":
    unittest.main()
