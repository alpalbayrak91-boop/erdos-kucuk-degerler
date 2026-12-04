import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))
from tools.erdos1076_6_4_n9_14_witnesses_and_bounds import (
    EXPECTED_COUNTS_6_4,
    RECORD_WITNESSES_6_4,
    build_z13_cyclic_26,
    katona_one_step_upper_bound,
    verify_bitmask_union,
    verify_subset_definition,
)


class TestErdos1076Family64(unittest.TestCase):
    def test_all_record_witnesses_doubly_valid(self) -> None:
        for n, expected in EXPECTED_COUNTS_6_4.items():
            ok_sub, count, reason = verify_subset_definition(n, RECORD_WITNESSES_6_4[n])
            ok_mask = verify_bitmask_union(n, RECORD_WITNESSES_6_4[n])
            self.assertTrue(ok_sub, f"subset check failed for n={n}: {reason}")
            self.assertTrue(ok_mask, f"bitmask union check failed for n={n}")
            self.assertEqual(count, expected)

    def test_z13_cyclic_construction_matches_n13_record(self) -> None:
        tr = build_z13_cyclic_26()
        self.assertEqual(len(tr), 26)
        self.assertEqual(tr, sorted(RECORD_WITNESSES_6_4[13]))
        ok_sub, count, _ = verify_subset_definition(13, tr)
        self.assertTrue(ok_sub)
        self.assertEqual(count, 26)

    def test_katona_double_counting_chain(self) -> None:
        # ex_3(11; 6, 4) = 16 implies ex_3(12; 6, 4) <= floor(12 * 16 / 9) = 21
        self.assertEqual(katona_one_step_upper_bound(12, 16), 21)
        # ex_3(12; 6, 4) = 21 implies ex_3(13; 6, 4) <= floor(13 * 21 / 10) = 27
        self.assertEqual(katona_one_step_upper_bound(13, 21), 27)
        # ex_3(13; 6, 4) = 26 implies ex_3(14; 6, 4) <= floor(14 * 26 / 11) = 33
        self.assertEqual(katona_one_step_upper_bound(14, 26), 33)

    def test_negative_pasch_violation_rejected(self) -> None:
        pasch = [[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]]
        ok_sub, _, _ = verify_subset_definition(6, pasch)
        ok_mask = verify_bitmask_union(6, pasch)
        self.assertFalse(ok_sub)
        self.assertFalse(ok_mask)


if __name__ == "__main__":
    unittest.main()
