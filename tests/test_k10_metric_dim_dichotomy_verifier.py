import unittest
from tools.k10_metric_dim_dichotomy_verifier import (
    N9_DROP2_CHORD,
    N9_DROP2_TREE,
    exact_metric_dim,
    is_resolving_set,
    verify_total_chord_accounting,
)


class TestMetricDimDichotomy(unittest.TestCase):
    def test_total_chord_accounting_n3_to_12(self):
        self.assertTrue(verify_total_chord_accounting())

    def test_n9_drop2_witness_exact(self):
        self.assertEqual(exact_metric_dim(9, N9_DROP2_TREE), 4)
        self.assertEqual(exact_metric_dim(9, N9_DROP2_TREE + [N9_DROP2_CHORD]), 2)
        self.assertTrue(is_resolving_set(9, N9_DROP2_TREE + [N9_DROP2_CHORD], [3, 7]))

    def test_n9_all_nine_leaf_chords_drop_by_two(self):
        left_leaves = [2, 3, 4]
        right_leaves = [6, 7, 8]
        count = 0
        for u in left_leaves:
            for v in right_leaves:
                if exact_metric_dim(9, N9_DROP2_TREE + [(u, v)]) == 2:
                    count += 1
        self.assertEqual(count, 9)


if __name__ == "__main__":
    unittest.main()
