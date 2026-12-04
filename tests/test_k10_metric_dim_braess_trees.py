import unittest
from tools.k10_metric_dim_braess_trees import (
    VERIFIED_TABLE_N3_TO_13,
    all_unlabeled_trees,
    brute_metric_dim,
    has_resolving_set_of_size_le,
    tree_metric_dim_krr,
)


class TestMetricDimBraessTrees(unittest.TestCase):
    def test_krr_matches_brute_force_n3_to_9(self):
        for n in range(3, 10):
            ts = all_unlabeled_trees(n)
            self.assertEqual(len(ts), VERIFIED_TABLE_N3_TO_13[n]["trees"])
            dim_sum = 0
            for edges in ts:
                d_krr = tree_metric_dim_krr(n, edges)
                d_bf = brute_metric_dim(n, edges)
                self.assertEqual(d_krr, d_bf)
                dim_sum += d_krr
            self.assertEqual(dim_sum, VERIFIED_TABLE_N3_TO_13[n]["dim_sum"])

    def test_t6_branched_witness(self):
        edges = [(0, 1), (0, 2), (0, 3), (1, 4), (4, 5)]
        self.assertEqual(brute_metric_dim(6, edges), 2)
        self.assertEqual(brute_metric_dim(6, edges + [(0, 5)]), 3)
        self.assertFalse(has_resolving_set_of_size_le(6, edges + [(0, 5)], 2))
        self.assertTrue(has_resolving_set_of_size_le(6, edges + [(0, 5)], 3))

    def test_path_to_cycle_family(self):
        for n in range(3, 11):
            p_edges = [(i, i + 1) for i in range(n - 1)]
            c_edges = p_edges + [(0, n - 1)]
            self.assertEqual(brute_metric_dim(n, p_edges), 1)
            self.assertEqual(brute_metric_dim(n, c_edges), 2)


if __name__ == "__main__":
    unittest.main()
