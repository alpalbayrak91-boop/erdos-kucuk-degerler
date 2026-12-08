import unittest
from tools.k10_edge_metric_dim_dichotomy_verifier import (
    N11_DIM_GT_EDIM_CHORD,
    N11_DIM_GT_EDIM_TREE,
    N12_EDIM_DROP2_CHORD,
    N12_EDIM_DROP2_TREE,
    exact_dim_and_edim,
    verify_chord_accounting_n3_to_11,
)


class TestEdgeMetricDimDichotomy(unittest.TestCase):
    def test_chord_accounting_n3_to_11(self):
        self.assertTrue(verify_chord_accounting_n3_to_11())

    def test_n11_minimal_dim_gt_edim_witness(self):
        self.assertEqual(exact_dim_and_edim(11, N11_DIM_GT_EDIM_TREE), (3, 3))
        self.assertEqual(
            exact_dim_and_edim(11, N11_DIM_GT_EDIM_TREE + [N11_DIM_GT_EDIM_CHORD]),
            (3, 2),
        )

    def test_n12_minimal_edim_drop2_witness(self):
        self.assertEqual(exact_dim_and_edim(12, N12_EDIM_DROP2_TREE), (5, 5))
        self.assertEqual(
            exact_dim_and_edim(12, N12_EDIM_DROP2_TREE + [N12_EDIM_DROP2_CHORD]),
            (3, 3),
        )


if __name__ == "__main__":
    unittest.main()
