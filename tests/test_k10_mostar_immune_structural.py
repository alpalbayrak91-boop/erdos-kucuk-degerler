"""Unit tests for KONU-10 Structural Classification of Mostar-Braess-Immune Trees."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))

from k10_mostar_immune_structural import (
    EXPECTED_IMM_DIAM2_N3_TO_20,
    EXPECTED_IMM_DIAM3_N3_TO_20,
    EXPECTED_IMM_DIAM4_N3_TO_20,
    EXPECTED_IMM_DIAM5_N3_TO_20,
    EXPECTED_IMM_TOTAL_N3_TO_20,
    build_diam4_tree,
    build_diam5_tree,
    count_immune_by_diameter,
    is_mostar_immune_tree,
    mostar_immune_s3_cone_gate_bps,
)


class TestMostarImmuneStructural(unittest.TestCase):
    def test_pure_ast_gate_zero_co_names(self):
        self.assertEqual(mostar_immune_s3_cone_gate_bps.__code__.co_names, ())
        self.assertEqual(mostar_immune_s3_cone_gate_bps(6, 5, 3), 10000)
        self.assertEqual(mostar_immune_s3_cone_gate_bps(7, 5, 3), 0)
        self.assertEqual(mostar_immune_s3_cone_gate_bps(4, 3, 1), 0)

    def test_s3_quadratic_cone_all_immune(self):
        for c in range(2, 9):
            for b in range(c, 2 * c + 1):
                for a in range(b, 2 * c + 1):
                    self.assertEqual(mostar_immune_s3_cone_gate_bps(a, b, c), 10000)
                    n, edges = build_diam4_tree((a, b, c))
                    self.assertTrue(is_mostar_immune_tree(n, edges))

    def test_bicentered_diam5_infinite_family(self):
        for q in range(3, 8):
            for p in (q, q + 1):
                n, edges = build_diam5_tree((p, q), (p, q))
                self.assertTrue(is_mostar_immune_tree(n, edges))

    def test_exact_counts_n3_to_18(self):
        for idx, n in enumerate(range(3, 19)):
            row = count_immune_by_diameter(n)
            self.assertEqual(row["d2"], EXPECTED_IMM_DIAM2_N3_TO_20[idx])
            self.assertEqual(row["d3"], EXPECTED_IMM_DIAM3_N3_TO_20[idx])
            self.assertEqual(row["d4"], EXPECTED_IMM_DIAM4_N3_TO_20[idx])
            self.assertEqual(row["d5"], EXPECTED_IMM_DIAM5_N3_TO_20[idx])
            self.assertEqual(row["total"], EXPECTED_IMM_TOTAL_N3_TO_20[idx])


if __name__ == "__main__":
    unittest.main()
