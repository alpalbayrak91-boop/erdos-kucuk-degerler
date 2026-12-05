"""Unit tests for Augmented Zagreb Index (AZI) exact 137/64 ring-closure gap."""
from fractions import Fraction
import unittest

from tools.azi_ring_closure_exact_gap import (
    azi_edge,
    azi_index,
    azi_ring_closure_delta,
    enumerate_azi_tight_trees,
    has_tight_137_64_chord,
)


class TestAziRingClosureExactGap(unittest.TestCase):
    def test_p5_exact_137_64_witness(self) -> None:
        # P_5: 0-1-2-3-4; adding chord (1, 3) attains exact Delta AZI = 137/64
        adj = [[1], [0, 2], [1, 3], [2, 4], [3]]
        delta = azi_ring_closure_delta(adj, 1, 3)
        self.assertEqual(delta, Fraction(137, 64))
        adj_plus = [[1], [0, 2, 3], [1, 3], [1, 2, 4], [3]]
        self.assertEqual(azi_index(adj_plus) - azi_index(adj), Fraction(137, 64))
        self.assertTrue(has_tight_137_64_chord(adj))

    def test_deg2_neutrality_and_deg_ge3_increase(self) -> None:
        for d in range(1, 25):
            self.assertEqual(azi_edge(d, 2), Fraction(8))
            self.assertEqual(azi_edge(d + 1, 2), Fraction(8))
        for a in range(1, 15):
            for b in range(3, 15):
                self.assertGreater(azi_edge(a + 1, b), azi_edge(a, b))

    def test_exact_enumeration_n4_to_n12(self) -> None:
        res = enumerate_azi_tight_trees(max_n=12, verify_exact_up_to=10)
        seq_all = [res[n]["tight_137_64"] for n in range(4, 13)]
        seq_alk = [res[n]["alkane_tight_137_64"] for n in range(4, 13)]
        self.assertEqual(seq_all, [0, 1, 1, 1, 2, 4, 10, 23, 59])
        self.assertEqual(seq_alk, [0, 1, 1, 1, 2, 4, 9, 20, 48])

    def test_non_tree_connected_graphs_preserve_137_64_gap(self) -> None:
        # Unicyclic C_3 with two pendant paths of length 2 attached to two cycle vertices
        # 0-1-2-0, 0-3-4, 1-5-6 -> connecting 3 and 5 gives 137/64? No, deg(0)=3, deg(1)=3 -> > 137/64
        adj = [[1, 2, 3], [0, 2, 5], [0, 1], [0, 4], [3], [1, 6], [5]]
        self.assertFalse(has_tight_137_64_chord(adj))
        self.assertGreater(azi_ring_closure_delta(adj, 3, 5), Fraction(137, 64))


if __name__ == "__main__":
    unittest.main()
