"""Unit tests for Symmetric Division Deg Index (SDD) ring-closure paradox."""
from fractions import Fraction
import unittest

from tools.sdd_ring_closure_paradox import (
    enumerate_sdd_ring_closure,
    sdd_index,
    sdd_ring_closure_delta,
)


class TestSddRingClosureParadox(unittest.TestCase):
    def test_star_k13_paradox_exact(self) -> None:
        # K_{1,3}: center 0, leaves 1, 2, 3 -> connecting leaves (1, 2) gives -1/3
        adj = [[1, 2, 3], [0], [0], [0]]
        delta = sdd_ring_closure_delta(adj, 1, 2)
        self.assertEqual(delta, Fraction(-1, 3))
        adj_plus = [[1, 2, 3], [0, 2], [0, 1], [0]]
        self.assertEqual(sdd_index(adj_plus) - sdd_index(adj), Fraction(-1, 3))

    def test_path_p6_all_chords_ge_one(self) -> None:
        adj = [[1], [0, 2], [1, 3], [2, 4], [3, 5], [4]]
        for u in range(6):
            for v in range(u + 1, 6):
                if v not in adj[u]:
                    self.assertGreaterEqual(sdd_ring_closure_delta(adj, u, v), Fraction(1))

    def test_leaf_pair_iff_criterion(self) -> None:
        # Double star S(a-1, b-1): center 0 (deg a), center 1 (deg b), edge (0,1)
        for a in range(2, 7):
            for b in range(a, 7):
                n = a + b
                adj = [[] for _ in range(n)]
                adj[0].append(1)
                adj[1].append(0)
                cur = 2
                u_leaf = cur
                for _ in range(a - 1):
                    adj[0].append(cur)
                    adj[cur].append(0)
                    cur += 1
                v_leaf = cur
                for _ in range(b - 1):
                    adj[1].append(cur)
                    adj[cur].append(1)
                    cur += 1
                d = sdd_ring_closure_delta(adj, u_leaf, v_leaf)
                self.assertEqual(d < 0, a + b >= 6)
                self.assertNotEqual(d, 0)

    def test_exact_enumeration_n4_to_n11(self) -> None:
        res = enumerate_sdd_ring_closure(max_n=11)
        self.assertEqual([res[n]["sdd_neg"] for n in range(4, 12)], [1, 2, 4, 8, 19, 40, 94, 214])
        self.assertEqual([res[n]["sdd_zero"] for n in range(4, 12)], [0, 0, 0, 0, 0, 0, 2, 4])
        self.assertEqual([res[n]["sdd_all_pos"] for n in range(4, 12)], [1, 1, 2, 3, 4, 7, 12, 21])


if __name__ == "__main__":
    unittest.main()
