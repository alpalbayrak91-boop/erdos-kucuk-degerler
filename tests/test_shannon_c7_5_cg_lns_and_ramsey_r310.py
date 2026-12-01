"""Stdlib-only unit tests for STRAT-9E2042626C Shannon C_7^5 CG cuts and Ramsey R(3,10) verifier."""
import unittest

from tools.shannon_c7_5_cg_lns_and_ramsey_r310 import (
    N_C7_5,
    are_adjacent_c7_5,
    build_circulant_edges,
    collect_cg_fiber_and_torus_cuts,
    count_triangles,
    edges_to_bitmasks,
    int_to_tuple,
    max_independent_set_exact,
    tuple_to_int,
    verify_independent_set_c7_5,
    verify_ramsey_3_10,
)


class TestStrat9E2042626C(unittest.TestCase):
    def test_c7_5_encoding_and_adjacency(self):
        for idx in (0, 1, 7, 343, 16806):
            self.assertEqual(tuple_to_int(int_to_tuple(idx)), idx)
        u = tuple_to_int((0, 0, 0, 0, 0))
        v_adj = tuple_to_int((1, 6, 0, 1, 6))
        v_ind = tuple_to_int((1, 6, 2, 1, 6))
        self.assertTrue(are_adjacent_c7_5(u, v_adj))
        self.assertFalse(are_adjacent_c7_5(u, v_ind))
        self.assertFalse(verify_independent_set_c7_5([u, v_adj])["valid"])
        self.assertTrue(verify_independent_set_c7_5([u, v_ind])["valid"])

    def test_cg_fiber_and_torus_cuts_nonempty(self):
        cands = [tuple_to_int((0, 0, 0, a, b)) for a in range(7) for b in range(7)]
        fibers, tori = collect_cg_fiber_and_torus_cuts(cands)
        self.assertEqual(len(fibers), 14)
        self.assertEqual(len(tori), 1)
        self.assertEqual(len(tori[0]), 49)

    def test_ramsey_r310_n38_circulant_exact_verification(self):
        edges38 = build_circulant_edges(38, (1, 3, 5, 12, 19))
        ver = verify_ramsey_3_10(38, edges38)
        self.assertTrue(ver["valid"])
        self.assertEqual(ver["triangles"], 0)
        self.assertEqual(ver["alpha"], 9)
        self.assertEqual(ver["num_edges"], 171)
        self.assertEqual(ver["proves_lower_bound"], 39)

    def test_ramsey_petersen_and_k3(self):
        adj_k3 = edges_to_bitmasks(3, [(0, 1), (1, 2), (0, 2)])
        self.assertEqual(count_triangles(adj_k3), 1)
        petersen = [
            (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
            (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
            (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
        ]
        alpha, _ = max_independent_set_exact(edges_to_bitmasks(10, petersen))
        self.assertEqual(alpha, 4)


if __name__ == "__main__":
    unittest.main()
