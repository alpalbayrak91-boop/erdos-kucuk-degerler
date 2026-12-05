import unittest

from tools.k10_hardcore_blockade_paradox_trees import (
    A000055,
    broom_graph,
    brute_indep,
    precompute_bfs,
    run_census,
    star_graph,
    tree_indep_dp_fast,
)


class TestHardCoreBlockadeParadoxTrees(unittest.TestCase):
    def test_broom_closed_form_and_onset(self) -> None:
        for k in range(2, 13):
            adj = broom_graph(k)
            parent, rev_order = precompute_bfs(adj)
            Z, Zp = tree_indep_dp_fast(len(adj), parent, rev_order)
            expected_Z = 3 * (1 << (k - 1)) + 2
            expected_Zp = (3 * k + 1) * (1 << (k - 2)) + 3
            self.assertEqual(Z, expected_Z)
            self.assertEqual(Zp, expected_Zp)
            Zuv, Zpuv = tree_indep_dp_fast(len(adj), parent, rev_order, 0, k + 1)
            self.assertEqual((Zuv, Zpuv), (1, 2))
            is_paradox = Zpuv * Z < Zp * Zuv
            self.assertEqual(is_paradox, k >= 4)

    def test_star_always_paradox_free(self) -> None:
        for m in range(2, 13):
            adj = star_graph(m)
            parent, rev_order = precompute_bfs(adj)
            Z, Zp = tree_indep_dp_fast(len(adj), parent, rev_order)
            self.assertEqual(Z, (1 << m) + 1)
            self.assertEqual(Zp, m * (1 << (m - 1)) + 1)
            Zuv, Zpuv = tree_indep_dp_fast(len(adj), parent, rev_order, 1, 2)
            self.assertGreater(Zpuv * Z, Zp * Zuv)

    def test_onset_n6_witness_brute_force(self) -> None:
        adj = broom_graph(4)
        Z, Zp = brute_indep(adj)
        Z2, Zp2 = brute_indep(adj, (0, 5))
        self.assertEqual((Z, Zp), (26, 55))
        self.assertEqual((Z2, Zp2), (25, 53))
        self.assertGreater(Zp2 * Z, Zp * Z2)

    def test_census_n3_to_11_exact(self) -> None:
        res = run_census(11)
        self.assertEqual(res["brute_force_chord_checks_n3_8"], 733)
        self.assertEqual(res["total_trees_a000055"], [A000055[n] for n in range(3, 12)])
        self.assertEqual(res["hcb_paradox_trees"], [0, 0, 0, 1, 4, 12, 30, 74, 185])
        self.assertEqual(res["hcb_paradox_free_trees"], [1, 2, 3, 5, 7, 11, 17, 32, 50])
        self.assertEqual(res["hcb_paradox_chords"], [0, 0, 0, 1, 5, 23, 78, 257, 788])
        self.assertEqual(res["hcb_neutral_chords"], [0, 0, 0, 0, 0, 2, 1, 7, 7])


if __name__ == "__main__":
    unittest.main()
