import unittest
from tools.konu10_exact_controllability_braess_trees import (
    A000055,
    forest_charpoly,
    free_trees,
    max_root_mult,
    run_braess_census,
    run_tree_census,
    subdivided_star_adj,
    verify_faddeev_parity,
    verify_jump2_witness,
)


class TestExactControllabilityBraessTrees(unittest.TestCase):
    def test_a000055_counts_up_to_12(self) -> None:
        for n in range(1, 13):
            self.assertEqual(len(free_trees(n)), A000055[n])

    def test_faddeev_leverrier_parity_n3_to_n8(self) -> None:
        trees, chords = verify_faddeev_parity(8)
        self.assertEqual(trees, 46)
        self.assertEqual(chords, 733)

    def test_subdivided_star_linear_deficit(self) -> None:
        for k in range(3, 9):
            p = forest_charpoly(subdivided_star_adj(k), 0)
            nd, eta, nz = max_root_mult(p)
            self.assertEqual(eta, 1)
            self.assertEqual(nz, k - 1)
            self.assertEqual(nd - max(1, eta), k - 2)

    def test_minimal_rank2_ceiling_jump2_witness(self) -> None:
        w = verify_jump2_witness()
        self.assertEqual(w["n"], 7)
        self.assertEqual(w["N_D_T"], 1)
        self.assertEqual(w["N_D_Te"], 3)
        self.assertEqual(w["delta_N_D"], 2)

    def test_exact_sequences_n1_to_10(self) -> None:
        t_rows = run_tree_census(10)
        self.assertEqual([r["simple_nd1"] for r in t_rows], [1, 1, 1, 1, 2, 2, 5, 4, 18, 11])
        self.assertEqual([r["nz_deficit"] for r in t_rows], [0, 0, 0, 0, 0, 0, 1, 1, 2, 4])
        b_rows = run_braess_census(10)
        self.assertEqual([r["cb_trees"] for r in b_rows], [1, 1, 1, 2, 5, 7, 19, 39])
        self.assertEqual([r["cbf_trees"] for r in b_rows], [0, 1, 2, 4, 6, 16, 28, 67])


if __name__ == "__main__":
    unittest.main()
