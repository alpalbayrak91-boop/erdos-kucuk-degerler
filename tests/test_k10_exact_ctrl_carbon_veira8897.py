import unittest
from oeis_hakem.verify_k10_exact_ctrl_carbon_veira8897 import (
    A000055,
    exact_max_mult_z,
    faddeev_charpoly_exact,
    generate_free_trees_wrom,
    verify_braess_census,
    verify_tree_census,
)
from tools.konu10_exact_controllability_braess_trees import (
    run_braess_census,
    run_tree_census,
)


class TestCarbonExactCtrlCOI0(unittest.TestCase):
    def test_wrom_matches_a000055_up_to_12(self) -> None:
        for n in range(1, 13):
            self.assertEqual(len(generate_free_trees_wrom(n)), A000055[n])

    def test_cross_engine_parity_n1_to_10(self) -> None:
        carbon_t = verify_tree_census(10)
        orig_t = run_tree_census(10)
        self.assertEqual(
            [r["simple_nd1"] for r in carbon_t],
            [r["simple_nd1"] for r in orig_t],
        )
        self.assertEqual(
            [r["nz_deficit"] for r in carbon_t],
            [r["nz_deficit"] for r in orig_t],
        )
        carbon_b = verify_braess_census(9)
        orig_b = run_braess_census(9)
        self.assertEqual(
            [r["cb_trees"] for r in carbon_b],
            [r["cb_trees"] for r in orig_b],
        )
        self.assertEqual(
            [r["cbf_trees"] for r in carbon_b],
            [r["cbf_trees"] for r in orig_b],
        )

    def test_t7_jump2_and_kernel(self) -> None:
        edges = [(0, 1), (0, 4), (1, 2), (1, 3), (4, 5), (5, 6)]
        adj = [[] for _ in range(7)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        p_t = faddeev_charpoly_exact(adj)
        self.assertEqual(p_t, [0, -2, 0, 9, 0, -6, 0, 1])
        self.assertEqual(exact_max_mult_z(p_t), (1, 1, 1))
        adj[0].append(6)
        adj[6].append(0)
        p_te = faddeev_charpoly_exact(adj)
        self.assertEqual(p_te, [0, 0, 0, 10, 0, -7, 0, 1])
        self.assertEqual(exact_max_mult_z(p_te), (3, 3, 1))


if __name__ == "__main__":
    unittest.main()
