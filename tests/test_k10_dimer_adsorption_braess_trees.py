"""Unit tests for Monomer-Dimer Adsorption Braess Paradox on Unlabeled Trees."""

import unittest
from fractions import Fraction

from tools.k10_dimer_adsorption_braess_trees import (
    A000055,
    dimer_braess_pure_ast_gate,
    gen_free_trees_n,
    gen_rooted_trees,
    matching_zs_bruteforce,
    matching_zs_forest_dp,
    run_census,
)


class TestDimerAdsorptionBraessTrees(unittest.TestCase):
    def test_pure_ast_zero_globals(self) -> None:
        self.assertEqual(dimer_braess_pure_ast_gate.__code__.co_names, ())
        # P5 + {1,3}: Z=8, S=10, Zr=1, Sr=0 => mu=10/8=5/4 -> 11/9 < 5/4 (-1)
        self.assertEqual(dimer_braess_pure_ast_gate(8, 10, 1, 0), -1)
        # DS(6,2) + {x, l_y}: Z=22, S=33, Zr=2, Sr=1 => exact tie (0)
        self.assertEqual(dimer_braess_pure_ast_gate(22, 33, 2, 1), 0)
        # S4 + {1,2}: Z=4, S=3, Zr=2, Sr=1 => increase (+1)
        self.assertEqual(dimer_braess_pure_ast_gate(4, 3, 2, 1), 1)

    def test_engine_a_vs_engine_b_parity_n3_to_8(self) -> None:
        rooted = gen_rooted_trees(5)
        for n in range(3, 9):
            trees = gen_free_trees_n(n, rooted)
            self.assertEqual(len(trees), A000055[n])
            for adj in trees:
                edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
                z_dp, s_dp = matching_zs_forest_dp(adj, 0)
                z_bf, s_bf = matching_zs_bruteforce(n, edges)
                self.assertEqual((z_dp, s_dp), (z_bf, s_bf))
                adj_set = [set(x) for x in adj]
                for u in range(n):
                    for v in range(u + 1, n):
                        if v in adj_set[u]:
                            continue
                        zr, sr = matching_zs_forest_dp(adj, (1 << u) | (1 << v))
                        z_plus, s_plus = z_dp + zr, s_dp + zr + sr
                        z_bf2, s_bf2 = matching_zs_bruteforce(n, edges + [(u, v)])
                        self.assertEqual((z_plus, s_plus), (z_bf2, s_bf2))
                        gate = dimer_braess_pure_ast_gate(z_dp, s_dp, zr, sr)
                        mu_t = Fraction(s_dp, z_dp)
                        mu_p = Fraction(s_plus, z_plus)
                        expected = -1 if mu_p < mu_t else (0 if mu_p == mu_t else 1)
                        self.assertEqual(gate, expected)

    def test_double_star_phase_boundary(self) -> None:
        for b in range(1, 5):
            crit = b * b + 2 * b - 2
            for a in range(max(b, crit - 1), crit + 2):
                zt = a * b + a + b + 2
                st = 2 * a * b + a + b + 1
                zr, sr = b, b - 1
                verdict = dimer_braess_pure_ast_gate(zt, st, zr, sr)
                if a < crit:
                    self.assertEqual(verdict, 1)
                elif a == crit:
                    self.assertEqual(verdict, 0)
                else:
                    self.assertEqual(verdict, -1)

    def test_census_n3_to_12_and_classification(self) -> None:
        res = run_census(12)
        self.assertEqual(res["B_dimer"], [0, 0, 2, 3, 9, 18, 44, 99, 232, 541])
        self.assertEqual(res["I_dimer"], [1, 2, 1, 3, 2, 5, 3, 7, 3, 10])
        self.assertEqual(res["C_chords"], [0, 0, 2, 5, 17, 51, 164, 463, 1357, 3934])
        for row in res["rows"]:
            self.assertEqual(row["non_canonical_immune"], [])


if __name__ == "__main__":
    unittest.main()
