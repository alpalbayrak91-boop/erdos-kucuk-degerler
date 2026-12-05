"""Unit tests for Carbon COI=0 independent verifier of Dimer Adsorption Braess Paradox."""

import unittest

from tools.k10_dimer_braess_carbon_verify_n16 import (
    A000055,
    ahu_canonical_free_tree,
    gen_free_trees_wrom,
    leaf_peel_zs,
    predicted_i_dimer,
    run_carbon_census,
    wrom_rooted_level_sequences,
)
from tools.k10_dimer_adsorption_braess_trees import (
    matching_zs_bruteforce,
    matching_zs_forest_dp,
)


class TestDimerBraessCarbonVerifyN16(unittest.TestCase):
    def test_wrom_ahu_uniqueness_and_a000055_n3_to_12(self) -> None:
        rooted = {s: wrom_rooted_level_sequences(s) for s in range(1, 8)}
        for n in range(3, 13):
            trees = gen_free_trees_wrom(n, rooted)
            self.assertEqual(len(trees), A000055[n])
            canon = {ahu_canonical_free_tree(adj) for adj in trees}
            self.assertEqual(len(canon), A000055[n])

    def test_leaf_peel_vs_bruteforce_and_hortazork_dp_n3_to_8(self) -> None:
        rooted = {s: wrom_rooted_level_sequences(s) for s in range(1, 6)}
        for n in range(3, 9):
            for adj in gen_free_trees_wrom(n, rooted):
                edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
                z_lp, s_lp = leaf_peel_zs(adj, -1, -1)
                z_bf, s_bf = matching_zs_bruteforce(n, edges)
                z_dp, s_dp = matching_zs_forest_dp(adj, 0)
                self.assertEqual((z_lp, s_lp), (z_bf, s_bf))
                self.assertEqual((z_lp, s_lp), (z_dp, s_dp))
                adj_set = [set(nb) for nb in adj]
                for u in range(n):
                    for v in range(u + 1, n):
                        if v in adj_set[u]:
                            continue
                        zr_lp, sr_lp = leaf_peel_zs(adj, u, v)
                        zr_dp, sr_dp = matching_zs_forest_dp(adj, (1 << u) | (1 << v))
                        self.assertEqual((zr_lp, sr_lp), (zr_dp, sr_dp))
                        z_plus, s_plus = matching_zs_bruteforce(n, edges + [(u, v)])
                        self.assertEqual((z_lp + zr_lp, s_lp + zr_lp + sr_lp), (z_plus, s_plus))

    def test_census_n3_to_13_and_closed_form(self) -> None:
        res = run_carbon_census(13, check_ahu=True)
        self.assertEqual(res["B_dimer"], [0, 0, 2, 3, 9, 18, 44, 99, 232, 541, 1297])
        self.assertEqual(res["I_dimer"], [1, 2, 1, 3, 2, 5, 3, 7, 3, 10, 4])
        self.assertEqual(res["C_chords"], [0, 0, 2, 5, 17, 51, 164, 463, 1357, 3934, 11465])
        for row in res["rows"]:
            self.assertEqual(row["immune_other"], 0)
            self.assertEqual(row["I_dimer"], predicted_i_dimer(row["n"]))

    def test_predicted_i_dimer_n3_to_18(self) -> None:
        expected = [1, 2, 1, 3, 2, 5, 3, 7, 3, 10, 4, 16, 5, 29, 6, 54]
        actual = [predicted_i_dimer(n) for n in range(3, 19)]
        self.assertEqual(actual, expected)


if __name__ == "__main__":
    unittest.main()
