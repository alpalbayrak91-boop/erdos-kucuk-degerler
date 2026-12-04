import unittest

from tools.broadcast_domination_trees_census_n17 import (
    EXPECTED_A_N1_17,
    EXPECTED_N_N1_17,
    EXPECTED_R_N1_17,
    EXPECTED_SB_N1_17,
    OEIS_A000055,
    brute_force_verify,
    build_rooted_trees,
    iter_free_trees,
    run_census,
    tree_diam_rad,
    tree_gamma,
    tree_gamma_b,
)


class TestBroadcastDominationTreesCensus(unittest.TestCase):
    def test_dp_matches_bruteforce_n1_to_10(self):
        trees, by_size = build_rooted_trees(5)
        checked = 0
        for n in range(1, 11):
            for ch in iter_free_trees(n, trees, by_size):
                diam, rad = tree_diam_rad(ch)
                g = tree_gamma(ch)
                gb = tree_gamma_b(ch, rad)
                bd, br, bg, bgb, _ = brute_force_verify(ch)
                self.assertEqual((diam, rad, g, gb), (bd, br, bg, bgb))
                if n >= 2:
                    # Erwin (2001) & Dunbar et al. (2006) universal bounds
                    self.assertGreaterEqual(gb, (diam + 3) // 3)
                    self.assertLessEqual(gb, rad)
                    self.assertLessEqual(gb, g)
                    self.assertLessEqual(gb, (n + 2) // 3)
                else:
                    self.assertEqual((diam, rad, g, gb), (0, 0, 1, 1))
                checked += 1
        self.assertEqual(checked, sum(OEIS_A000055[1:11]))

    def test_exact_sequences_n1_to_14_and_witnesses(self):
        res = run_census(max_n=14, verify_upto=9)
        self.assertEqual(res["R"], EXPECTED_R_N1_17[:14])
        self.assertEqual(res["N"], EXPECTED_N_N1_17[:14])
        self.assertEqual(res["A"], EXPECTED_A_N1_17[:14])
        self.assertEqual(res["S_b"], EXPECTED_SB_N1_17[:14])
        # Unique witnesses for n=6 (gap 1), n=7 (gap 1), n=12 (gap 2)
        self.assertEqual(len(res["witnesses"]["6_1"]), 1)
        self.assertEqual(len(res["witnesses"]["7_1"]), 1)
        self.assertEqual(len(res["witnesses"]["12_2"]), 1)
        self.assertEqual(res["witnesses"]["6_1"][0]["gamma_b"], 2)
        self.assertEqual(res["witnesses"]["6_1"][0]["rad"], 3)
        self.assertEqual(res["witnesses"]["12_2"][0]["gamma_b"], 4)
        self.assertEqual(res["witnesses"]["12_2"][0]["rad"], 6)

    def test_subdivided_star_advantage_family(self):
        # S(k, 2): center 0, k legs of length 2 -> gamma_b = 2, gamma = k
        for k in range(2, 8):
            children = [[] for _ in range(2 * k + 1)]
            for i in range(k):
                mid = 2 * i + 1
                leaf = 2 * i + 2
                children[0].append(mid)
                children[mid].append(leaf)
            diam, rad = tree_diam_rad(children)
            g = tree_gamma(children)
            gb = tree_gamma_b(children, rad)
            self.assertEqual(diam, 4)
            self.assertEqual(rad, 2)
            self.assertEqual(gb, 2)
            self.assertEqual(g, k)


if __name__ == "__main__":
    unittest.main()
