import unittest

from tools.k10_mean_conn_subgraph_chord_paradox import (
    classify_chord_mean_cluster_shift,
    unlabeled_free_trees,
    conn_subgraphs_bruteforce,
    conn_subgraphs_tree_dp,
    conn_subgraphs_unicyclic_full,
    analyze_tree_chords_fast,
    run_census,
)


def _path_adj(n: int) -> list[list[int]]:
    adj = [[] for _ in range(n)]
    for i in range(n - 1):
        adj[i].append(i + 1)
        adj[i + 1].append(i)
    return adj


def _star_adj(k: int) -> list[list[int]]:
    adj = [[] for _ in range(k + 1)]
    for i in range(1, k + 1):
        adj[0].append(i)
        adj[i].append(0)
    return adj


class TestMeanConnectedSubgraphChordParadox(unittest.TestCase):
    def test_pure_ast_zero_globals(self):
        self.assertEqual(classify_chord_mean_cluster_shift.__code__.co_names, ())
        self.assertEqual(classify_chord_mean_cluster_shift(11, 23, 1, 2), -1)
        self.assertEqual(classify_chord_mean_cluster_shift(28, 84, 4, 12), 0)
        self.assertEqual(classify_chord_mean_cluster_shift(6, 10, 1, 2), 1)

    def test_tree_generator_matches_oeis_a000055(self):
        expected = {3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741}
        for n, cnt in expected.items():
            self.assertEqual(len(unlabeled_free_trees(n)), cnt)

    def test_three_way_parity_n3_to_n7(self):
        for n in range(3, 8):
            for adj in unlabeled_free_trees(n):
                bf_c0, bf_s0 = conn_subgraphs_bruteforce(adj)
                dp_c0, dp_s0 = conn_subgraphs_tree_dp(adj)
                self.assertEqual((bf_c0, bf_s0), (dp_c0, dp_s0))
                c0, s0, dc_fast, ic_fast, ec_fast = analyze_tree_chords_fast(adj)
                self.assertEqual((c0, s0), (bf_c0, bf_s0))
                dc_bf = ic_bf = ec_bf = 0
                adj_set = [set(nbrs) for nbrs in adj]
                for i in range(n):
                    for j in range(i + 1, n):
                        if j not in adj_set[i]:
                            adj_e = [list(nbrs) for nbrs in adj]
                            adj_e[i].append(j)
                            adj_e[j].append(i)
                            c1_bf, s1_bf = conn_subgraphs_bruteforce(adj_e)
                            c1_uni, s1_uni = conn_subgraphs_unicyclic_full(adj, i, j)
                            self.assertEqual((c1_bf, s1_bf), (c1_uni, s1_uni))
                            cls = classify_chord_mean_cluster_shift(c0, s0, c1_bf - c0, s1_bf - s0)
                            if cls < 0:
                                dc_bf += 1
                            elif cls > 0:
                                ic_bf += 1
                            else:
                                ec_bf += 1
                self.assertEqual((dc_fast, ic_fast, ec_fast), (dc_bf, ic_bf, ec_bf))

    def test_path_closed_form_all_chords_n3_to_n9(self):
        for n in range(3, 10):
            adj = _path_adj(n)
            c0, s0 = conn_subgraphs_tree_dp(adj)
            self.assertEqual(2 * c0, n * (n + 1))
            self.assertEqual(6 * s0, n * (n + 1) * (n + 2))
            for i in range(n):
                for j in range(i + 2, n):
                    a = i
                    b = n - 1 - j
                    m = j - i - 1
                    c1, s1 = conn_subgraphs_unicyclic_full(adj, i, j)
                    dn = c1 - c0
                    ds = s1 - s0
                    M = (a + 1) * (b + 1) * m * (m + 1)
                    self.assertEqual(2 * dn, M)
                    self.assertEqual(12 * ds, M * (3 * a + 3 * b + 4 * m + 8))
                    self.assertEqual(classify_chord_mean_cluster_shift(c0, s0, dn, ds), 1)

    def test_star_strictly_anti_monotone_n4_to_n12(self):
        for n in range(4, 13):
            k = n - 1
            adj = _star_adj(k)
            c0, s0, dc, ic, ec = analyze_tree_chords_fast(adj)
            self.assertEqual(c0, (1 << k) + k)
            self.assertEqual(s0, (k + 2) * (1 << (k - 1)) + k)
            self.assertEqual(ic, 0)
            self.assertEqual(ec, 0)
            self.assertEqual(dc, k * (k - 1) // 2)

    def test_census_n3_to_n12_exact_values(self):
        res = run_census(3, 12)
        self.assertEqual(res["strictly_anti_monotone_seq"], [0, 1, 1, 1, 2, 3, 3, 6, 8, 14])
        self.assertEqual(res["monotone_seq"], [1] * 10)
        self.assertEqual(res["has_neutral_seq"], [0, 0, 0, 1, 0, 0, 2, 0, 1, 6])
        self.assertEqual(res["total_dec_chords_seq"], [0, 3, 7, 21, 63, 189, 501, 1432, 3875, 11059])


if __name__ == "__main__":
    unittest.main()
