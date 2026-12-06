"""
Independent verification and unit test suite for Normalized Laplacian Renyi-2
Quantum Entropy chord-drop, iso-entropic, and non-leaf chord-drop trees.
"""

from fractions import Fraction
import unittest

from renyi2_tree_chord_exact import (
    A000055,
    classify_tree_engine1_int,
    classify_tree_engine2_full_fraction,
    compute_range,
    gen_unlabeled_trees_jordan,
    gen_unlabeled_trees_wrom_level_seq,
    r_inv_exact_full,
    rooted_trees_up_to,
    spec_to_adj,
)


def exact_trace_norm_laplacian_sq(adj):
    """Directly computes Tr(L_norm^2) via n x n entrywise sum of squares."""
    n = len(adj)
    deg = [len(a) for a in adj]
    adj_sets = [set(a) for a in adj]
    tr_sq = Fraction(0, 1)
    for i in range(n):
        for j in range(n):
            if i == j:
                tr_sq += Fraction(1, 1)
            elif j in adj_sets[i]:
                tr_sq += Fraction(1, deg[i] * deg[j])
    return tr_sq


class TestNormLapRenyi2Trees(unittest.TestCase):
    def test_matrix_trace_identity_n3_to_7(self):
        R = rooted_trees_up_to(4)
        checked = 0
        for n in range(3, 8):
            for spec in gen_unlabeled_trees_jordan(n, R):
                adj = spec_to_adj(spec)
                edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
                r_inv = r_inv_exact_full(edges, n)
                self.assertEqual(exact_trace_norm_laplacian_sq(adj), Fraction(n, 1) + 2 * r_inv)
                checked += 1
        self.assertEqual(checked, sum(A000055[2:7]))

    def test_engine1_vs_engine2_independent_generator_n1_to_11(self):
        R = rooted_trees_up_to(6)
        for n in range(1, 12):
            c1 = [0, 0, 0, 0]
            t1 = 0
            for spec in gen_unlabeled_trees_jordan(n, R):
                t1 += 1
                res = classify_tree_engine1_int(spec_to_adj(spec))
                for k in range(4):
                    if res[k]:
                        c1[k] += 1
            c2 = [0, 0, 0, 0]
            t2 = 0
            for adj in gen_unlabeled_trees_wrom_level_seq(n):
                t2 += 1
                res = classify_tree_engine2_full_fraction(adj)
                for k in range(4):
                    if res[k]:
                        c2[k] += 1
            self.assertEqual(t1, A000055[n - 1])
            self.assertEqual(t2, A000055[n - 1])
            self.assertEqual(c1, c2, f'Mismatch at n={n}: E1={c1} vs E2={c2}')

    def test_engine1_vs_engine2_evaluator_n12_to_14(self):
        R = rooted_trees_up_to(7)
        for n in range(12, 15):
            for spec in gen_unlabeled_trees_jordan(n, R):
                adj = spec_to_adj(spec)
                self.assertEqual(
                    classify_tree_engine1_int(adj),
                    classify_tree_engine2_full_fraction(adj),
                )

    def test_minimal_witnesses(self):
        k14 = [[1, 2, 3, 4], [0], [0], [0], [0]]
        self.assertEqual(classify_tree_engine1_int(k14)[:3], (False, True, False))
        self.assertEqual(classify_tree_engine2_full_fraction(k14)[:3], (False, True, False))
        k15 = [[1, 2, 3, 4, 5], [0], [0], [0], [0], [0]]
        self.assertEqual(classify_tree_engine1_int(k15)[:3], (True, False, False))
        self.assertEqual(classify_tree_engine2_full_fraction(k15)[:3], (True, False, False))
        s53 = [[] for _ in range(11)]
        for u, v in [(0, 1), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 2), (2, 3), (2, 4), (2, 5)]:
            s53[u].append(v)
            s53[v].append(u)
        self.assertEqual(classify_tree_engine1_int(s53)[:3], (True, True, True))
        self.assertEqual(classify_tree_engine2_full_fraction(s53)[:3], (True, True, True))
        s62 = [[] for _ in range(11)]
        for u, v in [(0, 1), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 2), (2, 3), (2, 4)]:
            s62[u].append(v)
            s62[v].append(u)
        self.assertEqual(classify_tree_engine1_int(s62)[:3], (True, False, True))
        self.assertEqual(classify_tree_engine2_full_fraction(s62)[:3], (True, False, True))

    def test_exact_sequences_n1_to_15(self):
        rows = compute_range(15)
        self.assertEqual([r['norm_drop'] for r in rows], [0, 0, 0, 0, 0, 1, 2, 5, 12, 30, 73, 187, 473, 1229, 3203])
        self.assertEqual([r['norm_iso'] for r in rows], [0, 0, 0, 0, 1, 1, 3, 6, 16, 37, 96, 236, 607, 1549, 4034])
        self.assertEqual([r['norm_nl'] for r in rows], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 8, 27, 80, 242])
        self.assertEqual([r['comb_immune'] for r in rows], [1, 1, 1, 2, 3, 5, 6, 7, 6, 7, 3, 5, 3, 5, 3])


if __name__ == '__main__':
    unittest.main(verbosity=2)
