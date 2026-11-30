"""Unittest + Pytest dual-runner verification suite for Erdos 618, 742, and 926."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

try:
    import erdos_618_742_926_small_values as _mod
except ModuleNotFoundError:
    _root = Path(__file__).resolve().parents[1]
    if str(_root) not in sys.path:
        sys.path.insert(0, str(_root))
    try:
        import erdos_618_742_926_small_values as _mod
    except ModuleNotFoundError:
        from tools import erdos_618_742_926_small_values as _mod  # type: ignore[no-redef]

CERTIFIED_WITNESSES_G6 = _mod.CERTIFIED_WITNESSES_G6
audit_two_hop_network_operator = _mod.audit_two_hop_network_operator
build_verified_summary = _mod.build_verified_summary
compute_erdos_618_sequence_method_a = _mod.compute_erdos_618_sequence_method_a
compute_erdos_618_small_method_b = _mod.compute_erdos_618_small_method_b
compute_erdos_742_sequences = _mod.compute_erdos_742_sequences
compute_erdos_926_h3_sequence = _mod.compute_erdos_926_h3_sequence
contains_h3_method_a_hall = _mod.contains_h3_method_a_hall
contains_h3_method_b_injective_hom = _mod.contains_h3_method_b_injective_hom
double_star_adj = _mod.double_star_adj
generate_unlabeled_graphs_up_to = _mod.generate_unlabeled_graphs_up_to
graph6_to_adj = _mod.graph6_to_adj
h2_method_a_open_pair_bnb = _mod.h2_method_a_open_pair_bnb
h2_method_b_candidate_subset_bfs = _mod.h2_method_b_candidate_subset_bfs
is_bipartite_bfs = _mod.is_bipartite_bfs
is_d2_crit_method_a = _mod.is_d2_crit_method_a
is_nonbipartite_d2_crit_method_b_matrix = _mod.is_nonbipartite_d2_crit_method_b_matrix


class TestErdos618742926SmallValues(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.all_g = generate_unlabeled_graphs_up_to(7)

    def test_erdos_618_three_regime_phase_transition_and_dual_method(self) -> None:
        seq_a = compute_erdos_618_sequence_method_a(11)
        self.assertEqual(seq_a, [0, 1, 2, 3, 4, 5, 7, 9, 12, 16, 20])

        seq_b = compute_erdos_618_small_method_b(cls_all_g := self.all_g, 6)
        self.assertEqual(seq_a[:6], seq_b)
        assert cls_all_g is not None

        g_2k2_7 = [0] * 7
        g_2k2_7[0] |= 1 << 5
        g_2k2_7[5] |= 1 << 0
        g_2k2_7[1] |= 1 << 6
        g_2k2_7[6] |= 1 << 1
        self.assertEqual(h2_method_a_open_pair_bnb(7, g_2k2_7), 7)
        self.assertEqual(h2_method_b_candidate_subset_bfs(7, g_2k2_7), 7)

        for n in range(2, 12):
            ds = double_star_adj(n)
            self.assertEqual(h2_method_a_open_pair_bnb(n, ds), ((n - 2) ** 2) // 4)

    def test_erdos_742_nonbipartite_extremal_and_matrix_parity(self) -> None:
        res = compute_erdos_742_sequences(self.all_g)
        self.assertEqual(res["d2_crit_unlabeled_count_1_to_8"], [0, 0, 1, 2, 3, 5, 10, 30])
        self.assertEqual(res["nonbipartite_d2_crit_count_1_to_8"], [0, 0, 0, 0, 1, 2, 7, 26])
        self.assertEqual(res["nonbipartite_d2_crit_max_edges_1_to_8"], [0, 0, 0, 0, 5, 8, 10, 13])

        for n in range(1, 7):
            for g in self.all_g[n]:
                pred_a = is_d2_crit_method_a(n, g) and not is_bipartite_bfs(n, g)
                pred_b = is_nonbipartite_d2_crit_method_b_matrix(n, g)
                self.assertEqual(pred_a, pred_b)

        for n, (g6, expected_m) in CERTIFIED_WITNESSES_G6["erdos_742_nonbipartite"].items():
            vn, adj = graph6_to_adj(g6)
            self.assertEqual(vn, n)
            self.assertEqual(sum(a.bit_count() for a in adj) // 2, expected_m)
            self.assertTrue(is_d2_crit_method_a(n, adj))
            self.assertFalse(is_bipartite_bfs(n, adj))
            self.assertTrue(is_nonbipartite_d2_crit_method_b_matrix(n, adj))
            self.assertLess(expected_m, (n * n) // 4)

    def test_erdos_926_ex_h3_and_injective_hom_parity(self) -> None:
        seq = compute_erdos_926_h3_sequence(self.all_g)
        self.assertEqual(seq, [0, 1, 3, 6, 10, 15, 16, 19])

        for g in self.all_g[7]:
            self.assertEqual(
                contains_h3_method_a_hall(7, g),
                contains_h3_method_b_injective_hom(7, g),
            )

        for n, (g6, expected_m) in CERTIFIED_WITNESSES_G6["erdos_926_h3_extremal"].items():
            vn, adj = graph6_to_adj(g6)
            self.assertEqual(vn, n)
            self.assertEqual(sum(a.bit_count() for a in adj) // 2, expected_m)
            self.assertFalse(contains_h3_method_a_hall(n, adj))
            self.assertFalse(contains_h3_method_b_injective_hom(n, adj))

    def test_operator_and_bool_guard_closures(self) -> None:
        with self.assertRaises(TypeError):
            audit_two_hop_network_operator(True, [])
        with self.assertRaises(ValueError):
            audit_two_hop_network_operator(4, [(0, 1), (1, 0)])

        rep = audit_two_hop_network_operator(
            6, [(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5), (3, 5), (4, 5)]
        )
        self.assertTrue(rep["is_diam2_critical"])
        self.assertFalse(rep["is_bipartite"])
        self.assertEqual(rep["m"], 8)

        summary = build_verified_summary()
        self.assertEqual(
            summary["receipt_sha256"],
            "a3f61a261b59c352d787a1d53ba09b00fa50566174ae571f4e9c579efbb2c648",
        )


if __name__ == "__main__":
    unittest.main()
