"""Unit tests for Erdos Problem #675 squarefree translation jumps and Chameleon digraph laws."""

from __future__ import annotations

import unittest

from tools.erdos675_squarefree_chameleon_jump_verifier import (
    JUMP_POINTS_1_TO_241,
    NEXT_BREAK_INDEX,
    build_verification_bundle,
    compute_sqfree_min_translations_modular,
    compute_sqfree_min_translations_window,
    expand_sequence_from_jumps,
    extract_chameleon_edges,
    is_squarefree_trial,
    primorial_square_up_to_sqrt,
    verify_translation_prefix,
)


class TestErdos675SquarefreeChameleonJump(unittest.TestCase):
    def test_dual_algorithm_parity_1_to_55(self) -> None:
        win = compute_sqfree_min_translations_window(64, 50000)
        mod = compute_sqfree_min_translations_modular(55)
        self.assertEqual(win[:55], mod)
        self.assertEqual(
            win[:14],
            (1, 1, 4, 4, 12, 28, 28, 28, 36, 36, 36, 36, 180, 180),
        )

    def test_window_matches_jump_table_1_to_80(self) -> None:
        win = compute_sqfree_min_translations_window(80, 1600000)
        expanded = expand_sequence_from_jumps(241)
        self.assertEqual(win, expanded[:80])
        self.assertEqual(len(expanded), 241)

    def test_all_17_plateaus_and_exact_break_witnesses(self) -> None:
        bundle = build_verification_bundle()
        self.assertEqual(bundle["max_exact_n"], 241)
        self.assertEqual(bundle["next_break_index"], 242)
        self.assertEqual(len(JUMP_POINTS_1_TO_241), 17)
        self.assertFalse(is_squarefree_trial(242))
        self.assertTrue(is_squarefree_trial(242 + 3609452700))
        ok_241, _ = verify_translation_prefix(241, 3609452700)
        ok_242, bad_a = verify_translation_prefix(242, 3609452700)
        self.assertTrue(ok_241)
        self.assertFalse(ok_242)
        self.assertEqual(bad_a, 242)

    def test_sub_primorial_windows_and_mutual_two_cycles(self) -> None:
        self.assertLess(2376, primorial_square_up_to_sqrt(49))
        self.assertEqual((2376 + 25 + 49) % (25 * 49), 0)
        edges_49 = {(e.source_prime, e.shield_prime) for e in extract_chameleon_edges(49, 2376)}
        self.assertEqual(edges_49, {(5, 7), (7, 5)})

        self.assertLess(450481500, primorial_square_up_to_sqrt(169))
        edges_169 = {(e.source_prime, e.shield_prime) for e in extract_chameleon_edges(185, 450481500)}
        self.assertEqual(edges_169, {(13, 11), (11, 79)})

        self.assertEqual((3609452700 + 121 + 169) % (121 * 169), 0)
        edges_186 = {(e.source_prime, e.shield_prime) for e in extract_chameleon_edges(241, 3609452700)}
        self.assertEqual(edges_186, {(11, 13), (13, 11)})

    def test_reciprocal_two_cycle_algebraic_law_samples(self) -> None:
        for p, q, t in ((5, 7, 2376), (11, 13, 3609452700)):
            p2, q2 = p * p, q * q
            lhs = ((p2 + t) % q2 == 0) and ((q2 + t) % p2 == 0)
            rhs = (p2 + q2 + t) % (p2 * q2) == 0
            self.assertTrue(lhs and rhs)


if __name__ == "__main__":
    unittest.main()
