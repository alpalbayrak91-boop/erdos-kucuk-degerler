import unittest
from pathlib import Path

from tools.konu4_rook_and_king_b2_bootstrap_burning import (
    forward_simulate_b2,
    king_adj,
    rook_adj,
    rook_closed_form,
    solve_b2_cpsat,
    solve_king_cadical,
    verify_all,
)


class TestRookAndKingB2BootstrapBurning(unittest.TestCase):
    def test_rook_closed_form_21_pairs(self) -> None:
        for m in range(1, 7):
            for n in range(m, 7):
                t, srcs = solve_b2_cpsat(m * n, rook_adj(m, n), max_t=6, time_limit=1.5)
                self.assertEqual(t, rook_closed_form(m, n))
                self.assertTrue(forward_simulate_b2(m * n, rook_adj(m, n), srcs))

    def test_king_square_exact_sequence_1_to_8(self) -> None:
        res = verify_all()
        self.assertEqual(res["king_square_sequence_1_8"], [1, 3, 4, 4, 5, 6, 6, 7])
        self.assertEqual(res["rook_pairs_verified"], 21)
        self.assertTrue(res["rook_all_match_closed_form"])

    def test_king_8x8_cadical_unsat_6_sat_7(self) -> None:
        st6, _, _ = solve_king_cadical(8, 6, timeout_s=10.0)
        self.assertEqual(st6, "UNSAT")
        st7, srcs7, _ = solve_king_cadical(8, 7, timeout_s=10.0)
        self.assertEqual(st7, "SAT")
        self.assertIsNotNone(srcs7)
        self.assertTrue(forward_simulate_b2(64, king_adj(8, 8), srcs7))

    def test_chr36_zero_compliance(self) -> None:
        for p in (
            "tools/konu4_rook_and_king_b2_bootstrap_burning.py",
            "formal/RookGraphB2BootstrapBurning.lean",
        ):
            self.assertEqual(Path(p).read_text(encoding="utf-8").count(chr(36)), 0)


if __name__ == "__main__":
    unittest.main()
