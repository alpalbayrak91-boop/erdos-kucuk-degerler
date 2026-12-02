"""Erdos 44, 482, 503, 792 ve Vendi VS1/VS2 AST-operator paketi birim testleri."""

from pathlib import Path
import unittest

from tools.erdos_44_482_503_792_vendi_suite import (
    PURE_ARITHMETIC_KERNELS,
    compute_vendi_vs1_and_centered_vs2,
    greedy_sidon_set,
    is_sidon_set,
    kernel_erdos503_simplex_bound,
    kernel_erdos792_sumfree_bound,
    kernel_sidon_cubic_floor,
    kernel_stoll_even_scaled,
    kernel_wichmann_ruler_length,
    run_suite_report,
    stoll_base_g_step_diff,
)


class TestErdos44482503792VendiSuite(unittest.TestCase):
    def test_pure_kernels_zero_co_names(self) -> None:
        self.assertEqual(len(PURE_ARITHMETIC_KERNELS), 5)
        for fn in PURE_ARITHMETIC_KERNELS:
            self.assertEqual(fn.__code__.co_names, ())

    def test_erdos44_greedy_sidon_cubic_bound(self) -> None:
        for n_val in (1, 2, 4, 8, 15, 25, 40, 64, 100):
            sidon = greedy_sidon_set(n_val)
            self.assertTrue(is_sidon_set(sidon))
            self.assertGreaterEqual(len(sidon) ** 3, n_val)
            self.assertGreaterEqual(len(sidon), kernel_sidon_cubic_floor(n_val))

    def test_erdos482_stoll_explicit_digits(self) -> None:
        for base_g in (3, 4, 5):
            for step_n in range(5):
                lhs, rhs = stoll_base_g_step_diff(base_g, 3, 2, -1, base_g, step_n)
                self.assertEqual(lhs, rhs)
        self.assertEqual(kernel_stoll_even_scaled(3, 4, 2), (4 * 9) // 3 + 9)

    def test_erdos503_and_792_and_wichmann_bounds(self) -> None:
        self.assertEqual(kernel_erdos503_simplex_bound(1), 3)
        self.assertEqual(kernel_erdos503_simplex_bound(2), 7)
        self.assertEqual(kernel_erdos503_simplex_bound(3), 13)
        self.assertEqual(kernel_erdos792_sumfree_bound(30), 10)
        self.assertEqual(kernel_wichmann_ruler_length(1, 1), 4 * 1 * 4 + 3 * 2)

    def test_vendi_vs1_and_centered_vs2_above_three(self) -> None:
        scores = compute_vendi_vs1_and_centered_vs2()
        self.assertGreaterEqual(scores["vs1"], 3.0)
        self.assertGreaterEqual(scores["vs2"], 3.0)
        report = run_suite_report()
        self.assertTrue(report["erdos44_n25_cubic_ok"])
        self.assertTrue(report["erdos482_g3_step4_equal"])
        self.assertEqual(report["budget_str"], "0.0000 USD")

    def test_zero_dollar_char_hygiene(self) -> None:
        root = Path(__file__).resolve().parent.parent
        targets = (
            root / "tools" / "erdos_44_482_503_792_vendi_suite.py",
            root / "tests" / "test_erdos_44_482_503_792_vendi_suite.py",
            root / "formal" / "Erdos44GreedySidonProof.lean",
            root / "formal" / "Erdos482StollExplicit.lean",
        )
        for path in targets:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"chr(36) bulundu: {path}")


if __name__ == "__main__":
    unittest.main()
