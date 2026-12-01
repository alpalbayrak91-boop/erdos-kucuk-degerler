from fractions import Fraction
import unittest

from tools.erdos673_tao_divisors_solver import (
    exact_G,
    scan_integer_and_records,
    verify_bivariate_family,
    verify_tao_bounds,
)


class TestErdos673TaoDivisorsSolver(unittest.TestCase):
    def test_small_exact_G_values(self) -> None:
        expected = {
            1: Fraction(0, 1),
            2: Fraction(1, 2),
            3: Fraction(1, 3),
            4: Fraction(1, 1),
            6: Fraction(5, 3),
            12: Fraction(37, 12),
            16: Fraction(2, 1),
            24: Fraction(9, 2),
            27: Fraction(1, 1),
            54: Fraction(4, 1),
            1296: Fraction(18, 1),
            1536: Fraction(13, 1),
            30720: Fraction(38, 1),
        }
        for n, exp_val in expected.items():
            g_val, _ = exact_G(n)
            self.assertEqual(g_val, exp_val, f"Mismatch at n={n}")

    def test_tao_inequality_all_divisors(self) -> None:
        res = verify_tao_bounds(500)
        self.assertEqual(res["violations"], 0)
        self.assertGreater(res["checked_pairs"], 2500)

    def test_bivariate_parametric_integer_family(self) -> None:
        rows = verify_bivariate_family()
        self.assertEqual(len(rows), 32)
        for row in rows:
            self.assertEqual(row["G_exact"], row["closed_form"])

    def test_scan_integer_and_hcn_records(self) -> None:
        res = scan_integer_and_records(5000)
        self.assertTrue(res["hcn_record_match"])
        int_ns = [x[0] for x in res["integer_G_list"]]
        self.assertEqual(
            int_ns,
            [1, 4, 16, 27, 54, 64, 256, 729, 1024, 1296, 1536, 3125, 4096],
        )


if __name__ == "__main__":
    unittest.main()
