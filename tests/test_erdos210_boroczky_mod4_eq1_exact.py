import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS_DIR = ROOT / "tools"
if TOOLS_DIR.is_dir() and str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))
elif str(pathlib.Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import erdos210_boroczky_mod4_eq1_exact as mod  # noqa: E402


class TestErdos210BoroczkyMod4Eq1Exact(unittest.TestCase):
    def test_cyclotomic_polynomial_degrees_and_values(self) -> None:
        self.assertEqual(mod.cyclotomic_poly(8), (1, 0, 0, 0, 1))
        self.assertEqual(mod.cyclotomic_poly(16), (1, 0, 0, 0, 0, 0, 0, 0, 1))
        self.assertEqual(mod.cyclotomic_poly(24), (1, 0, 0, 0, -1, 0, 0, 0, 1))

    def test_k_1_sharp_five_point_bound(self) -> None:
        rep = mod.verify_centered_boroczky(1)
        self.assertEqual(rep.n, 5)
        self.assertEqual(rep.point_count, 5)
        self.assertTrue(rep.non_collinear)
        self.assertTrue(rep.pair_sum_check)
        self.assertEqual(rep.ordinary_line_count, 4)
        self.assertLessEqual(rep.ordinary_line_count, 4)
        self.assertEqual(rep.tangent_ordinary_count, 2)
        self.assertEqual(rep.center_ray_ordinary_count, 1)
        self.assertEqual(rep.extra_infinity_ordinary_count, 1)
        self.assertEqual(rep.line_size_histogram, {2: 4, 4: 1})
        self.assertTrue(rep.satisfies_upper_bound)

    def test_k_2_to_12_exact_3k_ordinary_lines_and_upper_bound(self) -> None:
        for k in range(2, 13):
            with self.subTest(k=k):
                rep = mod.verify_centered_boroczky(k)
                n = 4 * k + 1
                self.assertEqual(rep.n, n)
                self.assertEqual(rep.point_count, n)
                self.assertEqual(n % 4, 1)
                self.assertTrue(rep.non_collinear)
                self.assertTrue(rep.pair_sum_check)
                self.assertEqual(rep.ordinary_line_count, 3 * k)
                self.assertLessEqual(rep.ordinary_line_count, 3 * (n // 4))
                self.assertEqual(rep.tangent_ordinary_count, 2 * k)
                self.assertEqual(rep.center_ray_ordinary_count, k)
                self.assertEqual(rep.extra_infinity_ordinary_count, 0)
                if k > 2:
                    self.assertEqual(
                        rep.line_size_histogram,
                        {2: 3 * k, 3: 2 * k * (k - 1), 4: k, 2 * k: 1},
                    )
                else:
                    self.assertEqual(rep.line_size_histogram, {2: 6, 3: 4, 4: 3})
                self.assertTrue(rep.satisfies_upper_bound)

    def test_rational_q2_witnesses_n5_and_n9(self) -> None:
        pts5 = mod.rational_q2_witness(1)
        self.assertEqual(len(pts5), 5)
        self.assertEqual(mod.count_ordinary_lines_q2(pts5), 4)

        pts9 = mod.rational_q2_witness(2)
        self.assertEqual(len(pts9), 9)
        self.assertEqual(mod.count_ordinary_lines_q2(pts9), 6)

    def test_zero_chr36_in_verifier_and_test(self) -> None:
        verifier_src = pathlib.Path(mod.__file__).read_text(encoding="utf-8")
        test_src = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), verifier_src)
        self.assertNotIn(chr(36), test_src)


if __name__ == "__main__":
    unittest.main()
