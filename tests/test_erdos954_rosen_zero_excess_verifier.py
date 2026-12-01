import unittest
from tools.erdos954_rosen_zero_excess_verifier import (
    build_summary_report,
    compute_rosen_stream,
    fit_record_scaling_exponent,
)


class TestErdos954RosenZeroExcessVerifier(unittest.TestCase):
    def test_rosen_prefix_and_zero_excess_pinning(self) -> None:
        a, sol, interval_max, records = compute_rosen_stream(40)
        self.assertEqual(
            a[:13],
            [0, 1, 3, 5, 9, 13, 17, 24, 31, 38, 45, 53, 61],
        )
        for k, ak in enumerate(a):
            self.assertEqual(sol[ak], ak, f"Expected E(a_{k}) == 0 at a_{k}={ak}")
        for x, c in enumerate(sol):
            self.assertGreaterEqual(c, x, f"Lower bound failed at x={x}")
        self.assertEqual(
            [r[0] for r in records[:10]],
            [0, 6, 18, 62, 150, 318, 322, 490, 491, 498],
        )
        self.assertEqual(
            [r[1] for r in records[:10]],
            [0, 1, 2, 4, 5, 6, 7, 8, 10, 11],
        )
        self.assertEqual(
            interval_max[:13],
            [0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 2, 2, 4],
        )

    def test_scaling_exponent_above_half(self) -> None:
        report = build_summary_report(500)
        self.assertEqual(report["a_k_max"], 98937)
        self.assertTrue(report["all_lower_bound_holds"])
        self.assertTrue(report["all_rosen_zero_excess_pinned"])
        fit = report["scaling_fit"]
        self.assertGreater(fit["alpha"], 0.55)

    def test_chr36_zero_compliance(self) -> None:
        with open("tools/erdos954_rosen_zero_excess_verifier.py", "r", encoding="utf-8") as f:
            src = f.read()
        self.assertNotIn(chr(36), src)


if __name__ == "__main__":
    unittest.main()
