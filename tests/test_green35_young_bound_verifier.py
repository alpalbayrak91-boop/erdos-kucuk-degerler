# SPDX-License-Identifier: MIT
"""Unit tests for tools/green35_young_bound_verifier.py."""

from __future__ import annotations

import math
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools import green35_young_bound_verifier as verifier


class TestGreen35YoungBoundVerifier(unittest.TestCase):
    """Verify Green 35 autoconvolution bounds and singular edge cases."""

    def test_uniform_closed_form(self) -> None:
        res = verifier.verify_uniform_closed_form()
        self.assertAlmostEqual(res["l1_exact"], 1.0, places=12)
        self.assertAlmostEqual(res["l1_numeric"], 1.0, places=5)
        self.assertAlmostEqual(res["l2_sq_exact"], 2.0 / 3.0, places=12)
        self.assertAlmostEqual(res["l2_sq_numeric"], 2.0 / 3.0, places=5)
        self.assertAlmostEqual(res["l2_exact"], math.sqrt(2.0 / 3.0), places=12)
        self.assertAlmostEqual(res["linf_exact"], 1.0, places=12)
        self.assertTrue(res["young_holds"])
        self.assertTrue(res["l1_is_one"])
        self.assertAlmostEqual(verifier.uniform_autoconvolution(0.4), 0.4, places=12)
        self.assertAlmostEqual(verifier.uniform_autoconvolution(1.4), 0.6, places=12)
        self.assertEqual(verifier.uniform_autoconvolution(-0.1), 0.0)
        self.assertEqual(verifier.uniform_autoconvolution(2.1), 0.0)

    def test_step_densities(self) -> None:
        results = verifier.preset_step_densities()
        self.assertGreaterEqual(len(results), 6)
        for item in results:
            self.assertAlmostEqual(item["l1"], 1.0, places=12)
            self.assertTrue(item["l1_is_one"])
            self.assertTrue(item["young_holds"])
            self.assertLessEqual(item["l2_sq"], item["l1"] * item["linf"] + 1e-12)

        by_name = {item["name"]: item for item in results}
        self.assertAlmostEqual(by_name["step_1_uniform"]["l2_sq"], 2.0 / 3.0, places=12)
        self.assertAlmostEqual(by_name["step_1_uniform"]["linf"], 1.0, places=12)
        # Symmetric U-shaped step densities strictly improve on uniform in L^2
        self.assertLess(by_name["step_4_symmetric_l2_improved"]["l2"], math.sqrt(2.0 / 3.0))
        self.assertLess(by_name["step_8_symmetric_l2_improved"]["l2"], 0.78)
        # Decaying step densities strictly improve on uniform in L^infty
        self.assertLess(by_name["step_4_decaying_mv_style"]["linf"], 0.95)
        self.assertLess(by_name["step_16_decaying_cs_style"]["linf"], 0.85)

    def test_power_law_regimes(self) -> None:
        r025 = verifier.verify_power_law_density(0.25)
        self.assertTrue(r025["f_in_l2"])
        self.assertTrue(r025["conv_in_linf"])
        self.assertTrue(r025["conv_in_l2"])
        self.assertTrue(r025["l1_is_one"])
        self.assertTrue(r025["young_holds"])
        self.assertTrue(math.isfinite(r025["linf"]))
        self.assertTrue(math.isfinite(r025["l2_sq"]))

        r040 = verifier.verify_power_law_density(0.40)
        self.assertTrue(r040["f_in_l2"])
        self.assertTrue(r040["conv_in_linf"])
        self.assertTrue(r040["conv_in_l2"])
        self.assertTrue(r040["l1_is_one"])
        self.assertTrue(r040["young_holds"])
        self.assertLessEqual(r040["l2_sq"], r040["l1"] * r040["linf"])

        r050 = verifier.verify_power_law_density(0.50)
        self.assertFalse(r050["f_in_l2"])
        self.assertTrue(r050["conv_in_linf"])
        self.assertTrue(r050["conv_in_l2"])
        self.assertAlmostEqual(r050["linf"], math.pi / 4.0, places=10)
        self.assertTrue(r050["l1_is_one"])
        self.assertTrue(r050["young_holds"])

        r060 = verifier.verify_power_law_density(0.60)
        self.assertFalse(r060["f_in_l2"])
        self.assertFalse(r060["conv_in_linf"])
        self.assertTrue(r060["conv_in_l2"])
        self.assertAlmostEqual(r060["conv_exponent_near_zero"], -0.2, places=12)
        self.assertTrue(math.isinf(r060["linf"]))
        self.assertTrue(math.isfinite(r060["l2_sq"]))
        self.assertTrue(r060["l1_is_one"])
        self.assertTrue(r060["young_holds"])

        r080 = verifier.verify_power_law_density(0.80)
        self.assertFalse(r080["f_in_l2"])
        self.assertFalse(r080["conv_in_linf"])
        self.assertFalse(r080["conv_in_l2"])
        self.assertTrue(math.isinf(r080["linf"]))
        self.assertTrue(math.isinf(r080["l2_sq"]))
        self.assertTrue(r080["l1_is_one"])
        self.assertTrue(r080["young_holds"])

    def test_c2_bounds_and_not_one_over_sqrt3(self) -> None:
        report = verifier.run_all_verifications()
        bounds = report["c2_bounds"]
        self.assertTrue(report["all_young_bounds_hold"])
        self.assertTrue(report["all_l1_norms_equal_one"])
        self.assertTrue(bounds["c2_strictly_above_one_over_sqrt3"])
        self.assertLess(bounds["one_over_sqrt3"], bounds["cauchy_schwarz_c2_lower"])
        self.assertLess(bounds["cauchy_schwarz_c2_lower"], bounds["green_2001_c2_lower_sqrt_4_7"])
        self.assertLess(bounds["green_2001_c2_lower_sqrt_4_7"], bounds["best_step_c2_upper"])
        self.assertLess(bounds["best_step_c2_upper"], bounds["uniform_c2_upper_sqrt_2_3"])
        self.assertLess(bounds["best_step_cinf_upper"], 0.85)

    def test_zero_dollar_sign_hygiene(self) -> None:
        for rel in (
            "tools/green35_young_bound_verifier.py",
            "tests/test_green35_young_bound_verifier.py",
        ):
            text = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"ASCII 36 found in {rel}")


if __name__ == "__main__":
    unittest.main()
