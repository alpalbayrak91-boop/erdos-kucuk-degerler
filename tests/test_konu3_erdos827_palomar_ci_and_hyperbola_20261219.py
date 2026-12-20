#!/usr/bin/env python3
"""Unit test suite for KONU-3 Erdos Problem 827 Palomar v0.4 Clean-CI, SLSA v1.0 DSSE,
4-Regime Speedup Decomposition & Universal Hyperbola / Cassini-Fibonacci Theorem.

Safe under python3 -O: zero ast.Assert nodes, zero ASCII 36 bytes, zero internal host paths.
"""
from __future__ import annotations

import ast
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from konu3_leankapi import verify_erdos827_om_derin_3b8a606e_suite as e827  # noqa: E402


class TestKonu3Erdos827PalomarCiAndHyperbola20261219(unittest.TestCase):
    """End-to-end verification tests for FLEX-OM-DERIN-3B8A606E deliverables."""

    def test_01_palomar_release_candidate_all_8_dalga20_gates(self) -> None:
        res = e827.verify_palomar_release_candidate()
        self.assertTrue(res["dalga20_passed"])
        self.assertEqual(
            res["identity_sha256"],
            "9b80854910e6aec63cc652b28038b865e2d946783e343b80efeac81b7aa4fba7",
        )
        self.assertEqual(res["con_ron_declarations"], 22842)
        self.assertEqual(res["n_four_le_decide_count"], 0)
        self.assertGreater(res["n_four_ge_seven_decide_count"], 0)

    def test_02_slsa_v1_dsse_ed25519_and_clean_ci_preflight_report(self) -> None:
        res = e827.verify_slsa_v1_dsse_and_clean_ci_receipt()
        self.assertEqual(res["slsa_subjects"], 16)
        self.assertEqual(
            res["keyid"],
            "d67246d28b3fcbaf5f4301a5edeed251b16aea30471c5ce467ca964491faccfb",
        )
        self.assertEqual(res["clean_ci_preflight_status"], "pass")

    def test_03_four_regime_leanexport_and_3kernel_speedup_decomposition(self) -> None:
        res = e827.verify_four_regime_speedup_decomposition()
        self.assertGreaterEqual(res["leanexport_wall_ratio"], 4.5)
        self.assertGreaterEqual(res["solution_export_wall_ratio"], 6.0)
        self.assertGreaterEqual(res["peak_rss_ratio"], 2.0)
        self.assertLess(res["kernels_cpu_ratio"], 1.5)

    def test_04_companion_lean_module_and_cassini_oeis_sequence(self) -> None:
        res = e827.verify_companion_lean_and_cassini_oeis_sequence()
        self.assertGreaterEqual(res["companion_theorems"], 12)
        self.assertEqual(res["companion_decide_count"], 0)
        self.assertEqual(res["oeis_2r2_m0_to_9"], e827.EXPECTED_OEIS_2R2_M0_TO_9)

    def test_05_hygiene_zero_chr36_zero_assert_zero_host_paths(self) -> None:
        res = e827.verify_hygiene_across_created_files()
        self.assertGreaterEqual(res["files_checked"], 4)
        raw = pathlib.Path(__file__).read_bytes()
        self.assertEqual(raw.count(36), 0)
        tree = ast.parse(raw.decode("utf-8"), filename="test_e827")
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)


    def test_06_pure_init_companion_lean_module_hygiene(self) -> None:
        pure_p = REPO_ROOT / "formal" / "Erdos827UniversalHyperbolaPureInit_20261220.lean"
        self.assertTrue(pure_p.is_file())
        raw = pure_p.read_bytes()
        self.assertEqual(raw.count(36), 0)
        txt = raw.decode("utf-8")
        self.assertIn("theorem two_r2_numerator_always_even", txt)
        self.assertIn("theorem cassiniTwoR2_first_ten_doubled", txt)
        self.assertNotIn("import Mathlib", txt)

if __name__ == "__main__":
    unittest.main(verbosity=2)
