#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for Erdos Problem 272 BOSLUK-H2-KPI-POS deliverables."""
import ast
import importlib.util
from pathlib import Path
import unittest


REPO_ROOT = Path(__file__).resolve().parents[1]
VERIFY_PATH = REPO_ROOT / "e272" / "kod" / "e272_b_h2_kpi_pos_verify_20261222.py"
LEAN_PATH = REPO_ROOT / "e272" / "lean" / "E272_B_H2_KPiPos_Closure_20261222.lean"
CPP_PATH = REPO_ROOT / "e272" / "kod" / "e272_b_h2_kpi_pos_cleanroom_20261222.cpp"


def load_verifier_module():
    spec = importlib.util.spec_from_file_location("e272_b_h2_kpi_pos_verify_20261222", VERIFY_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load verifier spec from {VERIFY_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestE272BH2KPiPos20261222(unittest.TestCase):
    def test_deliverables_exist_and_hygiene(self):
        ascii36 = chr(36)
        host_leak = "/" + "home" + "/"
        for path in (VERIFY_PATH, LEAN_PATH, CPP_PATH, Path(__file__).resolve()):
            self.assertTrue(path.exists(), f"Missing deliverable: {path}")
            src = path.read_text(encoding="utf-8")
            self.assertNotIn(ascii36, src, f"ASCII-36 found in {path.name}")
            self.assertNotIn(host_leak, src, f"Host path leak found in {path.name}")
            if path.suffix == ".py":
                tree = ast.parse(src)
                assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
                self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {path.name}")

    def test_run_all_verification_suites(self):
        mod = load_verifier_module()
        report = mod.run_all_suites()
        self.assertEqual(report["status"], "ALL_E272_B_H2_KPI_POS_SUITES_PASSED")
        self.assertEqual(report["suite1_thm1"]["n5_tight_ss"], 0)
        self.assertGreaterEqual(report["suite1_thm1"]["prime_collision_moduli_tested"], 10)
        self.assertTrue(report["suite2_thm2"]["solid_outlier_asymmetry_verified"])
        self.assertEqual(report["suite4_thm4_thm5"]["thm5_crooked_sets_checked"], 1346)
        self.assertEqual(report["suite4_thm4_thm5"]["thm5_mid_w_survivors"], 0)
        self.assertEqual(report["suite5_hygiene"]["lean_theorems"], 34)


if __name__ == "__main__":
    unittest.main()
