"""Unit tests for DALGA-E643-122023-gugilokan7 Erdos 643 (t = 3) g_3(11) = 48 deliverables."""
from __future__ import annotations

import ast
import importlib.util
from pathlib import Path
import re
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
VERIFIER_PATH = REPO_ROOT / "tools" / "verify_dalga_e643_g3_11_exact_20261221.py"
LEAN_PATH = REPO_ROOT / "formal" / "Erdos643G3N11ExactAndStarExtension_20261221.lean"


def _load_verifier():
    spec = importlib.util.spec_from_file_location("verify_dalga_e643_g3_11_exact_20261221", VERIFIER_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"unable to load verifier from {VERIFIER_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-.*?-\/", " ", text, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", " ", no_block)


class TestDalgaE643G311RepoPackage(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.mod = _load_verifier()

    def test_verifier_hygiene(self) -> None:
        raw = VERIFIER_PATH.read_bytes()
        self.assertEqual(raw.count(bytes([36])), 0)
        tree = ast.parse(raw.decode("utf-8"), filename=str(VERIFIER_PATH))
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)

    def test_pure_init_lean_hygiene_and_theorems(self) -> None:
        self.assertTrue(LEAN_PATH.is_file(), f"missing Lean file: {LEAN_PATH}")
        raw = LEAN_PATH.read_bytes()
        self.assertEqual(raw.count(bytes([36])), 0)
        code_only = _strip_lean_comments(raw.decode("utf-8"))
        self.assertNotRegex(code_only, r"\bsorry\b")
        self.assertNotRegex(code_only, r"\bimport\s+Mathlib\b")
        self.assertNotRegex(code_only, r"\bdecide\b")
        self.assertNotRegex(code_only, r"\bomega\b")
        for thm in (
            "g3_11_min_degree_window_at_49",
            "n11_link_census_partition_59963",
            "s11_uniqueness_t48_dmax25_window",
            "star_extension_case_mod01_cap",
            "star_extension_case_mod2_cap",
            "star_extension_matching_step_all_mod3",
            "g3_11_to_19_upper_ladder_values",
        ):
            self.assertIn(thm, code_only)

    def test_end_to_end_math_verifications(self) -> None:
        res = self.mod.run_all_verifications()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["g3_3_to_11"], [1, 4, 10, 11, 17, 23, 30, 39, 48])
        self.assertEqual(res["k0_5_class_counts"], [1, 1, 2, 5, 11, 26])
        self.assertEqual(res["k0_5_max_f"], [48, 47, 47, 46, 45, 45])
        self.assertEqual(res["k0_5_max_fprime"], [3, 3, 4, 4, 4, 5])
        self.assertEqual(res["upper_ladder_n11_to_19"], [48, 64, 83, 105, 131, 161, 195, 234, 277])
        self.assertEqual(res["n11_link_census_total"], 59963)


if __name__ == "__main__":
    unittest.main()
