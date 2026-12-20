"""Unit tests for KOMUTAN-DALGA-20261220-08-alchengtang7 deliverables."""
from __future__ import annotations

import ast
import importlib.util
from pathlib import Path
import re
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
VERIFIER_PATH = REPO_ROOT / "tools" / "verify_dalga08_e272_e643_e864_e1100_20261220.py"
LEAN_FILES = (
    REPO_ROOT / "formal" / "Erdos272G0LadderAndH1Pure_20261220.lean",
    REPO_ROOT / "formal" / "Erdos272M9W7CrossIntersectingLB_20261220.lean",
    REPO_ROOT / "formal" / "Erdos643KMissingLinkBound_20261220.lean",
)


def _load_verifier():
    spec = importlib.util.spec_from_file_location("verify_dalga08_20261220", VERIFIER_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"unable to load verifier from {VERIFIER_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-.*?-\/", " ", text, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", " ", no_block)


class TestDalga08E272E643E864E1100(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.mod = _load_verifier()

    def test_verifier_hygiene_zero_bare_asserts_and_zero_ascii36(self) -> None:
        raw = VERIFIER_PATH.read_bytes()
        self.assertEqual(raw.count(bytes([36])), 0)
        tree = ast.parse(raw.decode("utf-8"), filename=str(VERIFIER_PATH))
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)

    def test_pure_init_lean_files_exist_and_have_no_sorry_or_mathlib(self) -> None:
        expected_theorems = {
            "Erdos272G0LadderAndH1Pure_20261220.lean": (
                "g0_eq_iff_same_odd_ladder",
                "multi_ladder_deficit_all",
                "g0_bad_pairs_lower_bound",
                "phiH1_injective_on_family",
                "h1_unconditional_avoider_budget_bound",
            ),
            "Erdos272M9W7CrossIntersectingLB_20261220.lean": (
                "cross_intersecting_2graph_LB1",
                "cross_intersecting_2graph_LB2",
                "m9w7_high_deg_c1_unconditional_e12_deficit",
            ),
            "Erdos643KMissingLinkBound_20261220.lean": (
                "double_overlap_missing_edges_lb",
                "forced_linearity_k_le_n_minus_6",
                "linear_charged_plus_free_bound",
                "erdos643_universal_star_link_bound_k_le_n_minus_6",
                "kn5_nonlinear_isolation_strict_bound",
            ),
        }
        for path in LEAN_FILES:
            self.assertTrue(path.is_file(), f"missing Lean file: {path}")
            raw = path.read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0)
            code_only = _strip_lean_comments(raw.decode("utf-8"))
            self.assertNotRegex(code_only, r"\bsorry\b")
            self.assertNotRegex(code_only, r"\bimport\s+Mathlib\b")
            for thm in expected_theorems[path.name]:
                self.assertIn(thm, code_only)

    def test_end_to_end_verification_suite(self) -> None:
        res = self.mod.run_all_verifications()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["g0_edges_pm32"], 64)
        self.assertEqual(
            res["bad_pair_lbs_m3_13"],
            [0, 1, 2, 5, 8, 13, 18, 25, 32, 41, 50],
        )
        self.assertEqual(
            res["ce4_deficits"],
            {"CE-4a": -19, "CE-4b": -19, "CE-4c": -18, "CE-4d": -7, "CE-4e": -21},
        )
        self.assertEqual(
            res["e643_S_6_15"],
            [11, 17, 23, 30, 39, 48, 58, 70, 82, 95],
        )
        self.assertEqual(res["e1100_sf_1_6"], [1, 2, 4, 7, 13, 22])
        self.assertEqual(res["e1100_k7_tau_perp"], 38)


if __name__ == "__main__":
    unittest.main()
