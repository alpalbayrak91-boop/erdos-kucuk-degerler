#!/usr/bin/env python3
"""
Unit tests for tools/asymmetric_depth_n10_census_and_thm51_repair.py and
formal/AsymmetricDepthTranspositionLawsAndThm51Repair.lean.
"""

import ast
import fractions
import importlib.util
import pathlib
import unittest


def _load_module():
    root = pathlib.Path(__file__).resolve().parent.parent
    mod_path = root / "tools" / "asymmetric_depth_n10_census_and_thm51_repair.py"
    spec = importlib.util.spec_from_file_location("asym_n10_mod", str(mod_path))
    if spec is None or spec.loader is None:
        raise RuntimeError("Unable to load asymmetric_depth_n10_census_and_thm51_repair")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, root, mod_path


class TestAsymmetricDepthN10AndThm51Repair(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.mod, cls.root, cls.mod_path = _load_module()
        cls.report = cls.mod.run_verification(include_n10=False)

    def test_lexical_and_ast_hygiene(self):
        test_path = pathlib.Path(__file__).resolve()
        lean_path = self.root / "formal" / "AsymmetricDepthTranspositionLawsAndThm51Repair.lean"
        forbidden_host_prefix = "/" + "home" + "/"
        for p in (self.mod_path, test_path, lean_path):
            if not p.exists():
                continue
            raw = p.read_bytes()
            self.assertEqual(raw.count(36), 0, f"Forbidden chr(36) in {p.name}")
            txt = raw.decode("utf-8")
            self.assertNotIn(forbidden_host_prefix, txt, f"Host path leak in {p.name}")
        for py_p in (self.mod_path, test_path):
            tree = ast.parse(py_p.read_text(encoding="utf-8"))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert forbidden in {py_p.name}")

    def test_exact_sequences_and_n9_census(self):
        self.assertEqual(self.report["status"], "VERIFIED")
        self.assertEqual(
            self.report["seq_d1_n2_n10"],
            [0, 0, 0, 0, 8, 152, 3688, 132396, 6920284],
        )
        self.assertEqual(
            self.report["seq_d2_n2_n10"],
            [0, 0, 0, 0, 0, 0, 8, 2608, 1051564],
        )
        self.assertEqual(self.report["seq_d3_n2_n10"], [0] * 9)
        self.assertEqual(
            self.report["seq_gap_n2_n10"],
            [0, 0, 0, 0, 0, 0, 190, 18682, 1193426],
        )
        self.assertEqual(
            self.report["seq_gap2_n2_n10"],
            [0, 0, 0, 0, 0, 0, 0, 2, 7372],
        )
        self.assertEqual(
            self.report["seq_b_only_n2_n10"],
            [0, 0, 0, 0, 0, 0, 0, 36, 1596],
        )
        self.assertEqual(sum(self.mod.EXACT_N10_BREAKDOWN.values()), 7971848)

    def test_n11_depth3_minimum_order_witnesses(self):
        self.assertEqual(self.report["n_min_d0_to_d3"], [1, 6, 8, 11])
        w_list = self.report["n11_depth3_witnesses"]
        self.assertEqual(len(w_list), 5)
        self.assertEqual(w_list[0]["edges"], 26)
        for item in w_list:
            self.assertEqual((item["n"], item["d"], item["tau"]), (11, 3, 3))

    def test_thm51_counterexample_and_clamped_repair(self):
        self.assertEqual(self.mod.jp_unclamped_bound(6, 16), fractions.Fraction(-32, 45))
        self.assertEqual(self.mod.jp_unclamped_bound(6, 14), fractions.Fraction(28, 45))
        self.assertEqual(self.mod.jp_unclamped_bound(7, 20), fractions.Fraction(80, 147))
        self.assertEqual(self.mod.jp_clamped_bound(6, 16), fractions.Fraction(5, 2))
        self.assertEqual(
            self.report["thm51_audit_and_repair"]["cor4_non_monotone_orders"],
            [3, 4, 5, 6, 7, 8, 9, 10],
        )


if __name__ == "__main__":
    unittest.main()
