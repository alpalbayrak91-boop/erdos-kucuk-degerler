import ast
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import tree_indep_newton_vs_real_rooted_verifier as mod


class TestTreeIndepNewtonVsRealRootedVerifier(unittest.TestCase):
    def test_01_kural3_zero_chr36_and_pure_ast_gate(self):
        py_path = REPO_ROOT / "tools" / "tree_indep_newton_vs_real_rooted_verifier.py"
        lean_path = REPO_ROOT / "formal" / "TreeIndepNewtonVsRealRooted.lean"
        for p in (py_path, lean_path, Path(__file__).resolve()):
            self.assertTrue(p.is_file())
            self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))

        self.assertEqual(mod.tree_indep_newton_vs_real_rooted_gate_bps.__code__.co_names, ())
        tree = ast.parse(py_path.read_text(encoding="utf-8"))
        fn_nodes = [
            n for n in tree.body
            if isinstance(n, ast.FunctionDef) and n.name == "tree_indep_newton_vs_real_rooted_gate_bps"
        ]
        self.assertEqual(len(fn_nodes), 1)
        for sub in ast.walk(fn_nodes[0]):
            self.assertNotIsInstance(sub, (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.Try))

        self.assertEqual(mod.tree_indep_newton_vs_real_rooted_gate_bps(True, 80, 80, 80, 80), -35000)
        self.assertEqual(mod.tree_indep_newton_vs_real_rooted_gate_bps(105, 80, 80, 80, 80), -31000)
        self.assertEqual(mod.tree_indep_newton_vs_real_rooted_gate_bps(59, 80, 80, 80, 80), -29000)
        self.assertEqual(mod.tree_indep_newton_vs_real_rooted_gate_bps(80, 80, 80, 80, 80), 19700)

    def test_02_exact_enumeration_n1_to_12_and_n7_witnesses(self):
        res = mod.run_self_test(12)
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["n7_witness_discriminants"]["S_1_1_4_quartic"], -563)
        self.assertEqual(res["n7_witness_discriminants"]["S_2_2_2_quartic"], -643)
        self.assertEqual(res["n7_witness_discriminants"]["DS_3_2_deriv2_cubic"], -29376)

    def test_03_conservation_n1_to_16_constants(self):
        for i in range(16):
            self.assertEqual(
                mod.EXPECTED_REAL_ROOTED[i] + mod.EXPECTED_NON_REAL_ROOTED[i],
                mod.EXPECTED_TOTAL_A000055[i],
            )
            self.assertEqual(
                mod.EXPECTED_REAL_ROOTED[i] + mod.EXPECTED_NEWTON_NOT_RR[i],
                mod.EXPECTED_NEWTON_ULC[i],
            )
        self.assertEqual(sum(mod.EXPECTED_TOTAL_A000055), 32508)

    def test_04_lean_file_theorems_and_zero_sorry(self):
        lean_path = REPO_ROOT / "formal" / "TreeIndepNewtonVsRealRooted.lean"
        text = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("sorry", text)
        self.assertNotIn("native_decide", text)
        self.assertNotIn("axiom ", text)
        for thm in (
            "cubic_disc_split_identity",
            "cubic_disc_nonneg_of_split",
            "n7_three_witnesses_indep_polys",
            "n7_three_witnesses_strict_newton",
            "n7_three_witnesses_negative_discriminants",
            "n7_deriv_cubics_cannot_split",
            "tree_counts_n1_to_16_conservation",
        ):
            self.assertIn(f"theorem {thm}", text)
            self.assertIn(f"#print axioms {thm}", text)


if __name__ == "__main__":
    unittest.main()
