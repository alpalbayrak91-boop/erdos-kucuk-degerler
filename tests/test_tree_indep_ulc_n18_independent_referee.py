import ast
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import tree_indep_ulc_n18_independent_referee as ref_mod


class TestTreeIndepUlcN18IndependentReferee(unittest.TestCase):
    def test_01_kural3_zero_chr36_and_pure_ast_gate(self):
        py_path = REPO_ROOT / "tools" / "tree_indep_ulc_n18_independent_referee.py"
        lean_path = REPO_ROOT / "formal" / "TreeIndepNewtonVsRealRooted.lean"
        for p in (py_path, lean_path, Path(__file__).resolve()):
            self.assertTrue(p.is_file())
            self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))

        self.assertEqual(ref_mod.tree_ulc_hermite_referee_gate_bps.__code__.co_names, ())
        tree = ast.parse(py_path.read_text(encoding="utf-8"))
        fn_nodes = [
            n for n in tree.body
            if isinstance(n, ast.FunctionDef) and n.name == "tree_ulc_hermite_referee_gate_bps"
        ]
        self.assertEqual(len(fn_nodes), 1)
        for sub in ast.walk(fn_nodes[0]):
            self.assertNotIsInstance(sub, (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.Try))

        self.assertEqual(ref_mod.tree_ulc_hermite_referee_gate_bps(True, 80, 80, 80, 80), -35000)
        self.assertEqual(ref_mod.tree_ulc_hermite_referee_gate_bps(105, 80, 80, 80, 80), -31000)
        self.assertEqual(ref_mod.tree_ulc_hermite_referee_gate_bps(59, 80, 80, 80, 80), -29000)
        self.assertEqual(ref_mod.tree_ulc_hermite_referee_gate_bps(80, 80, 80, 80, 80), 19700)

    def test_02_jordan_hermite_n13_and_prufer_n7_cross_check(self):
        res = ref_mod.run_referee_verification(13)
        self.assertEqual(res["status"], "PASS")
        self.assertTrue(res["prufer_n7_verified"])
        self.assertEqual(res["n17_values"], {"T_17": 48629, "R_17": 2828, "N_17": 38061, "U_17": 35233})
        self.assertEqual(res["n18_values"], {"T_18": 123867, "R_18": 5845, "N_18": 98499, "U_18": 92654})

    def test_03_hermite_certifies_n7_witnesses_and_squarefree_reduction(self):
        p_s222 = [1, 7, 15, 11, 1]
        dp_s222 = [7, 30, 33, 4]
        self.assertTrue(ref_mod.is_newton_ulc(p_s222))
        self.assertFalse(ref_mod.is_real_rooted_hermite(p_s222))
        self.assertTrue(ref_mod.is_real_rooted_hermite(dp_s222))
        self.assertTrue(ref_mod.is_real_rooted_hermite([1, 5, 9, 7, 2]))

    def test_04_n1_to_18_conservation_and_lean_quartic_theorems(self):
        for i in range(18):
            self.assertEqual(
                ref_mod.EXPECTED_REAL_ROOTED_N18[i] + ref_mod.EXPECTED_NON_REAL_ROOTED_N18[i],
                ref_mod.EXPECTED_TOTAL_A000055_N18[i],
            )
            self.assertEqual(
                ref_mod.EXPECTED_REAL_ROOTED_N18[i] + ref_mod.EXPECTED_ULC_NOT_RR_N18[i],
                ref_mod.EXPECTED_NEWTON_ULC_N18[i],
            )
        self.assertEqual(sum(ref_mod.EXPECTED_TOTAL_A000055_N18[:17]), 81137)
        self.assertEqual(sum(ref_mod.EXPECTED_TOTAL_A000055_N18), 205004)

        lean_path = REPO_ROOT / "formal" / "TreeIndepNewtonVsRealRooted.lean"
        text = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("sorry", text)
        self.assertNotIn("native_decide", text)
        self.assertNotIn("axiom ", text)
        for thm in (
            "quarticDiscR_split_identity",
            "ordered_ring_sq_nonneg",
            "quarticDiscR_nonneg_of_split",
            "n7_S222_quartic_cannot_split_ordered_ring",
            "quartic_disc_split_identity",
            "quartic_disc_nonneg_of_split",
            "n7_S222_deriv_cubic_pos_disc",
            "n7_S222_quartic_cannot_split",
            "tree_counts_n1_to_18_conservation",
        ):
            self.assertIn(f"theorem {thm}", text)
            self.assertIn(f"#print axioms {thm}", text)


if __name__ == "__main__":
    unittest.main()
