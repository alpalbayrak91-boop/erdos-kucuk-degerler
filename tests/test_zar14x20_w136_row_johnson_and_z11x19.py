"""Unit tests for exact z(11, 19; 3, 2) = 83, 412 / 413 row-trace profile
elimination, and 14 x 20 K_{3,3}-free degree barriers (w >= 135).
"""

import ast
from pathlib import Path
import re
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import zar14x20_w136_row_johnson_and_z11x19_exact as mod  # noqa: E402


class TestZar14x20W136RowJohnsonAndZ11x19(unittest.TestCase):
    def test_01_hygiene_zero_chr36_and_pure_ast_gate(self) -> None:
        py_path = REPO_ROOT / "tools" / "zar14x20_w136_row_johnson_and_z11x19_exact.py"
        lean_path = REPO_ROOT / "formal" / "Zarankiewicz14x20W136RowJohnsonAndZ11x19.lean"
        test_path = Path(__file__).resolve()
        internal_home = "/" + "home" + "/" + "alp"
        for p in (py_path, lean_path, test_path):
            self.assertTrue(p.is_file(), f"Missing file: {p}")
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
            self.assertNotIn(internal_home, txt)

        self.assertEqual(mod.zar14x20_z11x19_gate_bps.__code__.co_names, ())
        tree = ast.parse(py_path.read_text(encoding="utf-8"))
        fns = [
            n for n in tree.body
            if isinstance(n, ast.FunctionDef) and n.name == "zar14x20_z11x19_gate_bps"
        ]
        self.assertEqual(len(fns), 1)
        for sub in ast.walk(fns[0]):
            self.assertNotIsInstance(sub, (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.Try))
        self.assertEqual(mod.zar14x20_z11x19_gate_bps(True, 0, 1, 6), -35000)
        self.assertEqual(mod.zar14x20_z11x19_gate_bps(82, 0, 1, 6), -31000)
        self.assertEqual(mod.zar14x20_z11x19_gate_bps(83, 0, 2, 6), -29000)
        self.assertEqual(mod.zar14x20_z11x19_gate_bps(83, 0, 1, 6), 65500)

    def test_02_witness_83_dual_axis_and_negative_injection(self) -> None:
        res = mod.verify_k32_free_witness_dual_axis()
        self.assertEqual(res["total_ones"], 83)
        self.assertEqual(res["max_col_intersection"], 2)
        self.assertEqual(res["k32_violations"], 0)
        self.assertEqual(res["col_weights_sorted"], [5] * 7 + [4] * 12)

        tampered = list(mod.WITNESS_11X19_COL_MASKS)
        tampered[0] = 31
        tampered[1] = 31
        bad = mod.verify_k32_free_witness_dual_axis(tampered)
        self.assertGreaterEqual(int(bad["k32_violations"]), 10)

    def test_03_master_row_trace_eliminates_412_of_413_profiles(self) -> None:
        for c8, c7, c6, c5, c4 in mod.EXACT_10PT_K22_PARETO:
            self.assertLessEqual(24 * c8 + 17 * c7 + 13 * c6 + 6 * c5 + c4, 30)
        for a in range(12):
            self.assertLessEqual(26 * a, mod.w30(a) + 100)
            if a not in (4, 5):
                self.assertLessEqual(26 * a + 22, mod.w30(a) + 100)

        p_all = mod.enumerate_kst_profiles(11, 19, 85, 90)
        self.assertEqual(len(p_all), 413)
        comp1 = [p for p in p_all if mod.passes_one_col_complement_kst(p, rows=11)]
        self.assertEqual(len(comp1), 102)
        w30_surv = [p for p in p_all if mod.passes_master_row_trace_w30(p)]
        self.assertEqual(w30_surv, [mod.UNIQUE_S85_SURVIVOR])

    def test_04_exact_z11x19_eq_83_and_14x20_degree_barriers(self) -> None:
        rep = mod.run_full_verification(include_external_sat=False)
        self.assertEqual(rep["z_11_19_3_2_exact"], 83)
        self.assertTrue(rep["s83_witness_profile_bitset"]["sat"])
        self.assertFalse(rep["unique_s85_survivor_bitset"]["sat"])
        self.assertTrue(rep["s84_all6_unsat"])
        self.assertEqual(rep["gate_bps"], 65500)

        b = rep["barriers_14x20_w_ge_135"]
        self.assertEqual(b["c14_profiles_w_ge_135"], 0)
        self.assertEqual(b["c13_survivors_w_ge_135"], 0)
        self.assertEqual(b["c12_survivors_w_ge_135"], 0)
        self.assertEqual(b["c11_upper_bound_from_z11x19_eq_83"], 134)

    def test_05_lean_file_scope_and_zero_sorry(self) -> None:
        lean_path = REPO_ROOT / "formal" / "Zarankiewicz14x20W136RowJohnsonAndZ11x19.lean"
        text = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("set_option", text)
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_only)
        for tok in ("sorry", "admit", "native_decide"):
            self.assertIsNone(re.search(rf"\b{tok}\b", code_only))
        for line in code_only.splitlines():
            self.assertFalse(line.lstrip().startswith("axiom "))
        for thm in (
            "witness11x19_valid",
            "pbd10_four4_seven3_impossible",
            "master_row_ineq_from_trace_caps",
            "sum19_le_85_of_row_trace_330",
            "sum19_eq_85_all_four_or_five",
            "cmax_14_le_126",
            "cmax_12_sin_le_98",
            "cmax_13_le_134",
            "cmax_12_le_134",
            "cmax_11_le_134_of_z11x19_le_83",
        ):
            self.assertIn(f"theorem {thm}", text)
            self.assertIn(f"#print axioms {thm}", text)


if __name__ == "__main__":
    unittest.main()
