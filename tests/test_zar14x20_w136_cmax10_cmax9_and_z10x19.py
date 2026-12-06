"""Unit tests for exact z(10, 19; 3, 2) = 79, z(10, 19; 2, 3) = 68,
z(4, 19; 3, 3) = 46, and 508 / 520 column-degree profile elimination on
14 x 20 K_{3,3}-free matrices at w = 136 (c_max <= 10 -> c_max in {7, 8}).
"""

import ast
from pathlib import Path
import re
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import zar14x20_w136_cmax10_cmax9_and_z10x19_verifier as mod  # noqa: E402


class TestZar14x20W136Cmax10Cmax9AndZ10x19(unittest.TestCase):
    def test_01_hygiene_zero_chr36_and_pure_ast_gate(self) -> None:
        py_path = REPO_ROOT / "tools" / "zar14x20_w136_cmax10_cmax9_and_z10x19_verifier.py"
        lean_path = REPO_ROOT / "formal" / "Zarankiewicz14x20W136Cmax10Cmax9AndZ10x19.lean"
        cert_path = REPO_ROOT / "data" / "zar14x20_w136_cmax10_cmax9_certificates.json"
        test_path = Path(__file__).resolve()
        internal_home = "/" + "home" + "/" + "alp"
        for p in (py_path, lean_path, cert_path, test_path):
            self.assertTrue(p.is_file(), f"Missing file: {p}")
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
            self.assertNotIn(internal_home, txt)

        py_tree = ast.parse(py_path.read_text(encoding="utf-8"))
        assert_nodes = [n for n in ast.walk(py_tree) if isinstance(n, ast.Assert)]
        self.assertEqual(assert_nodes, [])

        ast_res = mod.audit_pure_ast_gate()
        self.assertEqual(ast_res["co_names"], [])
        self.assertEqual(ast_res["forbidden_ast_nodes"], 0)
        self.assertEqual(ast_res["chr36_bytes"], 0)
        self.assertEqual(mod.zar14x20_w136_cmax10_cmax9_gate_bps(True, 68, 4, 105, 249, 508), -35000)
        self.assertEqual(mod.zar14x20_w136_cmax10_cmax9_gate_bps(78, 68, 4, 105, 249, 508), -31000)
        self.assertEqual(mod.zar14x20_w136_cmax10_cmax9_gate_bps(79, 68, 4, 104, 249, 508), -29000)
        self.assertEqual(mod.zar14x20_w136_cmax10_cmax9_gate_bps(79, 68, 4, 105, 249, 508), 68500)

    def test_02_witnesses_and_negative_tamper_injection(self) -> None:
        w_k32 = mod.verify_witness_k_st_free(mod.WITNESS_10X19_K32_COL_MASKS, 10, 19, 3, 2)
        self.assertEqual(w_k32["total_ones"], 79)
        self.assertEqual(w_k32["kst_violations"], 0)
        self.assertEqual(w_k32["col_weights_sorted"], [5] * 4 + [4] * 14 + [3])

        bad_k32 = list(mod.WITNESS_10X19_K32_COL_MASKS)
        bad_k32[0] = 31
        bad_k32[1] = 31
        self.assertGreaterEqual(
            mod.verify_witness_k_st_free(bad_k32, 10, 19, 3, 2)["kst_violations"], 10
        )

        w_k23 = mod.verify_witness_k_st_free(mod.WITNESS_10X19_K23_COL_MASKS, 10, 19, 2, 3)
        self.assertEqual(w_k23["total_ones"], 68)
        self.assertEqual(w_k23["kst_violations"], 0)
        self.assertEqual(w_k23["col_weights_sorted"], [4] * 11 + [3] * 8)
        self.assertEqual(w_k23["row_weights_sorted"], [7] * 8 + [6] * 2)

        w_4x19 = mod.verify_witness_k_st_free(mod.WITNESS_4X19_K33_COL_MASKS, 4, 19, 3, 3)
        self.assertEqual(w_4x19["total_ones"], 46)
        self.assertEqual(w_4x19["kst_violations"], 0)

    def test_03_w24_inequality_and_tamper_rejection(self) -> None:
        for a in range(11):
            self.assertLessEqual(17 * a, mod.w24(a) + 60)
            if a not in (4, 5):
                self.assertLessEqual(17 * a + 9, mod.w24(a) + 60)

        cls, nvars, _ = mod.build_10x19_k32_cnf((5,) * 5 + (4,) * 14)
        with self.assertRaises(ValueError):
            mod.verify_pure_rup_lrat(cls, nvars, "99999 0 1 2 0\n")

        degs, cuts = mod.build_1col_mir_cuts(10, {7: 12, 6: 7})
        with self.assertRaises(ValueError):
            mod.verify_farkas_cut_certificate(10, degs, cuts, 100, [["deg_ub(6)", 1]], "126")

    def test_04_full_bundle_verification_508_of_520(self) -> None:
        rep = mod.run_full_verification()
        self.assertEqual(rep["z_10_19_3_2_exact"], 79)
        self.assertEqual(rep["z_10_19_2_3_exact"], 68)
        self.assertEqual(rep["z_4_19_3_3_exact"], 46)
        self.assertEqual(rep["gate_bps"], 68500)

        zf = rep["z10x19_k32_funnel"]
        self.assertEqual(zf["kst_profiles_75_to_86"], 1362)
        self.assertEqual(zf["w24_survivors_75_to_86"], 190)
        self.assertEqual(zf["w24_survivors_80_to_86"], 4)
        self.assertEqual(zf["total_pure_rup_steps"], 6372)

        wf = rep["w136_14x20_cmax_le_10_funnel"]
        self.assertEqual(wf["total_kst_profiles"], 520)
        self.assertEqual(wf["by_cmax_total"], {"10": 105, "9": 249, "8": 161, "7": 5})
        self.assertEqual(wf["by_cmax_eliminated"], {"10": 105, "9": 249, "8": 150, "7": 4})
        self.assertEqual(wf["by_cmax_open"], {"10": 0, "9": 0, "8": 11, "7": 1})
        self.assertEqual(wf["stage_counts"]["total_eliminated"], 508)
        self.assertEqual(wf["stage_counts"]["total_open"], 12)
        self.assertEqual(wf["cmax_10_analytic_cap_from_z10x19_eq_79"], 135)
        self.assertEqual(tuple(wf["open_frontier_12_profiles"]), mod.EXPECTED_OPEN_12_PROFILES)

    def test_05_lean_file_scope_and_zero_sorry_decide(self) -> None:
        lean_path = REPO_ROOT / "formal" / "Zarankiewicz14x20W136Cmax10Cmax9AndZ10x19.lean"
        text = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("set_option", text)
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_only)
        for tok in ("sorry", "admit", "native_decide", "decide"):
            self.assertIsNone(re.search(rf"\b{tok}\b", code_only))
        for line in code_only.splitlines():
            self.assertFalse(line.lstrip().startswith("axiom "))
            self.assertFalse(line.lstrip().startswith("import "))
        for thm in (
            "witness10x19_k32_valid",
            "witness10x19_k23_valid",
            "witness4x19_k33_valid",
            "sum19_le_68_of_k23_pair_cap",
            "z10x19_23_row_partition_balance",
            "z4x19_33_upper_46",
            "four_size4_blocks_in_9pts_impossible",
            "master_9pt_row_ineq_w24",
            "sum19_le_81_of_row_trace_240",
            "sum19_eq_81_all_four_or_five",
            "cmax_10_le_135_of_z10x19_le_79",
            "nine_pt_inter2_row_deg_le_7",
            "q1_cmax9_13_deg7_impossible",
            "q2_cmax9_14_deg7_impossible",
            "c8_supp_c1_triple_pigeonhole_contradiction",
            "w136_ordered_row_pairs_ge_1188",
        ):
            self.assertIn(f"theorem {thm}", text)
            self.assertIn(f"#print axioms {thm}", text)


if __name__ == "__main__":
    unittest.main()
