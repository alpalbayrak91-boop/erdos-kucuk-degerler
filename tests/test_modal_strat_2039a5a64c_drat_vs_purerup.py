"""Unit and deliverable verification tests for STRAT-2039A5A64C (EYLEM-173021).

Covers:
- Workspace discovery of .cnf + (.drat | .drat.xz) pairs
- drat-trim output metric parser (s VERIFIED, s NOT VERIFIED, s DERIVATION, RAT core count)
- drat-trim vs Direct-DRAT Pure-RUP discrepancy (sapma) classifier
- KURAL-3 compliance (zero chr(36), zero ast.Assert statements)
- Live Modal teslim JSON + SHA-256 sidecar verification (all 62 pairs + 3 negative controls)
"""

from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import pathlib
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOL_PATH = REPO_ROOT / "tools" / "modal_strat_2039a5a64c_drat_vs_purerup.py"
TESLIM_JSON = REPO_ROOT / "results" / "strat_2039a5a64c_drat_vs_purerup_teslim.json"
TESLIM_SHA = REPO_ROOT / "results" / "strat_2039a5a64c_drat_vs_purerup_teslim.json.sha256"
REPORT_MD = REPO_ROOT / "denetim" / "STRAT_2039A5A64C_MODAL_DRAT_TRIM_VS_PURE_RUP_RAPORU.md"


def _load_tool_module():
    spec = importlib.util.spec_from_file_location("modal_strat_2039a5a64c_drat_vs_purerup", TOOL_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Could not load spec for {TOOL_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestStrat2039A5A64CModalDratVsPureRup(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.mod = _load_tool_module()

    def test_parse_drat_trim_metrics_verified_zero_rat(self) -> None:
        sample = "\n".join(
            [
                "c parsing input formula with 120 variables and 450 clauses",
                "c 210 of 450 clauses in core",
                "c 88 of 140 lemmas in core using 512 resolution steps",
                "c 0 RAT lemmas in core; 12 redundant literals in core lemmas",
                "s VERIFIED",
            ]
        )
        m = self.mod.parse_drat_trim_metrics(sample)
        self.assertTrue(m["s_verified"])
        self.assertEqual(m["verdict_line"], "s VERIFIED")
        self.assertEqual(m["rat_lemmas_in_core"], 0)
        self.assertEqual(m["core_lemmas"], 88)
        self.assertEqual(m["total_lemmas"], 140)
        self.assertEqual(m["core_clauses"], 210)
        self.assertEqual(m["total_clauses"], 450)

    def test_parse_drat_trim_metrics_verified_with_rat(self) -> None:
        sample = "\n".join(
            [
                "c 2 of 2 clauses in core",
                "c 2 of 2 lemmas in core using 3 resolution steps",
                "c 1 RAT lemmas in core; 0 redundant literals in core lemmas",
                "s VERIFIED",
            ]
        )
        m = self.mod.parse_drat_trim_metrics(sample)
        self.assertTrue(m["s_verified"])
        self.assertEqual(m["rat_lemmas_in_core"], 1)

    def test_parse_drat_trim_metrics_not_verified_derivation(self) -> None:
        sample = "c no empty clause found\ns DERIVATION\n"
        m = self.mod.parse_drat_trim_metrics(sample)
        self.assertFalse(m["s_verified"])
        self.assertEqual(m["verdict_line"], "s DERIVATION")
        self.assertIsNone(m["rat_lemmas_in_core"])

    def test_classify_all_discrepancy_modes(self) -> None:
        c_agree_ok = self.mod.classify_drat_vs_pure_rup(True, True, 0, 0, 0, True, False)
        self.assertEqual(c_agree_ok["category"], "AGREE_VERIFIED_PURE_RUP")
        self.assertFalse(c_agree_ok["has_discrepancy"])

        c_agree_rej = self.mod.classify_drat_vs_pure_rup(False, False, None, None, 0, False, True)
        self.assertEqual(c_agree_rej["category"], "AGREE_REJECTED")
        self.assertFalse(c_agree_rej["has_discrepancy"])

        c_rat = self.mod.classify_drat_vs_pure_rup(True, False, 1, 1, 1, True, False)
        self.assertEqual(c_rat["category"], "SAPMA_DRAT_USES_RAT")
        self.assertTrue(c_rat["has_discrepancy"])

        c_pruned = self.mod.classify_drat_vs_pure_rup(True, False, 0, 0, 3, True, False)
        self.assertEqual(c_pruned["category"], "SAPMA_BACKWARD_PRUNED_DEAD_NON_RUP_OR_OTHER")
        self.assertTrue(c_pruned["has_discrepancy"])

        c_unexp = self.mod.classify_drat_vs_pure_rup(False, True, None, None, 0, True, False)
        self.assertEqual(c_unexp["category"], "SAPMA_PURE_RUP_ONLY_UNEXPECTED")
        self.assertTrue(c_unexp["has_discrepancy"])

    def test_kural3_zero_dollar_and_zero_assert(self) -> None:
        for py_path in (TOOL_PATH, pathlib.Path(__file__).resolve()):
            text = py_path.read_text(encoding="utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"chr(36) found in {py_path}")
            tree = ast.parse(text)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {py_path}")

    def test_live_teslim_json_and_sha256_integrity(self) -> None:
        self.assertTrue(TESLIM_JSON.is_file(), f"Missing {TESLIM_JSON}")
        self.assertTrue(TESLIM_SHA.is_file(), f"Missing {TESLIM_SHA}")
        self.assertTrue(REPORT_MD.is_file(), f"Missing {REPORT_MD}")

        raw = TESLIM_JSON.read_bytes()
        actual_sha = hashlib.sha256(raw).hexdigest()
        recorded_sha = TESLIM_SHA.read_text(encoding="utf-8").strip().split()[0]
        self.assertEqual(actual_sha, recorded_sha)

        report = json.loads(raw.decode("utf-8"))
        validated = self.mod.validate_strat_2039a5a64c_report(report)
        self.assertTrue(validated["valid"])
        self.assertEqual(report["paket_kodu"], "STRAT-2039A5A64C")
        self.assertEqual(report["eylem_id"], "EYLEM-173021")
        self.assertEqual(report["hesap"], "gugilokan7")
        self.assertEqual(report["summary"]["total_pairs"], 62)

        neg = report["negative_controls"]
        self.assertTrue(neg["all_passed"], f"Negative controls did not all pass: {neg}")
        self.assertEqual(len(neg["tests"]), 3)
        rat_test = next(t for t in neg["tests"] if t["name"] == "NEG_3_SYNTHETIC_RAT_ONLY_DIVERGENCE")
        self.assertTrue(rat_test["passed"])
        self.assertTrue(rat_test["drat_trim_verified"])
        self.assertFalse(rat_test["direct_pure_rup_verified"])

        self.assertEqual(REPORT_MD.read_text(encoding="utf-8").count(chr(36)), 0)


if __name__ == "__main__":
    unittest.main()
