import ast
import hashlib
import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NOTEBOOK_PATH = ROOT / "notebooks" / "colab_erdos_272_lean_l1_l2_l3_build.ipynb"
RECEIPT_PATH = ROOT / "data" / "e272_colab_l1_l2_l3_build_STRAT-CA6A88A757.json"
REPORT_PATH = ROOT / "docs" / "e272_colab_l1_l2_l3_build_STRAT-CA6A88A757.md"
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


class TestErdos272ColabL1L2L3StratCA6A88A757(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.nb = json.loads(NOTEBOOK_PATH.read_text(encoding="utf-8"))
        cls.receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
        cls.report = REPORT_PATH.read_text(encoding="utf-8")

    def test_notebook_structure_syntax_and_root_staging_fix(self):
        self.assertEqual(self.nb["nbformat"], 4)
        code_cells = [c for c in self.nb["cells"] if c.get("cell_type") == "code"]
        self.assertGreaterEqual(len(code_cells), 4)
        full_src = "\n".join("".join(c["source"]) for c in code_cells)
        for c in code_cells:
            ast.parse("".join(c["source"]))
        self.assertIn("FormalConjectures/ErdosProblems/272.lean", full_src)
        self.assertIn("_e272_prereqs", full_src)
        self.assertIn("--trust=0", full_src)
        self.assertIn("BOSLUK-E1", full_src)
        self.assertIn("E272_L1_NonStarredLowerBound.lean", full_src)
        self.assertIn("E272_L2_WitnessThirteenLowerBound.lean", full_src)
        self.assertIn("E272_L3_DegreeTheorem.lean", full_src)

    def test_receipt_invariants_and_zero_host_build(self):
        self.assertEqual(self.receipt["paket_kodu"], "STRAT-CA6A88A757")
        self.assertEqual(self.receipt["durum"], "BASARILI")
        self.assertEqual(self.receipt["maliyet_usd"], 0.0)
        self.assertEqual(self.receipt["bosluk_e1_hatalar"], [])
        self.assertTrue(self.receipt["konak_yuku_sifir_mi"])
        self.assertFalse(self.receipt["konak_gozlem"]["konakta_agir_derleme_yapildi_mi"])

    def test_272_olean_cross_parity_and_l1_l2_l3_integrity(self):
        h = self.receipt["hedefler"]
        t272 = h["272"]
        self.assertEqual(t272["exit_code"], 0)
        self.assertEqual(t272["olean_bytes"], 29536)
        self.assertTrue(t272["colab_ultra_ile_bit_eslesmesi"])
        self.assertRegex(t272["olean_sha256"], SHA256_RE)
        self.assertIn(t272["olean_sha256"], self.report)
        for prev in self.receipt["onceki_colab_ultra_capraz_kanitlar"]:
            self.assertEqual(prev["olean_sha256"], t272["olean_sha256"])

        for key in ("L1", "L2", "L3"):
            item = h[key]
            self.assertEqual(item["exit_code"], 0)
            self.assertFalse(item["has_sorryAx"])
            self.assertRegex(item["source_sha256"], SHA256_RE)
            self.assertRegex(item["olean_sha256"], SHA256_RE)
            self.assertIn(item["olean_sha256"], self.report)
            for ax in item["axioms"]:
                self.assertNotIn("sorryAx", ax)
            lean_path = ROOT / item["repo_dosya"]
            self.assertTrue(lean_path.exists(), f"Missing {lean_path}")
            actual_sha = hashlib.sha256(lean_path.read_bytes()).hexdigest()
            self.assertEqual(actual_sha, item["source_sha256"])
            lean_txt = lean_path.read_text(encoding="utf-8")
            code_only = re.sub(r"/-.*?-/", "", lean_txt, flags=re.S)
            code_only = re.sub(r"--.*", "", code_only)
            self.assertNotIn("native_decide", code_only)
            self.assertNotRegex(code_only, r"\bsorry\b")


if __name__ == "__main__":
    unittest.main()
