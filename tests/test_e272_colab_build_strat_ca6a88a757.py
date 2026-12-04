import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SUMMARY_PATH = ROOT / "data" / "e272_colab_build_STRAT-CA6A88A757.json"
REPORT_PATH = ROOT / "docs" / "e272_colab_build_STRAT-CA6A88A757.md"
MANIFEST_PATH = ROOT / "data" / "e272_derleme_kaniti_manifest.json"
NOTEBOOK_PATH = ROOT / "notebooks" / "colab_erdos_272_lean_l1_l2_l3_build.ipynb"
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


class TestErdos272ColabBuildStratCa6a88a757(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.summary = json.loads(SUMMARY_PATH.read_text(encoding="utf-8"))
        cls.report = REPORT_PATH.read_text(encoding="utf-8")
        cls.manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        cls.notebook = json.loads(NOTEBOOK_PATH.read_text(encoding="utf-8"))

    def test_272_olean_colab_build_and_cross_parity(self):
        h272 = self.summary["hedefler"]["272"]
        self.assertEqual(h272["rc"], 0)
        self.assertTrue(h272["olean_exists"])
        self.assertEqual(h272["olean_size"], 29536)
        self.assertRegex(h272["olean_sha256"], SHA256_RE)
        self.assertEqual(
            h272["olean_sha256"],
            self.manifest["olean_artefaktlari"][0]["sha256"],
        )
        self.assertIn(h272["olean_sha256"], self.report)
        self.assertEqual(self.summary["konak_agir_derleme_yuku"], 0)
        self.assertTrue(self.summary["oturum_kapatildi"])

    def test_bosluk_e1_honest_recording(self):
        self.assertEqual(self.summary["durum"], "BOSLUK-E1")
        hatalar = self.summary["bosluk_e1_hatalar"]
        self.assertEqual([h["target"] for h in hatalar], ["L1", "L2", "L3"])
        for h in hatalar:
            self.assertEqual(h["code"], "BOSLUK-E1")
            self.assertEqual(h["rc"], 1)
            self.assertIn("must be contained in root directory", h["error"])
        self.assertIn("BOSLUK-E1", self.report)

    def test_notebook_fixes_root_directory_staging(self):
        self.assertEqual(self.notebook["nbformat"], 4)
        joined = "\n".join(
            "".join(cell.get("source", [])) for cell in self.notebook["cells"]
        )
        self.assertIn("_e272_prereqs", joined)
        self.assertIn("shutil.copy2(path, staged)", joined)
        self.assertIn("lake build FormalConjectures/ErdosProblems/272.lean", joined)
        self.assertIn("BOSLUK-E1", joined)


if __name__ == "__main__":
    unittest.main()
