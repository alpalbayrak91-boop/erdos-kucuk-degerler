import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
JSON_PATH = ROOT / "data" / "colab_e272_272_l1_l2_l3_STRAT-CA6A88A757.json"
LOG_PATH = ROOT / "docs" / "colab_e272_272_l1_l2_l3_STRAT-CA6A88A757.log"
MD_PATH = ROOT / "docs" / "colab_e272_272_l1_l2_l3_STRAT-CA6A88A757.md"
NB_PATH = ROOT / "notebooks" / "colab_erdos_272_lean_l1_l2_l3_build.ipynb"
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


class TestColabE272BuildStratCa6a88a757(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(JSON_PATH.read_text(encoding="utf-8"))
        cls.log = LOG_PATH.read_text(encoding="utf-8")
        cls.md = MD_PATH.read_text(encoding="utf-8")
        cls.nb = json.loads(NB_PATH.read_text(encoding="utf-8"))

    def test_status_zero_host_build_and_cost(self):
        self.assertEqual(self.data["paket_kodu"], "STRAT-CA6A88A757")
        self.assertEqual(self.data["durum"], "BASARILI")
        self.assertEqual(self.data["maliyet_usd"], 0.0)
        self.assertFalse(self.data["konak_agir_derleme_yapildi_mi"])
        self.assertEqual(self.data["bosluk_e1_hatalar"], [])
        self.assertTrue(self.data["colab_oturum"]["oturum_kapatildi"])

    def test_all_four_targets_sha256_and_axioms(self):
        hedefler = self.data["hedefler"]
        for key in ("272", "L1", "L2", "L3"):
            item = hedefler[key]
            self.assertEqual(item["rc"], 0)
            self.assertTrue(item["olean_exists"])
            self.assertGreater(item["olean_size"], 0)
            self.assertRegex(item["source_sha256"], SHA256_RE)
            self.assertRegex(item["olean_sha256"], SHA256_RE)
            self.assertIn(item["olean_sha256"], self.log)
            self.assertIn(item["olean_sha256"], self.md)
        for key in ("L1", "L2", "L3"):
            self.assertFalse(hedefler[key]["has_sorryAx"])
            self.assertTrue(len(hedefler[key]["axioms"]) >= 1)
            for ax in hedefler[key]["axioms"]:
                self.assertNotIn("sorryAx", ax)
                self.assertIn("propext", ax)

    def test_notebook_structure_and_root_copy_fix(self):
        self.assertEqual(self.nb["nbformat"], 4)
        self.assertGreaterEqual(len(self.nb["cells"]), 5)
        joined = "\n".join("".join(c.get("source", [])) for c in self.nb["cells"])
        self.assertIn("FormalConjectures/ErdosProblems/272.lean", joined)
        self.assertIn("shutil.copy2(", joined)
        self.assertIn("BOSLUK-E1", joined)


if __name__ == "__main__":
    unittest.main()
