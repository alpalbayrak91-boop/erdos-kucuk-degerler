import hashlib
import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST_PATH = ROOT / "data" / "e272_derleme_kaniti_manifest.json"
REPORT_PATH = ROOT / "DERLEME_KANITI_63669.md"
L3_LEAN_PATH = ROOT / "formal" / "E272_L3_DegreeTheorem.lean"
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


class TestErdos272DerlemeKaniti(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
        cls.report = REPORT_PATH.read_text(encoding="utf-8")

    def test_status_and_cost_invariants(self):
        self.assertEqual(self.manifest["durum_etiketi"], "KANITLI")
        self.assertEqual(self.manifest["maliyet_usd"], 0.0)
        self.assertIn("KANITLI", self.report)
        self.assertNotIn("RAPORDA_KALDI", self.report)

    def test_olean_artifacts_and_sha256_cross_consistency(self):
        artifacts = self.manifest["olean_artefaktlari"]
        self.assertGreaterEqual(len(artifacts), 3)
        colab = artifacts[0]
        sandbox = artifacts[1]
        self.assertEqual(colab["kaynak"], "colab_ultra_izole")
        self.assertEqual(sandbox["kaynak"], "izole_sandbox_vm")
        self.assertEqual(colab["exit_code"], 0)
        self.assertEqual(sandbox["exit_code"], 0)
        self.assertEqual(colab["boyut_bayt"], 29536)
        self.assertEqual(colab["sha256"], sandbox["sha256"])
        for art in artifacts:
            self.assertRegex(art["sha256"], SHA256_RE)
            self.assertIn(art["sha256"], self.report)

    def test_l1_l2_l3_axioms_and_l3_source_integrity(self):
        hedefler = self.manifest["hedefler"]
        for key in ("L1", "L2", "L3"):
            entry = hedefler[key]
            self.assertEqual(entry["durum"], "DERLENDI")
            self.assertEqual(entry["exit_code"], 0)
            self.assertRegex(entry["sha256"], SHA256_RE)
            self.assertIn(entry["sha256"], self.report)
            self.assertNotIn("sorryAx", entry["aksiyomlar"])
        self.assertFalse(hedefler["L1"]["decide_kullaniyor_mu"])
        self.assertTrue(hedefler["L2"]["decide_kullaniyor_mu"])
        self.assertTrue(hedefler["L3"]["decide_kullaniyor_mu"])
        self.assertRegex(hedefler["L3"]["olean_sha256"], SHA256_RE)
        self.assertIn(hedefler["L3"]["olean_sha256"], self.report)
        self.assertTrue(L3_LEAN_PATH.exists())
        actual_sha = hashlib.sha256(L3_LEAN_PATH.read_bytes()).hexdigest()
        self.assertEqual(actual_sha, hedefler["L3"]["sha256"])
        l3_text = L3_LEAN_PATH.read_text(encoding="utf-8")
        self.assertNotIn("native_decide", l3_text)
        self.assertIn("theorem card_le_choose_two_of_avoider", l3_text)
        self.assertIn("theorem card_filter_mem_le_choose_two", l3_text)

    def test_host_audit_and_load_threshold_gate(self):
        denetim = self.manifest["konak_denetimi"]
        self.assertFalse(denetim["pid_1636776_aktif_mi"])
        self.assertFalse(denetim["hardlink_aktif_mi"])
        esik = denetim["yuk_esigi"]
        self.assertEqual(esik, 20.0)
        self.assertEqual(
            denetim["olcum_1811_utc"]["esik_alti_mi"],
            denetim["olcum_1811_utc"]["load_1m"] < esik,
        )
        self.assertEqual(
            denetim["olcum_2005_utc"]["esik_alti_mi"],
            denetim["olcum_2005_utc"]["load_1m"] < esik,
        )


if __name__ == "__main__":
    unittest.main()
