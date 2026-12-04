import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SEAL_JSON = ROOT / "data" / "e272_host_build_rss_and_sha256_seal_STRAT-3506CD4FB1.json"
SEAL_MD = ROOT / "docs" / "e272_host_build_rss_and_sha256_seal_STRAT-3506CD4FB1.md"
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


class TestErdos272HostBuildRssAndSha256Seal(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(SEAL_JSON.read_text(encoding="utf-8"))
        cls.report = SEAL_MD.read_text(encoding="utf-8")

    def test_host_and_resource_limits(self):
        self.assertEqual(self.data["durum"], "BASARILI")
        self.assertEqual(self.data["maliyet_usd"], 0.0)
        konak = self.data["konak_durumu"]
        self.assertEqual(konak["pid_1636776"], "NOT_RUNNING")
        self.assertEqual(konak["hardlink_procs"], "NONE")
        self.assertFalse(konak["durdurma_gerekli_mi"])
        sinir = self.data["kaynak_sinirlari"]
        self.assertEqual(sinir["nice"], 19)
        self.assertEqual(sinir["taskset"], "0")
        self.assertIn("-j 1", sinir["lean_flags"])

    def test_all_targets_exit_zero_and_rss_measured(self):
        hedefler = self.data["hedefler"]
        expected = ("272", "L1", "L2", "L3_mahokardas1", "L3_hortazork")
        for name in expected:
            entry = hedefler[name]
            self.assertEqual(entry["exit"], 0)
            self.assertGreater(entry["elapsed_sec"], 0.0)
            self.assertGreater(entry["max_rss_kb"], 0)
            self.assertGreater(entry["max_rss_mib"], 0.0)
        peak = max(hedefler[k]["max_rss_kb"] for k in expected)
        self.assertEqual(self.data["bellek_tavani"]["peak_rss_kb_overall"], peak)
        self.assertFalse(self.data["bellek_tavani"]["cgroup_oom_oldu_mu"])

    def test_sha256_cross_parity_and_report_presence(self):
        kayitlar = self.data["sha256_kayitlari"]
        for key in (
            "272_olean_lake",
            "272_olean_fresh",
            "L1_olean",
            "L2_olean",
            "L3_mahokardas1_olean",
            "L3_hortazork_olean",
        ):
            item = kayitlar[key]
            self.assertGreater(item["bytes"], 0)
            self.assertRegex(item["sha256"], SHA256_RE)
            self.assertIn(item["sha256"], self.report)
        self.assertTrue(kayitlar["272_olean_lake"]["capraz_eslesme_STRAT_64D6607FD5"])
        self.assertTrue(kayitlar["L1_olean"]["capraz_eslesme_STRAT_64D6607FD5"])
        self.assertTrue(kayitlar["L2_olean"]["capraz_eslesme_STRAT_64D6607FD5"])
        self.assertTrue(kayitlar["L3_mahokardas1_olean"]["capraz_eslesme_STRAT_64D6607FD5"])
        self.assertTrue(kayitlar["L3_hortazork_olean"]["capraz_eslesme_STRAT_64D6607FD5"])


if __name__ == "__main__":
    unittest.main()
