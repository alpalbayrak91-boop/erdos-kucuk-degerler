import json
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
REPORT = ROOT / "reports" / "STRAT-FA51B647C4_konak_swap_272_L1L2L3_dogrulama_20261204.md"
DATA = ROOT / "data" / "strat_fa51b647c4_konak_272_l1_l2_l3_results.json"
EXPECTED_272_SHA256 = "94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144"


class TestStratFa51b647c4Konak272Build(unittest.TestCase):
    def test_files_exist_and_hygiene(self):
        self.assertTrue(REPORT.is_file())
        self.assertTrue(DATA.is_file())
        for p in (REPORT, DATA):
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
            self.assertNotIn("/home/" + "alp/", txt)
        rep = REPORT.read_text(encoding="utf-8")
        self.assertIn("YAPILMAYAN", rep)
        self.assertIn("OLUMSUZ_BULGU", rep)

    def test_targets_metrics_and_272_sha256_parity(self):
        payload = json.loads(DATA.read_text(encoding="utf-8"))
        self.assertEqual(payload["paket_kodu"], "STRAT-FA51B647C4")
        self.assertEqual(payload["host_initial"]["pid_1636776_status"], "NOT_FOUND")
        self.assertEqual(payload["swap_reset"]["rc"], 0)
        self.assertEqual(payload["swap_reset"]["swap_used_after_bytes"], 0)
        by_name = {t["name"]: t for t in payload["targets"]}
        self.assertEqual(by_name["00_literal_272_dot"]["rc"], 1)
        for key in ("01_272_lean_rebuild", "02_L1", "03_L2", "04_L3"):
            t = by_name[key]
            self.assertEqual(t["rc"], 0)
            self.assertGreater(t["elapsed_s"], 0)
            self.assertGreater(t["max_rss_kb"], 0)
            self.assertEqual(len(t["olean_sha256"]), 64)
        self.assertEqual(by_name["01_272_lean_rebuild"]["olean_sha256"], EXPECTED_272_SHA256)


if __name__ == "__main__":
    unittest.main()
