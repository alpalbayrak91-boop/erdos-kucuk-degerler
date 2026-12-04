import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from ssf_p_modal_runner import exact_s_sf_python, verify_sum_free_sidon_witness

DATA_FILE = ROOT / "data" / "ssf_p_41_109_and_patroll_90015443_audit_STRAT-A4E0CF10B2.json"


class TestSsfP41To109AndPatrollAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = DATA_FILE.read_text(encoding="utf-8")
        cls.data = json.loads(cls.raw)

    def test_currency_and_metadata(self) -> None:
        self.assertNotIn("$", self.raw)
        meta = self.data["metadata"]
        self.assertEqual(meta["paket_kodu"], "STRAT-A4E0CF10B2")
        self.assertEqual(meta["currency"], "USD")
        self.assertEqual(meta["reported_cost_usd"], 0.0)
        self.assertEqual(meta["alp_bulut_cpu_seconds_used"], 0.0)
        self.assertTrue(meta["timestamp_utc"].endswith("Z"))

    def test_all_28_witnesses_valid(self) -> None:
        rows = self.data["part2_sidon_sum_free_ssf_p"]["table"]
        self.assertEqual(len(rows), 28)
        self.assertEqual(rows[0]["p"], 3)
        self.assertEqual(rows[-1]["p"], 109)
        new_rows = [r for r in rows if r["p"] >= 41]
        self.assertEqual(len(new_rows), 17)
        for r in rows:
            p = r["p"]
            k = r["S_SF_p"]
            self.assertEqual(len(r["sf_witness"]), k)
            self.assertTrue(verify_sum_free_sidon_witness(p, r["sf_witness"]))
            self.assertLessEqual(k * (k + 3) // 2, p)

    def test_independent_exact_cross_check_up_to_43(self) -> None:
        rows = {r["p"]: r for r in self.data["part2_sidon_sum_free_ssf_p"]["table"]}
        for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
            val, wit = exact_s_sf_python(p)
            self.assertEqual(val, rows[p]["S_SF_p"], f"Mismatch at p={p}")
            self.assertTrue(verify_sum_free_sidon_witness(p, wit))

    def test_patroll_audit_and_urls(self) -> None:
        p1 = self.data["part1_patroll_known_references_audit"]
        self.assertEqual(p1["reexam_90_015_443"]["control_number"], "90/015,443")
        self.assertEqual(p1["reexam_90_015_443"]["target_patent"], "US8972576")
        self.assertEqual(len(p1["US9008055B2"]["candidates"]), 4)
        self.assertEqual(len(p1["US8571286B2"]["candidates"]), 2)
        self.assertGreaterEqual(len(self.data["source_urls"]), 10)


if __name__ == "__main__":
    unittest.main()
