import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA_FILE = ROOT / "data" / "ssf_p_41_137_exact_s_and_patroll_90015443_audit_STRAT-A4E0CF10B2.json"


def verify_sidon(p: int, witness: list[int], sum_free: bool) -> bool:
    if len(witness) != len(set(witness)):
        return False
    if any(x < 0 or x >= p for x in witness):
        return False
    wset = set(witness)
    if sum_free and 0 in wset:
        return False
    sums: set[int] = set()
    for i, a in enumerate(witness):
        for j in range(i, len(witness)):
            s = (a + witness[j]) % p
            if s in sums:
                return False
            if sum_free and s in wset:
                return False
            sums.add(s)
    return True


class TestSsfP41To137ExactAndPatrollAudit(unittest.TestCase):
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

    def test_all_32_primes_exact_witnesses_and_zero_nulls(self) -> None:
        rows = self.data["part2_sidon_sum_free_ssf_p"]["table"]
        self.assertEqual(len(rows), 32)
        self.assertEqual(rows[0]["p"], 3)
        self.assertEqual(rows[-1]["p"], 137)
        new_ge_41 = [r for r in rows if r["p"] >= 41]
        self.assertEqual(len(new_ge_41), 21)
        ext_ge_113 = [r for r in rows if r["p"] >= 113]
        self.assertEqual([r["p"] for r in ext_ge_113], [113, 127, 131, 137])

        prev_sf = 0
        for r in rows:
            p = r["p"]
            s_val = r["S_p"]
            sf_val = r["S_SF_p"]
            gap = r["gap_S_minus_S_SF"]
            self.assertIsNotNone(s_val)
            self.assertIsNotNone(sf_val)
            self.assertEqual(gap, s_val - sf_val)
            self.assertIn(gap, (0, 1))
            self.assertGreaterEqual(sf_val, prev_sf)
            prev_sf = sf_val
            self.assertEqual(len(r["s_witness"]), s_val)
            self.assertEqual(len(r["sf_witness"]), sf_val)
            self.assertTrue(verify_sidon(p, r["s_witness"], False), f"S({p}) witness invalid")
            self.assertTrue(verify_sidon(p, r["sf_witness"], True), f"S_SF({p}) witness invalid")
            self.assertLessEqual(s_val * (s_val + 1) // 2, p)
            self.assertLessEqual(sf_val * (sf_val + 3) // 2, p)

    def test_key_boundary_values_and_singer_prime(self) -> None:
        by_p = {r["p"]: r for r in self.data["part2_sidon_sum_free_ssf_p"]["table"]}
        self.assertEqual((by_p[73]["S_p"], by_p[73]["S_SF_p"], by_p[73]["gap_S_minus_S_SF"]), (9, 8, 1))
        self.assertEqual((by_p[79]["S_p"], by_p[79]["S_SF_p"]), (8, 8))
        self.assertEqual((by_p[83]["S_p"], by_p[83]["S_SF_p"]), (8, 8))
        self.assertEqual((by_p[113]["S_p"], by_p[113]["S_SF_p"]), (10, 9))
        self.assertEqual((by_p[127]["S_p"], by_p[127]["S_SF_p"]), (10, 10))
        self.assertEqual((by_p[131]["S_p"], by_p[131]["S_SF_p"]), (10, 10))
        self.assertEqual((by_p[137]["S_p"], by_p[137]["S_SF_p"]), (11, 10))

    def test_patroll_audit_and_urls(self) -> None:
        p1 = self.data["part1_patroll_known_references_audit"]
        self.assertEqual(p1["reexam_90_015_443"]["control_number"], "90/015,443")
        self.assertEqual(p1["reexam_90_015_443"]["target_patent"], "US8972576")
        self.assertGreaterEqual(len(p1["US9008055B2"]["candidates"]), 4)
        self.assertEqual(len(p1["US8571286B2"]["candidates"]), 2)
        self.assertGreaterEqual(len(self.data["source_urls"]), 12)


if __name__ == "__main__":
    unittest.main()
