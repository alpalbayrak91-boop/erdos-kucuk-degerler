import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA_FILE = ROOT / "data" / "ssf_p_41_139_bound_and_patroll_90015443_audit_STRAT-64224F213D.json"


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


def universal_ub(p: int) -> int:
    k = 1
    while (k + 1) ** 2 + (k + 1) - 1 <= p:
        k += 1
    return k


class TestSsfP41To139UniversalBoundAndPatrollAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.raw = DATA_FILE.read_text(encoding="utf-8")
        cls.data = json.loads(cls.raw)

    def test_currency_and_mcp_metadata(self) -> None:
        self.assertNotIn("$", self.raw)
        meta = self.data["metadata"]
        self.assertEqual(meta["paket_kodu"], "STRAT-64224F213D")
        self.assertEqual(meta["currency"], "USD")
        self.assertEqual(meta["reported_cost_usd"], 0.0)
        self.assertEqual(meta["mcp_connectivity_check"]["status"], "CONNECTED")

    def test_patroll_90015443_audit_tables(self) -> None:
        p1 = self.data["part1_patroll_known_references_audit"]
        self.assertEqual(p1["reexam_90_015_443"]["control_number"], "90/015,443")
        self.assertEqual(p1["reexam_90_015_443"]["target_patent"], "US8972576")
        self.assertEqual(len(p1["US9008055B2"]["candidates"]), 9)
        self.assertEqual(len(p1["US8571286B2"]["candidates"]), 12)
        self.assertGreaterEqual(len(p1["US9008055B2"]["missing_or_unverified_references"]), 2)
        self.assertGreaterEqual(len(p1["US8571286B2"]["missing_or_unverified_references"]), 2)

    def test_universal_bound_and_p41_p43_p139_witnesses(self) -> None:
        p2 = self.data["part2_ssf_universal_bound_and_p139_extension"]
        ext = p2["extended_33_odd_primes_3_to_139"]
        primes = ext["primes"]
        s_sf = ext["S_SF_p"]
        s_vals = ext["S_p"]
        deltas = ext["Delta_p"]
        self.assertEqual(len(primes), 33)
        self.assertEqual(primes[0], 3)
        self.assertEqual(primes[-1], 139)

        for p, sf, s, d in zip(primes, s_sf, s_vals, deltas):
            self.assertEqual(d, s - sf)
            self.assertIn(d, (0, 1))
            self.assertLessEqual(sf * sf + sf - 1, p)
            self.assertLessEqual(sf, universal_ub(p))
            if sf >= 6:
                self.assertGreaterEqual(p, 41)

        b41 = p2["boundary_41_43_verification"]["p_41"]
        b43 = p2["boundary_41_43_verification"]["p_43"]
        self.assertTrue(verify_sidon(41, b41["sf_witness"], True))
        self.assertEqual(len(b41["sf_witness"]), 5)
        self.assertTrue(verify_sidon(43, b43["sf_witness"], True))
        self.assertEqual(len(b43["sf_witness"]), 6)

        p139 = p2["new_exact_extension_p139"]
        self.assertEqual(p139["S_p"], 11)
        self.assertEqual(p139["S_SF_p"], 10)
        self.assertEqual(p139["ub_new_universal"], 11)
        self.assertTrue(verify_sidon(139, p139["s_witness"], False))
        self.assertTrue(verify_sidon(139, p139["sf_witness"], True))


if __name__ == "__main__":
    unittest.main()
