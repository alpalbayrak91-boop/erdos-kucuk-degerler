"""
Unit test suite for EYLEM-192339 Forensic COI=0 Audit & Kneser Bootstrap Horizon.
Run via: python3 -m unittest discover -s konu12_eylem192339_coi0_20261222
"""
import unittest
from eylem192339_full_audit_and_kneser_horizon import (
    build_kneser,
    enumerate_sn_orbits,
    eval_seed_sequence,
    verify_eylem192339_audit_ledger,
)


class TestEylem192339AndKneserHorizon(unittest.TestCase):
    def test_full_ledger_and_8_external_sources(self) -> None:
        res = verify_eylem192339_audit_ledger()
        self.assertEqual(res["status"], "VERIFIED_EYLEM_192339_FULL_CLOSURE")
        self.assertEqual(res["external_sources_verified"], "8/8")
        self.assertTrue(res["self_coi_recusal_enforced"])
        self.assertEqual(res["gpt_full_md_dunyalab_bytes"], 7556)

    def test_kg83_lazy_t7_and_fast_u5_witnesses(self) -> None:
        _v8, _m8, adj8 = build_kneser(8, 3, lex_comb=True)
        t7 = eval_seed_sequence([0, 46, 20, 24, 4, 6, 7], adj8, 56, strict=True)
        self.assertEqual(t7, [(1, 1), (2, 2), (3, 3), (4, 7), (8, 15), (16, 45), (46, 56)])
        u5 = eval_seed_sequence([0, 1, 2, 7, 36], adj8, 56, strict=True)
        self.assertEqual(u5, [(1, 1), (2, 6), (7, 18), (19, 55), (56, 56)])

    def test_kg83_and_o4_initial_orbits(self) -> None:
        self.assertEqual(enumerate_sn_orbits(8, 3, 3, strict=True), [1, 3, 17])
        self.assertEqual(enumerate_sn_orbits(8, 3, 3, strict=False), [1, 4, 22])
        self.assertEqual(enumerate_sn_orbits(7, 3, 4, strict=True), [1, 3, 14, 75])
        self.assertEqual(enumerate_sn_orbits(7, 3, 4, strict=False), [1, 4, 18, 88])


if __name__ == "__main__":
    unittest.main()
