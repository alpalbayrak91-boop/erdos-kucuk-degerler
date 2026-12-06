#!/usr/bin/env python3
"""Strict -O -W error unit test suite for KONU-12 Dalga-7."""

import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "tools")))
import konu12_ultra2_width4_bundles_suite as s  # noqa: E402


class TestKonu12Dalga7Suite(unittest.TestCase):
    def test_01_five_c4_bundles_closed_forms_and_midpoint(self) -> None:
        self.assertEqual([s.q_t0_closed(k) for k in range(2, 8)], [36, 192, 896, 3952, 16896, 70784])
        self.assertEqual([s.q_tpi_closed(k) for k in range(2, 8)], [36, 176, 832, 3760, 16384, 69504])
        self.assertEqual([s.q_ke_closed(k) for k in range(2, 8)], [36, 184, 864, 3856, 16640, 70144])
        self.assertEqual([s.q_kv_closed(k) for k in range(2, 8)], [72, 328, 1360, 5408, 21184, 82816])
        for k in range(3, 15):
            self.assertEqual(2 * s.q_ke_closed(k), s.q_t0_closed(k) + s.q_tpi_closed(k))
            self.assertLess(s.q_tpi_closed(k), s.q_ke_closed(k))
            self.assertLess(s.q_ke_closed(k), s.q_t0_closed(k))
            self.assertLess(s.q_t0_closed(k), s.q_kv_closed(k))

    def test_02_chiral_duality_and_p4_parity_inversion_brute(self) -> None:
        self.assertEqual(s.brute_w4_census(3, "T_pi2", 2), 24)
        self.assertEqual(s.brute_w4_census(3, "K_V", 2), 24)
        self.assertEqual(s.brute_w4_census(3, "T0", 2), 0)
        self.assertEqual(s.brute_w4_census(5, "T_pi2", 3), 120)
        self.assertEqual(s.brute_w4_census(5, "K_V", 3), 120)
        self.assertEqual(s.brute_w4_census(4, "CylP4", 3), 0)
        self.assertEqual(s.brute_w4_census(4, "MobP4", 3), 128)

    def test_03_pro8_rna_leak_audit(self) -> None:
        r = s.audit_pro8_rna_leak()
        self.assertTrue(r["triple_weak_valid_and_canonical"])
        self.assertTrue(r["knot_weak_valid_and_canonical"])

    def test_04_pro11_jury_shared_bias_audit(self) -> None:
        j = s.audit_pro11_jury_shared_bias()
        self.assertAlmostEqual(j["rho_star_exact"], 0.5625, places=6)
        self.assertGreater(j["acc_rho050"], 0.96)
        self.assertAlmostEqual(j["acc_rho_star"], 0.90, places=5)
        self.assertAlmostEqual(j["acc_rho080"], 0.80, places=3)

    def test_05_mulayimabi98_kuramoto_goldilocks_audit(self) -> None:
        k = s.audit_mulayimabi98_kuramoto_goldilocks()
        self.assertGreater(k["k2_crit_exact"], 0.60)
        self.assertGreater(k["mean_r1_k2_06"], k["mean_r1_k2_00"])

    def test_06_zero_ascii36_hygiene(self) -> None:
        root = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
        for rel in (
            "formal/Konu12Width4BundlesKleinSplittingAndAudits.lean",
            "tools/konu12_ultra2_width4_bundles_suite.py",
            "tests/test_konu12_ultra2_width4_bundles_suite.py",
            "konu12/konu12_ultra2_dalga7_genislik4_klein_rapor.md",
        ):
            with open(os.path.join(root, rel), "rb") as fh:
                raw = fh.read()
            self.assertNotIn(36, raw)


if __name__ == "__main__":
    unittest.main()
