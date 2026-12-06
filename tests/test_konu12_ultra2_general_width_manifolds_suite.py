#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Strict -O -W error unit test suite for KONU-12 Dalga-8."""

import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "tools")))
import konu12_ultra2_general_width_manifolds_suite as s  # noqa: E402


class TestKonu12Dalga8Suite(unittest.TestCase):
    def test_01_constructive_five_manifolds_all_sizes(self) -> None:
        for n in range(3, 19):
            for w in range(3, 19):
                for kind in ("Cyl", "T0", "Mob", "KE", "KV"):
                    ok, sz = s.verify_constructive_seed(kind, n, w)
                    self.assertTrue(ok, f"{kind}({n},{w}) failed percolation")
                    self.assertEqual(sz, s.pred_b2(kind, n, w))

    def test_02_exact_small_b2_and_plateau_c2_bijection(self) -> None:
        self.assertEqual(s.exact_b2_and_c2_small("Mob", 3, 3), (2, 12))
        self.assertEqual(s.exact_b2_and_c2_small("KE", 3, 3), (2, 18))
        self.assertEqual(s.exact_b2_and_c2_small("KV", 3, 4), (2, 24))
        self.assertEqual(s.exact_b2_and_c2_small("Mob", 3, 7), (3, 96))
        self.assertEqual(s.exact_b2_and_c2_small("KE", 3, 7), (3, 222))
        self.assertEqual(s.exact_b2_and_c2_small("KV", 3, 8), (3, 192))
        self.assertEqual(s.exact_b2_and_c2_small("Mob", 4, 5), (3, 104))
        self.assertEqual(s.exact_b2_and_c2_small("KE", 4, 5), (3, 232))
        self.assertEqual(s.exact_b2_and_c2_small("KV", 4, 6), (3, 208))

    def test_03_plateau_closed_forms_ogf_and_crossover(self) -> None:
        self.assertEqual([s.c2_mob3_plateau_closed(r) for r in range(1, 6)], [12, 96, 624, 3840, 23232])
        self.assertEqual([s.c2_kv3_plateau_closed(r) for r in range(1, 6)], [24, 192, 1248, 7680, 46464])
        self.assertEqual([s.c2_ke3_plateau_closed(r) for r in range(1, 7)], [18, 222, 1722, 11646, 74202, 459150])
        ogf8 = s.ke3_reduced_ogf_terms(8)
        self.assertEqual([6 * x for x in ogf8], [s.c2_ke3_plateau_closed(r) for r in range(1, 9)])
        self.assertLess(s.c2_ke3_plateau_closed(1), s.c2_kv3_plateau_closed(1))
        for r in range(2, 12):
            self.assertLess(s.c2_mob3_plateau_closed(r), s.c2_kv3_plateau_closed(r))
            self.assertLess(s.c2_kv3_plateau_closed(r), s.c2_ke3_plateau_closed(r))

    def test_04_pro11_cinema_pink_zoh_aliasing_audit(self) -> None:
        r = s.audit_pro11_cinema_pink_zoh_aliasing()
        self.assertLess(r["reversal_max_diff"], 1e-14)
        self.assertAlmostEqual(r["vs2_pink"], 6.0, places=9)
        self.assertLess(r["vs2_beta03"], 6.0)
        self.assertGreater(r["naive_lti_beta_b15"], 3.4)
        self.assertLess(abs(r["exact_aliased_zoh_beta_b15"] - 2.0), 0.12)

    def test_05_mulayimabi98_mmd_dro_audit(self) -> None:
        m = s.audit_mulayimabi98_mmd_dro()
        self.assertLess(m["weak_duality_violation_030"], -0.05)
        self.assertGreater(m["alpha_risk_ratio"], 8.25)
        self.assertLessEqual(m["mmd_contam"], m["tight_huber_bound"] + 1e-12)
        self.assertLess(m["risk_tight_sqrt2eps"], m["risk_loose_2eps"] - 0.40)

    def test_06_mulayimabi98_forman_vs_j_times_audit(self) -> None:
        f = s.audit_mulayimabi98_forman_vs_j_times()
        self.assertGreater(f["neg_f_ear"], f["neg_f_bridge"])
        self.assertGreater(f["j_times_bridge"], f["j_times_ear"])
        self.assertIsNone(f["k_frag_forman_8steps"])
        self.assertEqual(f["k_frag_j_times_8steps"], 1)

    def test_07_zero_ascii36_and_zero_hostpath_hygiene(self) -> None:
        root = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
        forbidden = b"/" + b"home" + b"/"
        for rel in (
            "formal/Konu12GeneralWidthManifoldsAndAudits.lean",
            "tools/konu12_ultra2_general_width_manifolds_suite.py",
            "tests/test_konu12_ultra2_general_width_manifolds_suite.py",
            "konu12/konu12_ultra2_dalga8_genel_genislik_ortu_rapor.md",
        ):
            with open(os.path.join(root, rel), "rb") as fh:
                raw = fh.read()
            self.assertNotIn(36, raw)
            self.assertNotIn(forbidden, raw)


if __name__ == "__main__":
    unittest.main()
