#!/usr/bin/env python3
"""Strict -O -W error unit test suite for KONU-12 Dalga-5."""

import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "tools")))
import konu12_ultra2_prism3_ogf_mobius3_suite as s  # noqa: E402


class TestKonu12Dalga5Suite(unittest.TestCase):
    def test_01_prism3_closed_form_and_ogf(self) -> None:
        expected_q = [11, 45, 163, 557, 1843, 5977, 19115, 60481, 189699, 590601, 1827099, 5621585]
        actual_q = [s.q_cyl_closed_form(k) for k in range(2, 14)]
        self.assertEqual(actual_q, expected_q)
        self.assertEqual(2 * 7 * s.q_cyl_closed_form(7), 83678)
        self.assertEqual(83734 - 2 * 7 * s.q_cyl_closed_form(7), 56)
        self.assertEqual(2 * 13 * s.q_cyl_closed_form(13), 146161210)

        ogf = s.expand_rational_ogf([0, 0, 11, -76, 196, -220, 92], [1, -11, 48, -104, 112, -48], 22)
        for k in range(2, 22):
            self.assertEqual(ogf[k], s.q_cyl_closed_form(k))

    def test_02_prism3_brute_vs_partition_solver(self) -> None:
        for k in (2, 3):
            c2_brute = s.brute_seed_census(2 * k, twisted=False, seed_size=k + 1)
            t1, _t2, qv, c2_part = s.even_partition_census(k, twisted=False)
            self.assertEqual(c2_brute, c2_part)
            self.assertEqual(t1, 3 ** (k - 1))
            self.assertEqual(qv, s.q_cyl_closed_form(k))

    def test_03_mobius3_even_closed_form_and_chiral_surplus(self) -> None:
        expected_qm = [29, 109, 371, 1185, 3635, 10873, 32043, 93697, 273155]
        actual_qm = [s.q_mob_even_closed_form(k) for k in range(2, 11)]
        self.assertEqual(actual_qm, expected_qm)
        self.assertEqual(s.brute_seed_census(4, twisted=True, seed_size=3), 116)
        self.assertEqual(s.brute_seed_census(6, twisted=True, seed_size=4), 654)
        for k in range(2, 20):
            self.assertGreater(s.q_mob_even_closed_form(k), s.q_cyl_closed_form(k))

    def test_04_mobius3_odd_parity_drop_a086950(self) -> None:
        expected_odd = [12, 60, 224, 720, 2112, 5824]
        self.assertEqual([s.c2_mob_odd_closed_form(m) for m in range(1, 7)], expected_odd)
        for m in (1, 2, 3):
            n = 2 * m + 1
            self.assertEqual(s.brute_seed_census(n, twisted=True, seed_size=m), 0)
            self.assertEqual(s.brute_seed_census(n, twisted=True, seed_size=m + 1), s.c2_mob_odd_closed_form(m))
            self.assertEqual(s.brute_seed_census(n, twisted=False, seed_size=m + 1), 0)

    def test_05_coi0_audits_oeis71532_whittle_erdos889(self) -> None:
        vals = s.oeis_a071532_prefix(25)
        self.assertEqual(vals[:5], [1, 0, 1, 2, 3])
        wh = s.audit_whittle_gate_claims()
        self.assertEqual(wh["claim2_counterexample_score"], 0)
        self.assertTrue(wh["zero_deadline_collision_with_day1"])
        e889 = s.audit_erdos889_exceptions_all_k()
        self.assertEqual(len(e889["exceptions_verified_all_k"]), 8)

    def test_06_zero_ascii36_hygiene(self) -> None:
        root = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
        for rel in (
            "formal/Konu12Prism3ExactOgfMobius3AndAudits.lean",
            "tools/konu12_ultra2_prism3_ogf_mobius3_suite.py",
            "tests/test_konu12_ultra2_prism3_ogf_mobius3_suite.py",
            "konu12/konu12_ultra2_dalga5_prism3_ogf_mobius3_rapor.md",
        ):
            with open(os.path.join(root, rel), "rb") as fh:
                raw = fh.read()
            self.assertNotIn(36, raw)


if __name__ == "__main__":
    unittest.main()
