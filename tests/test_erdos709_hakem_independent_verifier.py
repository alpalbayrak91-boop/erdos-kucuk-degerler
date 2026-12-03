#!/usr/bin/env python3
"""Unit tests for IS-BLG-2F8D57D2 Erdos Problem 709 Independent Referee Verifier."""

from __future__ import annotations

import unittest
from pathlib import Path

from tools.erdos709_hakem_independent_verifier import (
    count_n6_k2_witnesses_for_m,
    family1_crt_witness,
    family2_mirror_crt_witness,
    has_distinct_multiples,
    solve_congruences,
)


class TestErdos709HakemAudit(unittest.TestCase):
    def test_01_m19_minimal_witness_and_n7_n8_extensions(self) -> None:
        w19 = family1_crt_witness(19)
        self.assertIsNotNone(w19)
        assert w19 is not None
        self.assertEqual(w19["start"], 1407302)
        self.assertEqual(w19["length"], 38)
        self.assertEqual(w19["period_lcm"], 3023280)
        self.assertFalse(has_distinct_multiples(w19["A"], 1407302, 38))
        self.assertFalse(has_distinct_multiples([2] + w19["A"], 1407302, 38))
        self.assertFalse(has_distinct_multiples([2, 3] + w19["A"], 1407302, 38))

    def test_02_family1_necessary_and_sufficient_crt_density_8_15(self) -> None:
        for m in range(19, 80):
            congs = [(0, m), (0, m - 2), (-1, m - 1), (-1, m - 3), (-4, m - 4), (-4, m - 6)]
            sol = solve_congruences(congs)
            iff_cond = (m % 3 != 0) and (m % 5 != 1)
            self.assertEqual(sol is not None, iff_cond)
            if iff_cond:
                w = family1_crt_witness(m)
                assert w is not None
                self.assertFalse(has_distinct_multiples(w["A"], w["start"], w["length"]))

    def test_03_mirror_family2_necessary_and_sufficient_crt_density_8_15(self) -> None:
        for m in range(19, 80):
            congs = [(0, m), (0, m - 3), (0, m - 4), (-2, m - 2), (-2, m - 5), (-2, m - 6)]
            sol = solve_congruences(congs)
            iff_cond = (m % 3 != 0) and (m % 5 != 0)
            self.assertEqual(sol is not None, iff_cond)
            if iff_cond:
                w = family2_mirror_crt_witness(m)
                assert w is not None
                self.assertFalse(has_distinct_multiples(w["A"], w["start"], w["length"]))

    def test_04_dual_family_union_covers_all_non_multiples_of_3(self) -> None:
        for m in range(19, 100):
            has_either = (family1_crt_witness(m) is not None) or (family2_mirror_crt_witness(m) is not None)
            self.assertEqual(has_either, m % 3 != 0)

    def test_05_m18_to_21_exact_witness_counts_and_m20_super2m(self) -> None:
        self.assertEqual(count_n6_k2_witnesses_for_m(18), (0, 0))
        self.assertEqual(count_n6_k2_witnesses_for_m(19), (4, 2))
        self.assertEqual(count_n6_k2_witnesses_for_m(20), (4, 1))
        self.assertEqual(count_n6_k2_witnesses_for_m(21), (0, 0))
        w20 = family1_crt_witness(20)
        assert w20 is not None
        self.assertEqual(w20["A"], [14, 16, 17, 18, 19, 20])
        self.assertEqual(w20["x0"], 790380)
        self.assertEqual(w20["start"], 790370)
        self.assertEqual(w20["length"], 41)
        self.assertFalse(has_distinct_multiples(w20["A"], 790370, 41))

    def test_06_kural3_zero_byte36_in_deliverables(self) -> None:
        for rel in (
            "formal/Erdos709HakemAuditAndExactValues.lean",
            "tools/erdos709_hakem_independent_verifier.py",
            "tests/test_erdos709_hakem_independent_verifier.py",
        ):
            for p in (Path(rel), Path("github/erdos-kucuk-degerler") / rel):
                if p.exists():
                    self.assertEqual(p.read_bytes().count(36), 0, f"Found byte-36 in {p}")


if __name__ == "__main__":
    unittest.main()
