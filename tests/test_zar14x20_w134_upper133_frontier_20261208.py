#!/usr/bin/env python3
"""Unit tests for Zarankiewicz 14x20 w = 134 (z(14, 20; 3, 3) <= 133) frontier verifier."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / 'tools'))

import zar14x20_w134_upper133_frontier_20261208 as mod


class TestZar14x20W134Upper133Frontier(unittest.TestCase):
    def test_zero_chr36_across_all_deliverables(self) -> None:
        paths = [
            REPO_ROOT / 'tools' / 'zar14x20_w134_upper133_frontier_20261208.py',
            REPO_ROOT / 'tests' / 'test_zar14x20_w134_upper133_frontier_20261208.py',
            REPO_ROOT / 'formal' / 'Zarankiewicz14x20W134Upper133Soundness.lean',
        ]
        for p in paths:
            self.assertTrue(p.exists(), f'Missing file {p}')
            self.assertEqual(p.read_bytes().count(36), 0, f'ASCII-36 found in {p}')

    def test_kst_column_and_row_census_w134(self) -> None:
        profs = mod.enum_kst_col_profiles()
        self.assertEqual(len(profs), 1857)
        by_cm = {}
        for p in profs:
            cm = max(p.keys())
            by_cm[cm] = by_cm.get(cm, 0) + 1
        self.assertEqual(by_cm, {12: 3, 11: 119, 10: 500, 9: 822, 8: 402, 7: 11})
        self.assertEqual(by_cm[12] + by_cm[11], 122)
        self.assertEqual(by_cm[8] + by_cm[7], 413)
        rc = mod.count_kst_row_profiles(134)
        self.assertEqual(rc['rmax_ge_14'] + rc['rmax_eq_13'] + rc['rmax_le_12'], rc['total_row_profiles'])

    def test_global_sin_lb_1152_and_w131_witness(self) -> None:
        self.assertEqual(mod.GLOBAL_SIN_LB, 1152)
        w131 = mod.verify_k33_free_witness_3way(mod.ROWS_14X20_131, 131)
        self.assertEqual(w131['weight'], 131)
        self.assertEqual(w131['row_triple_check'], 'OK')
        self.assertEqual(w131['col_triple_check'], 'OK')

    def test_full_frontier_certificates_and_pure_rup_lrat(self) -> None:
        rep = mod.verify_all_frontier()
        self.assertEqual(rep['status'], 'VERIFIED_OK')
        self.assertEqual(rep['total_kst_col_profiles'], 1857)
        self.assertEqual(rep['stage1_eliminated'], 1594)
        self.assertEqual(rep['stage2_eliminated'], 137)
        self.assertEqual(rep['stage3_eliminated'], 20)
        self.assertEqual(rep['total_eliminated'], 1751)
        self.assertEqual(rep['frontier_remaining'], 106)
        self.assertEqual(rep['total_eliminated'] + rep['frontier_remaining'], 1857)
        self.assertEqual(rep['rat_lemmas'], 0)
        self.assertGreaterEqual(rep['venn_sample_certs_verified'], 1)
        self.assertGreaterEqual(rep['pure_rup_lrat_cubes_verified'], 1)


if __name__ == '__main__':
    unittest.main()
