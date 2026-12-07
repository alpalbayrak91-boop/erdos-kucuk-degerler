#!/usr/bin/env python3
"""Unit tests for Zarankiewicz z(14, 20; 3, 3) <= 134 (w = 135 n_8 <= 2 closer & verifier).

Zero ASCII-36 bytes. USD only.
"""
from __future__ import annotations

import importlib.util
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
CLOSER_PATH = REPO_ROOT / 'tools' / 'zarankiewicz_14x20_w135_upper134_closer.py'
BUNDLE_PATH = REPO_ROOT / 'data' / 'zarankiewicz_14x20_w135_upper134_n8le2_certificates.json'
LEAN_PATH = REPO_ROOT / 'formal' / 'Zarankiewicz14x20W135Upper134Soundness.lean'
TEST_PATH = Path(__file__).resolve()

spec = importlib.util.spec_from_file_location('zar135_closer', str(CLOSER_PATH))
zc = importlib.util.module_from_spec(spec)
sys.modules['zar135_closer'] = zc
assert spec.loader is not None
spec.loader.exec_module(zc)


class TestZarankiewicz14x20W135Upper134Closer(unittest.TestCase):
    def test_zero_ascii36_and_size_caps(self) -> None:
        for p in (CLOSER_PATH, BUNDLE_PATH, LEAN_PATH, TEST_PATH):
            self.assertTrue(p.exists(), f'Missing deliverable: {p}')
            raw = p.read_bytes()
            self.assertNotIn(36, raw, f'Forbidden ASCII-36 byte found in {p}')
        self.assertLess(BUNDLE_PATH.stat().st_size, 25 * 1024 * 1024)

    def test_lean_hygiene_zero_sorry_zero_decide(self) -> None:
        import re as _re
        raw_txt = LEAN_PATH.read_text(encoding='utf-8')
        lean_txt = _re.sub(r'--.*', '', _re.sub(r'/-.*?-/', '', raw_txt, flags=_re.S))
        tokens = _re.findall(r'[A-Za-z0-9_]+', lean_txt)
        self.assertNotIn('sorry', tokens)
        self.assertNotIn('admit', tokens)
        self.assertNotIn('native_decide', tokens)
        self.assertNotIn('decide', tokens)
        self.assertIn('theorem zarankiewicz_14x20_upper_bound_134', lean_txt)

    def test_full_first_principles_bundle_verification(self) -> None:
        res = zc.verify_all(BUNDLE_PATH)
        self.assertEqual(res['status'], 'VERIFIED_OK')
        self.assertEqual(res['kst_col_profiles'], 1031)
        self.assertEqual(res['kst_row_census']['total_row_profiles'], 295834)
        self.assertEqual(res['caseB_exact_orbits_verified'], 254)
        self.assertEqual(res['stage2_venn_farkas_verified'], 165)
        self.assertEqual(res['stage3_venn_farkas_verified'], 152)

    def test_pure_rup_verifier_positive_and_tamper_rejection(self) -> None:
        clauses = [(1, 2), (-1, 2), (1, -2), (-1, -2)]
        valid_lrat = '5 2 0 1 2 0' + chr(10) + '6 -2 0 3 4 0' + chr(10) + '7 0 5 6 0' + chr(10)
        self.assertEqual(zc.verify_pure_rup(clauses, valid_lrat), 3)
        rat_lrat = '5 2 0 -1 2 0' + chr(10) + '7 0 5 0' + chr(10)
        with self.assertRaises(ValueError):
            zc.verify_pure_rup(clauses, rat_lrat)
        no_empty = '5 2 0 1 2 0' + chr(10)
        with self.assertRaises(ValueError):
            zc.verify_pure_rup(clauses, no_empty)

    def test_mask_box_farkas_positive_and_tamper_rejection(self) -> None:
        fcols = [0b11111111, 0b111100001111]
        ftri = [sum(1 for fc in fcols if (fc & tr) == tr) for tr in zc.TRIPLES_14]
        tail_p = {7: 3}
        masks = [0b1111111, 0b11111110]
        ap = {(7, 7): {2, 3, 4}, (7, 8): {3, 4, 5}}
        # -1*(y0 + y1) <= -3 plus y0 <= 1, y1 <= 1 => 0 <= -1
        cert = {
            'kind': 'mask_box_infeas_farkas',
            'n_masks': 2,
            'rhs_num': -1,
            'terms': [[['deg_lb', 7], 1]],
            'box_terms': [[masks[0], 1], [masks[1], 1]],
        }
        zc.verify_mask_box_farkas_cert(masks, fcols, tail_p, ftri, ap, cert)
        bad_cert = dict(cert, box_terms=[[masks[0], 1]])
        with self.assertRaises(ValueError):
            zc.verify_mask_box_farkas_cert(masks, fcols, tail_p, ftri, ap, bad_cert)


if __name__ == '__main__':
    unittest.main()
