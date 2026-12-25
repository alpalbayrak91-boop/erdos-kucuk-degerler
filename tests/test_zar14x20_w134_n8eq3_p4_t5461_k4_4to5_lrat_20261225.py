#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unittests for P4 ORB3[16] T5461 k4_clq4..5 Pure-RUP LRAT closure."""
from __future__ import annotations

import ast
from collections import Counter
import json
from pathlib import Path
import tempfile
import unittest

from tools import verify_zar14x20_w134_n8eq3_p4_t5461_k4_4to5_lrat_20261225 as mod


class TestP4T5461K4FourToFiveLrat(unittest.TestCase):
    def test_no_assert_statements_in_verifier(self) -> None:
        tree = ast.parse(Path(mod.__file__).read_text(encoding='utf-8'))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(asserts, [])

    def test_pure_rup_replay_accepts_valid_and_rejects_rat(self) -> None:
        clauses = [(1, 2), (1, -2), (-1, 2), (-1, -2)]
        stats: Counter = Counter()
        mod.replay_pure_rup_lrat(clauses, 2, b'5 1 0 1 2 0\n6 0 5 3 4 0\n', 2, stats)
        self.assertEqual(stats['pure_rup_lrat_steps'], 2)
        with self.assertRaises(mod.VerificationError):
            mod.replay_pure_rup_lrat(clauses, 2, b'5 1 0 -1 2 0\n6 0 5 3 4 0\n', 2, Counter())

    def test_bundle_integrity_and_tamper_rejection(self) -> None:
        mpath = Path(mod.__file__).resolve().parent.parent / 'data' / 'zar14x20_w134_n8eq3_p4_t5461_k4_4to5_lrat_20261225.json'
        res = mod.verify_manifest(mpath, replay=False)
        self.assertEqual(res['status'], 'ZAR14X20_W134_N8EQ3_P4_T5461_K4_4TO5_LRAT_VERIFIED_OK')
        self.assertEqual(res['t5461_repo_closure'], '75/77')
        self.assertEqual(res['stats']['checked_xz_files'], 2)
        self.assertEqual(res['stats']['declared_steps'], 107921)
        self.assertEqual(res['t5461_remaining_open']['total'], 2)

        tampered = json.loads(mpath.read_text(encoding='utf-8'))
        tampered['proofs'][0]['xz_sha256'] = '0' * 64
        with tempfile.TemporaryDirectory() as td:
            tpath = Path(td) / 'bad.json'
            tpath.write_text(json.dumps(tampered), encoding='utf-8')
            with self.assertRaises(mod.VerificationError):
                mod.verify_manifest(tpath, replay=False)


if __name__ == '__main__':
    unittest.main()
