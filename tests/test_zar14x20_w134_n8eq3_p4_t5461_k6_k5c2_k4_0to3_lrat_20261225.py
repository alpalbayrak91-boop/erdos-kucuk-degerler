#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unittests for unified P4 ORB3[16] T5461 8-clique Pure-RUP LRAT closure."""
from __future__ import annotations

import ast
from collections import Counter
import json
from pathlib import Path
import tempfile
import unittest

from tools import verify_zar14x20_w134_n8eq3_p4_t5461_k6_k5c2_k4_0to3_lrat_20261225 as mod


class TestP4T5461Unified8ClqLrat(unittest.TestCase):
    def test_no_assert_statements_in_verifier(self) -> None:
        tree = ast.parse(Path(mod.__file__).read_text(encoding="utf-8"))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(asserts, [])

    def test_pure_rup_replay_accepts_valid_and_rejects_bad_or_rat_hint(self) -> None:
        clauses = [(1, 2), (1, -2), (-1, 2), (-1, -2)]
        valid_lrat = b"5 1 0 1 2 0\n6 0 5 3 4 0\n"
        stats: Counter = Counter()
        mod.replay_pure_rup_lrat(clauses, 2, valid_lrat, 2, stats)
        self.assertEqual(stats["pure_rup_lrat_proofs"], 1)
        self.assertEqual(stats["pure_rup_lrat_steps"], 2)

        rat_lrat = b"5 1 0 -1 2 0\n6 0 5 3 4 0\n"
        with self.assertRaises(mod.VerificationError):
            mod.replay_pure_rup_lrat(clauses, 2, rat_lrat, 2, Counter())

        bad_lrat = b"5 1 0 1 0\n6 0 5 3 4 0\n"
        with self.assertRaises(mod.VerificationError):
            mod.replay_pure_rup_lrat(clauses, 2, bad_lrat, 2, Counter())

    def test_unified_bundle_integrity_and_tamper_rejection(self) -> None:
        mpath = Path(mod.__file__).resolve().parent.parent / "data" / "zar14x20_w134_n8eq3_p4_t5461_k6_k5c2_k4_0to3_lrat_20261225.json"
        res = mod.verify_manifest(mpath, replay=False)
        self.assertEqual(res["status"], "ZAR14X20_W134_N8EQ3_P4_T5461_8CLQ_UNIFIED_LRAT_VERIFIED_OK")
        self.assertEqual(res["t5461_repo_closure"], "73/77")
        self.assertEqual(res["stats"]["checked_xz_files"], 8)
        self.assertEqual(res["stats"]["declared_steps"], 835125)
        self.assertEqual(res["t5461_remaining_open"]["total"], 4)

        tampered = json.loads(mpath.read_text(encoding="utf-8"))
        tampered["proofs"][0]["xz_sha256"] = "0" * 64
        with tempfile.TemporaryDirectory() as td:
            tpath = Path(td) / "bad.json"
            tpath.write_text(json.dumps(tampered), encoding="utf-8")
            with self.assertRaises(mod.VerificationError):
                mod.verify_manifest(tpath, replay=False)


if __name__ == "__main__":
    unittest.main()
