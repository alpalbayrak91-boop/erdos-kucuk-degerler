#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for P4 ORB3[16]+4445 closure and P4 ORB3[3]+3277 partial peel."""
from __future__ import annotations

import ast
import copy
import json
import lzma
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import verify_zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225 as v4445  # noqa: E402


class TestP44445Closure3277Peel(unittest.TestCase):
    def test_verifier_ast_hygiene(self) -> None:
        src = (ROOT / "tools" / "verify_zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        floats = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
        self.assertEqual(asserts, [])
        self.assertEqual(floats, [])

    def test_full_bundle_verification(self) -> None:
        bpath = ROOT / "data" / "zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.json.xz.b64"
        res = v4445.verify_bundle_bytes(v4445.load_xz_or_b64(bpath))
        self.assertEqual(res["status"], "ZAR14X20_W134_N8EQ3_P4_4445_CLOSED_3277_PEEL_VERIFIED_OK")
        self.assertEqual(res["stats"]["w1_4445_farkas"], 52)
        self.assertEqual(res["stats"]["w2_4445_orbs_closed"], 23)
        self.assertEqual(res["stats"]["w3_4445_11col_farkas"], 36)
        self.assertEqual(res["stats"]["peel_3277_orbs_closed"], 3)

    def test_tampered_w3_clique_rejected(self) -> None:
        bpath = ROOT / "data" / "zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.json.xz.b64"
        d = json.loads(lzma.decompress(v4445.load_xz_or_b64(bpath)).decode("utf-8"))
        bad = copy.deepcopy(d)
        bad["p4_orb16_4445_closure"]["wave3_7clique_11col_kills"].pop()
        with self.assertRaises(v4445.VerificationError):
            v4445.verify_bundle_dict(bad)


if __name__ == "__main__":
    unittest.main()
