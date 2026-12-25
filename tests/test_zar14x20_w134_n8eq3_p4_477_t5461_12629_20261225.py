#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for P4 ORB3[16]+477 closure, T5461 U core32 Farkas, and 3277+12629 closure."""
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

import verify_zar14x20_w134_n8eq3_p4_477_t5461_12629_20261225 as v2  # noqa: E402


class TestP4477T546112629(unittest.TestCase):
    def test_verifier_ast_hygiene(self) -> None:
        src = (ROOT / "tools" / "verify_zar14x20_w134_n8eq3_p4_477_t5461_12629_20261225.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        floats = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
        self.assertEqual(asserts, [])
        self.assertEqual(floats, [])

    def test_full_bundle_verification(self) -> None:
        bpath = ROOT / "data" / "zar14x20_w134_n8eq3_p4_477_t5461_12629_certs_20261225.json.xz.b64"
        res = v2.verify_bundle_bytes(v2.load_xz_or_b64(bpath))
        self.assertEqual(res["status"], "ZAR14X20_W134_N8EQ3_P4_477_T5461_12629_VERIFIED_OK")
        self.assertEqual(res["stats"]["w1_477_farkas"], 7)
        self.assertEqual(res["stats"]["w2_477_c6_farkas"], 164)
        self.assertEqual(res["stats"]["t5461_farkas"], 63)
        self.assertEqual(res["stats"]["t5461_open"], 14)
        self.assertEqual(res["stats"]["c6_12629_farkas"], 64)
        self.assertEqual(res["stats"]["iter1_12629_farkas"], 24)
        self.assertEqual(res["stats"]["farkas"], 296); self.assertEqual(res["stats"]["trivial"], 26)

    def test_tampered_12629_iter1_rejected(self) -> None:
        bpath = ROOT / "data" / "zar14x20_w134_n8eq3_p4_477_t5461_12629_certs_20261225.json.xz.b64"
        d = json.loads(lzma.decompress(v2.load_xz_or_b64(bpath)).decode("utf-8"))
        bad = copy.deepcopy(d)
        first_k = next(iter(bad["p4_orb3_3277_12629_closure"]["iter1_kills"]))
        del bad["p4_orb3_3277_12629_closure"]["iter1_kills"][first_k]
        with self.assertRaises(v2.VerificationError):
            v2.verify_bundle_dict(bad)


if __name__ == "__main__":
    unittest.main()
