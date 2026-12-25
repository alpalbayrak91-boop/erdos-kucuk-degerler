#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for P4 ORB3[16]+4445 closure and unconditional P4 ORB3[3]+3277 partial peel."""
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
        self.assertEqual(res["p4_orb3_3277"], "PARTIAL_3_OF_13_CLOSED_UNCONDITIONAL_10_OPEN_404_MASKS")
        self.assertEqual(res["stats"]["w1_4445_farkas"], 52)
        self.assertEqual(res["stats"]["w2_4445_orbs_closed"], 23)
        self.assertEqual(res["stats"]["w3_4445_11col_farkas"], 36)
        self.assertEqual(res["stats"]["peel_3277_type_b_farkas"], 1)
        self.assertEqual(res["stats"]["peel_3277_orbs_closed"], 3)

    def test_tampered_w3_clique_rejected(self) -> None:
        bpath = ROOT / "data" / "zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.json.xz.b64"
        d = json.loads(lzma.decompress(v4445.load_xz_or_b64(bpath)).decode("utf-8"))
        bad = copy.deepcopy(d)
        bad["p4_orb16_4445_closure"]["wave3_7clique_11col_kills"].pop()
        with self.assertRaises(v4445.VerificationError):
            v4445.verify_bundle_dict(bad)

    def test_tight77_sha256_is_64_hex_and_rejects_corrupted_upstream_hash(self) -> None:
        self.assertEqual(len(v4445.EXPECTED_TIGHT77_XZ_SHA256), 64)
        self.assertEqual(len(v4445.EXPECTED_PR74_XZ_SHA256), 64)
        bpath = ROOT / "data" / "zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.json.xz.b64"
        d = json.loads(lzma.decompress(v4445.load_xz_or_b64(bpath)).decode("utf-8"))
        bad63 = copy.deepcopy(d)
        bad63["upstream_tight77_xz_sha256"] = v4445.EXPECTED_TIGHT77_XZ_SHA256[:42] + v4445.EXPECTED_TIGHT77_XZ_SHA256[43:]
        with self.assertRaises(v4445.VerificationError):
            v4445.verify_bundle_dict(bad63)

    def test_section2_unconditional_type_b_and_peel_tamper_rejected(self) -> None:
        self.assertEqual(v4445.P4_AP_UNCONDITIONAL["7_7"], [2, 3, 4, 5])
        bpath = ROOT / "data" / "zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.json.xz.b64"
        d = json.loads(lzma.decompress(v4445.load_xz_or_b64(bpath)).decode("utf-8"))
        bad = copy.deepcopy(d)
        bad["p4_orb3_3277_peel"]["waves"][0]["kills"]["4887"]["surv6_count"] += 1
        with self.assertRaises(v4445.VerificationError):
            v4445.verify_bundle_dict(bad)


if __name__ == "__main__":
    unittest.main()
