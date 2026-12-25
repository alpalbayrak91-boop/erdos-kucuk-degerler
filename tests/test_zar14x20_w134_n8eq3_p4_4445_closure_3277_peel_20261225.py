#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for P4 ORB3[16]+4445 closure and unconditional P4 ORB3[3]+3277 3/13 peel."""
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
    def test_verifier_ast_and_sha64_hygiene(self) -> None:
        vpath = ROOT / "tools" / "verify_zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.py"
        raw = vpath.read_bytes()
        self.assertNotIn(36, raw)
        self.assertNotIn(36, Path(__file__).read_bytes())
        tree = ast.parse(raw.decode("utf-8"))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        floats = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
        self.assertEqual(asserts, [])
        self.assertEqual(floats, [])
        self.assertEqual(len(v4445.EXPECTED_TIGHT77_XZ_SHA256), 64)
        self.assertEqual(len(v4445.EXPECTED_PR74_XZ_SHA256), 64)

    def test_full_bundle_verification_and_upstream_disk_hashes(self) -> None:
        data_dir = ROOT / "data"
        bpath = data_dir / "zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.json.xz.b64"
        res = v4445.verify_bundle_bytes(v4445.load_xz_or_b64(bpath), data_dir=data_dir)
        self.assertEqual(res["status"], "ZAR14X20_W134_N8EQ3_P4_4445_CLOSED_3277_PEEL_VERIFIED_OK")
        self.assertEqual(res["p4_orb3_3277"], "PARTIAL_3_OF_13_CLOSED_UNCONDITIONAL_P4_AP_10_OPEN_404_MASKS")
        self.assertEqual(res["stats"]["w1_4445_farkas"], 52)
        self.assertEqual(res["stats"]["w2_4445_orbs_closed"], 23)
        self.assertEqual(res["stats"]["w3_4445_11col_farkas"], 36)
        self.assertEqual(res["stats"]["type_b_1231_farkas"], 1)
        self.assertEqual(res["stats"]["peel_3277_orbs_closed"], 3)
        self.assertEqual(res["stats"]["farkas"], 1049)

    def test_tampered_w3_clique_and_bad_sha63_and_missing_typeb_rejected(self) -> None:
        bpath = ROOT / "data" / "zar14x20_w134_n8eq3_p4_4445_closure_3277_peel_20261225.json.xz.b64"
        d = json.loads(lzma.decompress(v4445.load_xz_or_b64(bpath)).decode("utf-8"))

        bad_w3 = copy.deepcopy(d)
        bad_w3["p4_orb16_4445_closure"]["wave3_7clique_11col_kills"].pop()
        with self.assertRaises(v4445.VerificationError):
            v4445.verify_bundle_dict(bad_w3)

        bad_sha63 = copy.deepcopy(d)
        bad_sha63["upstream_tight77_xz_sha256"] = "07f5080f5a7aff3a52f087012ad55d32bd8a5e243a134d1db66b467fc03eb4c"
        with self.assertRaises(v4445.VerificationError):
            v4445.verify_bundle_dict(bad_sha63)

        bad_tb = copy.deepcopy(d)
        del bad_tb["p4_orb3_3277_peel"]["type_b_1231_kill_cert"]
        with self.assertRaises(v4445.VerificationError):
            v4445.verify_bundle_dict(bad_tb)


if __name__ == "__main__":
    unittest.main()
