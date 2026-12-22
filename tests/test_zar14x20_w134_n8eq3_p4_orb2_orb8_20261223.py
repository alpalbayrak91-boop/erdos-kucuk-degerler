#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unittest suite for Zarankiewicz z(14,20;3,3) w=134 n_8=3 P4 ORB3[8] & ORB3[2]
complete closures and P3/P4 ORB3[3,16] verified frontier reductions."""

from __future__ import annotations

import ast
import copy
from pathlib import Path
import re
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import verify_zar14x20_w134_n8eq3_p3_p4_20261222 as base_v
import verify_zar14x20_w134_n8eq3_p4_orb2_orb8_20261223 as v


class TestZar14x20W134N8Eq3P4Orb2Orb8Closure(unittest.TestCase):
    def test_01_full_replay_all_6_sections(self) -> None:
        res = v.verify_all()
        self.assertEqual(res["status"], "VERIFIED_OK")
        self.assertEqual(res["p4_orb8"]["status"], "CLOSED")
        self.assertEqual(res["p4_orb8"]["remaining_4col_count"], 0)
        self.assertEqual(res["p4_orb2"]["status"], "CLOSED")
        self.assertEqual(res["p4_orb2"]["remaining_4col_count"], 0)
        self.assertEqual(res["p3_orb16"]["remaining_4col_count"], 8)
        self.assertEqual(res["p3_orb16"]["remaining_pool"], 472)
        self.assertEqual(res["p4_orb16"]["remaining_4col_count"], 11)
        self.assertEqual(res["p4_orb16"]["remaining_pool"], 628)
        self.assertTrue(res["p3_orb3"]["type_b_1231_killed"])
        self.assertEqual(res["p3_orb3"]["remaining_5col_count"], 8)
        self.assertTrue(res["p4_orb3"]["type_b_1231_killed"])
        self.assertEqual(res["p4_orb3"]["remaining_5col_count"], 10)
        self.assertEqual(res["n8eq3_remaining_open_pairs_count"], 4)
        self.assertEqual(res["total_certificates_verified"], 4997)

    def test_02_adversarial_tamper_p4_orb8_farkas_rejected(self) -> None:
        obj, _, _ = base_v.load_xz_or_b64_bundle(v.DEFAULT_BUNDLE)
        tampered = copy.deepcopy(obj["p4_orb8_closure"])
        first_k = tampered["killed_4col_orbs"][0]
        first_k["cert"]["y_ub"][0][1] = -5
        with self.assertRaises(base_v.VerificationError):
            v.verify_4col_5col_6col_section(tampered, require_closed=True)

    def test_03_adversarial_tamper_p4_orb2_incomplete_closure_rejected(self) -> None:
        obj, _, _ = base_v.load_xz_or_b64_bundle(v.DEFAULT_BUNDLE)
        tampered = copy.deepcopy(obj["p4_orb2_closure"])
        tampered["waves_6col"][0]["kills"].pop("3289")
        with self.assertRaises(base_v.VerificationError):
            v.verify_4col_5col_6col_section(tampered, require_closed=True)

    def test_04_adversarial_tamper_type_b_localization_rejected(self) -> None:
        obj, _, _ = base_v.load_xz_or_b64_bundle(v.DEFAULT_BUNDLE)
        tampered = copy.deepcopy(obj["p4_orb3_localization_and_6col"])
        tampered["type_b_1231_kill_cert"]["y_eq"]["7"] += 1000000000
        with self.assertRaises(base_v.VerificationError):
            v.verify_orb3_3_section(tampered)

    def test_05_hygiene_zero_assert_zero_ascii36_and_lean_clean(self) -> None:
        for rel in (
            "tools/verify_zar14x20_w134_n8eq3_p4_orb2_orb8_20261223.py",
            "tests/test_zar14x20_w134_n8eq3_p4_orb2_orb8_20261223.py",
        ):
            raw = (REPO_ROOT / rel).read_bytes()
            self.assertNotIn(36, raw, f"ASCII-36 found in {rel}")
            tree = ast.parse(raw.decode("utf-8"))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"ast.Assert found in {rel}")
        lean_path = REPO_ROOT / "formal" / "Zar14x20W134N8Eq3Son6Closure20261223.lean"
        self.assertTrue(lean_path.is_file())
        lean_txt = lean_path.read_text(encoding="utf-8")
        self.assertIsNone(re.search(r"\b(sorry|axiom|unsafe|native_decide|implemented_by)\b", lean_txt))


if __name__ == "__main__":
    unittest.main()
