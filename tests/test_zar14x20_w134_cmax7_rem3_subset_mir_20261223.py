#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for Subset-Pair-MIR pure-integer certificates on the remaining 3
c_max = 7 profiles of Zarankiewicz z(14, 20; 3, 3) at w = 134.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: ZAR14X20-W134-CMAX7-REM3-FINAL-20261223
"""
from __future__ import annotations

import ast
import base64
import copy
import json
import lzma
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import verify_zar14x20_w134_cmax7_rem3_subset_mir_20261223 as V

CERT_PATH = ROOT / "data" / "zar14x20_w134_cmax7_rem3_subset_mir_certs_20261223.json.xz.b64"
GEN_PATH = ROOT / "tools" / "generate_zar14x20_w134_cmax7_rem3_subset_mir_20261223.py"
VER_PATH = ROOT / "tools" / "verify_zar14x20_w134_cmax7_rem3_subset_mir_20261223.py"
LEAN_PATH = ROOT / "formal" / "Zar14x20W134Cmax7Rem3SubsetMir20261223.lean"


def _load_bundle() -> dict:
    raw_b64 = CERT_PATH.read_text(encoding="utf-8").strip()
    return json.loads(lzma.decompress(base64.b64decode(raw_b64)).decode("utf-8"))


class TestZar14x20W134Cmax7Rem3SubsetMir(unittest.TestCase):
    def test_01_full_replay_python_O(self) -> None:
        proc = subprocess.run(
            [sys.executable, "-O", str(VER_PATH), str(CERT_PATH)],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["status"], "VERIFIED_OK")
        self.assertEqual(data["profiles_verified"], 3)
        self.assertEqual(data["stage2_complete_eliminations"], 4)
        self.assertEqual(data["stage2_orbits_verified"], 53)
        self.assertEqual(data["partial_orbits_verified"], 8)
        self.assertEqual(data["unique_k4_certs"], 186)

    def test_02_tamper_stage1_farkas_rejected(self) -> None:
        bundle = _load_bundle()
        bad = copy.deepcopy(bundle)
        bad["profiles"][0]["stage1_k2_narrowing"][0]["farkas"]["rhs"] = 0
        with self.assertRaises(RuntimeError):
            V.verify_bundle(bad)

    def test_03_tamper_stage2_orbit_coverage_rejected(self) -> None:
        bundle = _load_bundle()
        bad = copy.deepcopy(bundle)
        bad["profiles"][0]["stage2_complete_eliminations"][0]["orbits"].pop()
        with self.assertRaises(RuntimeError):
            V.verify_bundle(bad)

    def test_04_tamper_k4_perm_witness_rejected(self) -> None:
        bundle = _load_bundle()
        bad = copy.deepcopy(bundle)
        for rec in bad["profiles"][0]["stage2_complete_eliminations"][0]["orbits"]:
            if rec["kind"] == "LAZY_K3_K4_FARKAS" and rec["forbidden_children"]:
                perm = rec["forbidden_children"][0][3]
                perm[0], perm[3] = perm[3], perm[0]
                break
        with self.assertRaises(RuntimeError):
            V.verify_bundle(bad)

    def test_05_hygiene_no_assert_no_ascii36(self) -> None:
        for p in (GEN_PATH, VER_PATH, Path(__file__)):
            src = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, msg=f"ASCII-36 found in {p.name}")
            tree = ast.parse(src)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(asserts), 0, msg=f"ast.Assert found in {p.name}")
        lean_src = LEAN_PATH.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_src)
        self.assertNotIn("sorry", lean_src)
        self.assertNotIn("native_" + "decide", lean_src)


if __name__ == "__main__":
    unittest.main()
