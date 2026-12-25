"""Unittest & adversarial tamper-test suite for Zarankiewicz z(14,20;3,3) w=134
P4 = (8:3,7:8,6:9) complete ov(7,7)=5 elimination (63/63 Farkas) + P4 ORB3[16]
11->7 orbit reduction (628->376 masks) (FLEX-202612220317-0458F9).
"""
from __future__ import annotations

import ast
import copy
import json
import lzma
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if (HERE.parent / "tools" / "verify_zar14x20_w134_n8eq3_p4_tight77_20261222.py").is_file():
    REPO_ROOT = HERE.parent
    TOOLS_DIR = REPO_ROOT / "tools"
    DATA_DIR = REPO_ROOT / "data"
    FORMAL_DIR = REPO_ROOT / "formal"
else:
    TOOLS_DIR = HERE
    DATA_DIR = HERE
    FORMAL_DIR = HERE

BUNDLE_PATH = DATA_DIR / "zar14x20_w134_n8eq3_p4_tight77_certs_20261222.json.xz.b64"
if not BUNDLE_PATH.is_file():
    BUNDLE_PATH = DATA_DIR / "zar14x20_w134_n8eq3_p4_tight77_certs_20261222.json.xz"

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import verify_zar14x20_w134_n8eq3_p4_tight77_20261222 as vmod  # noqa: E402


class TestZar14x20W134N8Eq3P4Tight77(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.xz_bytes = vmod.load_xz_or_b64(BUNDLE_PATH)
        cls.bundle_dict = json.loads(lzma.decompress(cls.xz_bytes).decode("utf-8"))
        cls.result = vmod.verify_bundle_bytes(cls.xz_bytes)

    def test_end_to_end_verification_and_counts(self) -> None:
        r = self.result
        self.assertEqual(r["status"], "ZAR14X20_W134_N8EQ3_P4_TIGHT77_VERIFIED_OK")
        self.assertEqual(r["p4_orb16_orbits_before"], 11)
        self.assertEqual(r["p4_orb16_orbits_after"], 7)
        self.assertEqual(r["p4_orb16_pool_before"], 628)
        self.assertEqual(r["p4_orb16_pool_after"], 376)
        self.assertEqual(r["p4_orb16_ov5_killed"], 8)
        self.assertEqual(r["p4_orb3_ov5_killed"], 55)
        self.assertEqual(r["total_ov5_killed"], 63)
        self.assertGreater(r["total_farkas_certs_verified"], 100)

    def test_adversarial_tamper_p4_orb16_ov5_farkas_rejected(self) -> None:
        bad = copy.deepcopy(self.bundle_dict)
        cert = bad["p4_orb16_tight77"]["ov5_5col_kills"][0]["cert"]
        self.assertEqual(cert["kind"], "FARKAS")
        cert["y_eq"]["7"] = int(cert["y_eq"]["7"]) + 10_000_000
        with self.assertRaises(Exception):
            vmod.verify_bundle_dict(bad)

    def test_adversarial_tamper_p4_orb3_missing_ov5_orbit_rejected(self) -> None:
        bad = copy.deepcopy(self.bundle_dict)
        bad["p4_orb3_tight77"]["ov5_6col_kills"].pop()
        with self.assertRaises(vmod.VerificationError):
            vmod.verify_bundle_dict(bad)

    def test_hygiene_zero_byte36_zero_assert_zero_float_and_lean(self) -> None:
        v_fp = TOOLS_DIR / "verify_zar14x20_w134_n8eq3_p4_tight77_20261222.py"
        l_fp = FORMAL_DIR / "Zar14x20W134N8Eq3P4Tight77Soundness20261222.lean"
        t_fp = Path(__file__).resolve()
        home_marker = b"/" + b"home" + b"/" + b"alp"
        for fp in (v_fp, l_fp, t_fp):
            self.assertTrue(fp.is_file(), f"Missing file {fp.name}")
            raw = fp.read_bytes()
            self.assertEqual(raw.count(36), 0, f"Byte 36 in {fp.name}")
            self.assertNotIn(home_marker, raw, f"Host path in {fp.name}")
        for py_fp in (v_fp, t_fp):
            tree = ast.parse(py_fp.read_text(encoding="utf-8"))
            self.assertFalse(any(isinstance(n, ast.Assert) for n in ast.walk(tree)))
        v_tree = ast.parse(v_fp.read_text(encoding="utf-8"))
        self.assertFalse(
            any(isinstance(n, ast.Constant) and isinstance(n.value, float) for n in ast.walk(v_tree))
        )
        lean_txt = l_fp.read_text(encoding="utf-8")
        for banned in ("sor" + "ry", "ad" + "mit", "native_" + "decide", "axi" + "om "):
            self.assertNotIn(banned, lean_txt)


if __name__ == "__main__":
    unittest.main()
