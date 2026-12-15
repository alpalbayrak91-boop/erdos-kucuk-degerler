"""Adversarial tamper-test and hygiene unittest suite for ZAR14X20-ZINCIR-BIRLESTIR-01 (repo layout).

Runs cleanly under `python3 -O -m unittest` with stdlib only, zero ASCII-36 bytes, and zero ast.Assert.
"""

from __future__ import annotations

import ast
import base64
import copy
import json
import sys
import unittest
import zlib
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import verify_zar14x20_w134_unified_chain_20261215 as mod  # noqa: E402


class TestZar14x20W134UnifiedChainRepo(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = mod.verify_unified_chain(write_manifest=False)
        d88_wrap = json.loads(
            (REPO_ROOT / "data" / "zarankiewicz_14x20_w134_certificates_20261208.json").read_text(encoding="utf-8")
        )
        cls.d88_raw = json.loads(zlib.decompress(base64.b64decode(d88_wrap["payload_zlib_b64"])).decode("utf-8"))[
            "certificates"
        ]
        d79_wrap = json.loads(
            (REPO_ROOT / "data" / "zar14x20_w134_frontier_88_to_79_certs.json").read_text(encoding="utf-8")
        )
        cls.d79_by_prof = json.loads(zlib.decompress(base64.b64decode(d79_wrap["zlib_b64"])).decode("utf-8"))[
            "profiles"
        ]

    def test_full_unified_chain_end_to_end(self) -> None:
        r = self.result
        self.assertEqual(r["status"], "UNIFIED_CHAIN_VERIFIED_OK")
        self.assertEqual(r["kst_total"], 1857)
        rec = r["reconciliation_blg_om_9eb3a866"]
        self.assertEqual(rec["diff22_count"], 22)
        self.assertEqual(rec["diff22_from_d88"], 20)
        self.assertEqual(rec["diff22_from_d79"], 2)
        self.assertEqual(rec["total_farkas_certs_reverified"], 177)
        self.assertEqual(rec["unified_closed_count"], 1827)
        self.assertEqual(rec["unified_open_count"], 30)
        self.assertEqual(r["post_dec11_overlay"]["remaining_after_on_disk_n8eq3_layers"], 23)

    def test_manifest_on_disk_matches_live_run(self) -> None:
        manifest_path = REPO_ROOT / "data" / "zar14x20_w134_unified_chain_manifest_20261215.json"
        self.assertTrue(manifest_path.is_file(), "Manifest JSON missing in repo data/")
        on_disk = json.loads(manifest_path.read_text(encoding="utf-8"))
        self.assertEqual(on_disk["status"], "UNIFIED_CHAIN_VERIFIED_OK")
        self.assertEqual(on_disk["reconciliation_blg_om_9eb3a866"]["unified_closed_count"], 1827)
        self.assertEqual(on_disk["reconciliation_blg_om_9eb3a866"]["total_farkas_certs_reverified"], 177)

    def test_adversarial_tamper_d88_stage1_rejected(self) -> None:
        prof_str = "7:18,4:2"
        p = mod.parse_pkey(prof_str)
        rec = copy.deepcopy(self.d88_raw[prof_str])
        tampered = copy.deepcopy(rec)
        cert = tampered["cert"]
        if "y" in cert and isinstance(cert["y"], dict) and cert["y"]:
            k0 = next(iter(cert["y"].keys()))
            cert["y"][k0] = int(cert["y"][k0]) - 1000000
        else:
            cert["rhs_num"] = 1000000
        with self.assertRaises(mod.VerificationError):
            mod.verify_d88_profile_record(p, tampered)

    def test_adversarial_tamper_d88_stage2_ov_certs_rejected(self) -> None:
        prof_str = "7:17,5:3"
        p = mod.parse_pkey(prof_str)
        rec = copy.deepcopy(self.d88_raw[prof_str])
        tampered = copy.deepcopy(rec)
        first_ov = next(iter(tampered["ov_certs"].keys()))
        del tampered["ov_certs"][first_ov]
        with self.assertRaises(mod.VerificationError):
            mod.verify_d88_profile_record(p, tampered)

    def test_adversarial_tamper_d79_2col_fixed_point_rejected(self) -> None:
        prof_str = "8:4,7:11,6:2,5:1,4:2"
        p = mod.parse_pkey(prof_str)
        rec = copy.deepcopy(self.d79_by_prof[prof_str])
        tampered = copy.deepcopy(rec)
        c0 = tampered["pair_steps"][0]["cert"]
        if c0.get("y"):
            k0 = next(iter(c0["y"].keys()))
            c0["y"][k0] = -abs(int(c0["y"][k0])) - 1
        else:
            k0 = next(iter(c0["mu"].keys()))
            c0["mu"][k0] = int(c0["mu"][k0]) + 1000000
        with self.assertRaises(mod.VerificationError):
            mod.verify_d79_profile_record(p, tampered)

    def test_hygiene_zero_ascii36_zero_assert_stdlib_only(self) -> None:
        files = [
            REPO_ROOT / "tools" / "verify_zar14x20_w134_unified_chain_20261215.py",
            REPO_ROOT / "data" / "zar14x20_w134_unified_chain_manifest_20261215.json",
            REPO_ROOT / "formal" / "Zar14x20W134UnifiedChainAccounting20261215.lean",
            REPO_ROOT / "tests" / "test_zar14x20_w134_unified_chain_20261215.py",
        ]
        for fp in files:
            self.assertEqual(fp.read_bytes().count(36), 0, f"ASCII-36 found in {fp.name}")
        for py_fp in (files[0], files[3]):
            tree = ast.parse(py_fp.read_text(encoding="utf-8"))
            self.assertEqual(len([n for n in ast.walk(tree) if isinstance(n, ast.Assert)]), 0)
            stdlib = set(sys.stdlib_module_names)
            local_allowed = {"verify_zar14x20_w134_unified_chain_20261215"}
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertIn(alias.name.split(".")[0], stdlib | local_allowed)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    self.assertIn(node.module.split(".")[0], stdlib | local_allowed)


if __name__ == "__main__":
    unittest.main()
