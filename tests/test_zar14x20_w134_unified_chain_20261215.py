#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Portable Unittest Suite for ZAR14X20-ZINCIR-BIRLESTIR-01 Unified Chain,
Complete ov >= 7 stage2_2col_empty_pair ov_certs Verification (96 records, 206 ov>=7 certs),
Strict status=='CLOSED' Post-Dec-11 Overlay Gate, and Fast Pre-Indexed n_8=3 P3/P4
1,572-Certificate Verification (750 P3 + 822 P4 -> 6 open (profile, ORB3) pairs).

Runs cleanly under `python3 -O -m unittest` with stdlib only, zero ASCII-36 bytes,
zero ast.Assert, and zero hardcoded host paths.
"""

from __future__ import annotations

import ast
import base64
import copy
import json
from pathlib import Path
import sys
import unittest
import zlib

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
DATA_DIR = REPO_ROOT / "data"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import verify_zar14x20_w134_unified_chain_20261215 as mod  # noqa: E402
import verify_zar14x20_w134_n8eq3_p3_p4_20261222 as p34  # noqa: E402


class TestZar14x20W134UnifiedChainAndP3P4(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = mod.verify_unified_chain(write_manifest=False)
        d88_wrap = json.loads(
            (DATA_DIR / "zarankiewicz_14x20_w134_certificates_20261208.json").read_text(encoding="utf-8")
        )
        cls.d88_raw = json.loads(
            zlib.decompress(base64.b64decode(d88_wrap["payload_zlib_b64"])).decode("utf-8")
        )["certificates"]
        d79_wrap = json.loads(
            (DATA_DIR / "zar14x20_w134_frontier_88_to_79_certs.json").read_text(encoding="utf-8")
        )
        cls.d79_by_prof = json.loads(
            zlib.decompress(base64.b64decode(d79_wrap["zlib_b64"])).decode("utf-8")
        )["profiles"]

    def test_01_full_unified_chain_and_ov_ge7_audit(self) -> None:
        r = self.result
        self.assertEqual(r["status"], "UNIFIED_CHAIN_VERIFIED_OK")
        self.assertEqual(r["kst_total"], 1857)

        ova = r["d88_ov_certs_full_range_audit"]
        self.assertEqual(ova["ov_certs_records_verified"], 96)
        self.assertEqual(ova["ov_certs_records_with_ov_ge_7"], 89)
        self.assertEqual(ova["ov_certs_total_verified"], 589)
        self.assertEqual(ova["ov_certs_ge_7_verified"], 206)
        self.assertEqual(ova["ov_certs_max_ov"], 9)

        cb = r["chain_b_accounting"]
        self.assertEqual(cb["open_lp"], 112)
        self.assertEqual(cb["open_65_1792_closed"], 65)
        self.assertEqual(cb["open_60_1797_closed"], 60)
        self.assertEqual(cb["open_52_1805_closed"], 52)
        self.assertEqual(cb["open_52_buckets"], {"cmax=7": 10, "n8=1": 11, "n8=2": 13, "n8=3": 16, "n8=4": 2})

        ca = r["chain_a_open79_accounting"]
        self.assertEqual(ca["d88_closed"], 1769)
        self.assertEqual(ca["d79_closed"], 9)
        self.assertEqual(ca["open79_total"], 79)
        self.assertEqual(ca["open79_n8_le_3_count"], 30)
        self.assertEqual(ca["open79_n8_le_3_buckets"], {"cmax=7": 4, "n8=1": 7, "n8=2": 8, "n8=3": 11})

        rec = r["reconciliation_blg_om_9eb3a866"]
        self.assertEqual(rec["diff22_count"], 22)
        self.assertEqual(rec["diff22_from_d88"], 20)
        self.assertEqual(rec["diff22_from_d79"], 2)
        self.assertEqual(rec["diff22_buckets"], {"cmax=7": 6, "n8=1": 4, "n8=2": 5, "n8=3": 5, "n8=4": 2})
        self.assertEqual(rec["total_farkas_certs_reverified"], 177)
        self.assertEqual(rec["unified_closed_count"], 1827)
        self.assertEqual(rec["unified_open_count"], 30)
        self.assertEqual(len(rec["unified_open_30_profiles"]), 30)

        ov = r["post_dec11_overlay"]
        self.assertEqual(ov["status_gate"], "CLOSED_ONLY")
        self.assertEqual(ov["closed_after_on_disk_n8eq3_layers"], 1834)
        self.assertEqual(ov["remaining_after_on_disk_n8eq3_layers"], 23)
        self.assertEqual(ov["remaining_buckets"], {"cmax=7": 4, "n8=1": 7, "n8=2": 8, "n8=3": 4})

        expected_final4 = {
            "8:3,7:10,6:5,5:2": "FRONTIER_NARROWED_DUAL_FANO_CORE",
            "8:3,7:11,6:3,5:3": "FRONTIER_NARROWED_DUAL_FANO_CORE",
            "8:3,7:8,6:9": "FRONTIER_NARROWED_PARTIAL_ORB3",
            "8:3,7:9,6:7,5:1": "FRONTIER_NARROWED_PARTIAL_ORB3",
        }
        self.assertEqual(ov["narrowed_not_closed_profiles"], expected_final4)
        for pk in expected_final4:
            self.assertIn(pk, ov["remaining_profiles"])

    def test_02_p3_and_p4_1572_certificates_and_remaining_6_pairs(self) -> None:
        pr = p34.verify_p3_p4_bundles()
        self.assertEqual(pr["status"], "VERIFIED_OK")
        self.assertEqual(pr["p3_orb7"], {"farkas": 241, "trivial": 4})
        self.assertEqual(pr["p3_orb2"], {"farkas": 120, "trivial": 4})
        self.assertEqual(pr["p3_orb3_w1"], {"farkas": 381, "trivial": 0})
        self.assertEqual(pr["p3_orb3_w1_5col_closed"], 5)
        self.assertEqual(pr["p3_total_farkas"], 742)
        self.assertEqual(pr["p3_total_trivial"], 8)
        self.assertEqual(pr["p4_orb7"], {"farkas": 813, "trivial": 9})
        self.assertEqual(pr["total_certificates_verified"], 1572)
        self.assertEqual(pr["n8eq3_final4_initial_open_pairs"], 13)
        self.assertEqual(pr["n8eq3_after_p1_p2_open_pairs"], 9)
        self.assertEqual(pr["n8eq3_remaining_open_pairs_count"], 6)
        self.assertEqual(
            pr["n8eq3_remaining_open_pairs"],
            {"8:3,7:9,6:7,5:1": [3, 16], "8:3,7:8,6:9": [2, 3, 8, 16]},
        )

    def test_03_overlay_status_gate_rejects_non_closed_records(self) -> None:
        sample = {
            "8:3,7:10,6:6,4:1": {"status": "CLOSED"},
            "8:3,7:10,6:5,5:2": {"status": "FRONTIER_NARROWED_DUAL_FANO_CORE"},
            "8:3,7:8,6:9": {"status": "FRONTIER_NARROWED_PARTIAL_ORB3"},
            "8:3,7:13,6:2,5:1,2:1": {"ap_eff": {}},
            "8:3,7:9,6:7,5:1": "not_a_dict",
        }
        closed, non_closed = mod.classify_post_dec11_bundle_profiles(sample)
        self.assertEqual(closed, {"8:3,7:10,6:6,4:1"})
        self.assertEqual(
            non_closed,
            {
                "8:3,7:10,6:5,5:2": "FRONTIER_NARROWED_DUAL_FANO_CORE",
                "8:3,7:8,6:9": "FRONTIER_NARROWED_PARTIAL_ORB3",
                "8:3,7:13,6:2,5:1,2:1": "MISSING_STATUS",
                "8:3,7:9,6:7,5:1": "MISSING_STATUS",
            },
        )

    def test_04_manifest_on_disk_matches_live_run(self) -> None:
        manifest_path = DATA_DIR / "zar14x20_w134_unified_chain_manifest_20261215.json"
        self.assertTrue(manifest_path.is_file(), "Manifest JSON missing on disk")
        on_disk = json.loads(manifest_path.read_text(encoding="utf-8"))
        self.assertEqual(on_disk["status"], "UNIFIED_CHAIN_VERIFIED_OK")
        self.assertEqual(on_disk["kst_total"], 1857)
        self.assertEqual(on_disk["d88_ov_certs_full_range_audit"]["ov_certs_ge_7_verified"], 206)
        self.assertEqual(on_disk["reconciliation_blg_om_9eb3a866"]["unified_closed_count"], 1827)
        self.assertEqual(on_disk["reconciliation_blg_om_9eb3a866"]["total_farkas_certs_reverified"], 177)
        self.assertEqual(len(on_disk["diff22_certificates"]), 22)
        self.assertEqual(on_disk["post_dec11_overlay"]["status_gate"], "CLOSED_ONLY")
        self.assertEqual(on_disk["post_dec11_overlay"]["closed_after_on_disk_n8eq3_layers"], 1834)
        self.assertEqual(on_disk["post_dec11_overlay"]["remaining_after_on_disk_n8eq3_layers"], 23)
        self.assertEqual(on_disk["verifier_hygiene"]["sha256"], self.result["verifier_hygiene"]["sha256"])

    def test_05_adversarial_tamper_d88_ov7_d79_and_p34_farkas_rejected(self) -> None:
        # 1. Tamper ov=7 certificate in d88 (previously skipped under hi = min(d1, d2, 6))
        pk7 = "10:1,7:10,6:9"
        p7 = mod.parse_pkey(pk7)
        rec7 = copy.deepcopy(self.d88_raw[pk7])
        self.assertIn("7", rec7["ov_certs"])
        c7 = rec7["ov_certs"]["7"]
        if "rhs_num" in c7:
            c7["rhs_num"] = int(c7["rhs_num"]) + 100000
        else:
            c7["kind"] = "tampered_ov7"
        with self.assertRaises(mod.VerificationError):
            mod.verify_d88_profile_record(p7, rec7)

        # 2. Tamper d79 2col_fixed_point Farkas step
        prof_d79 = "8:4,7:11,6:2,5:1,4:2"
        pd79 = mod.parse_pkey(prof_d79)
        recd79 = copy.deepcopy(self.d79_by_prof[prof_d79])
        c0 = recd79["pair_steps"][0]["cert"]
        k0 = next(iter(c0["y"].keys()))
        c0["y"][k0] = -abs(int(c0["y"][k0])) - 1
        with self.assertRaises(mod.VerificationError):
            mod.verify_d79_profile_record(pd79, recd79)

        # 3. Tamper P3/P4 bitset Farkas certificate (non-negative RHS must fail)
        c_col1 = (1 << 8) - 1
        c_col2 = ((1 << 4) - 1) | (((1 << 4) - 1) << 8)
        bad_cert = {"kind": "FARKAS", "y_ub": [[0, 1]], "y_eq": {"7": 0}}
        with self.assertRaises(p34.VerificationError):
            p34.check_farkas_exact_bitset([c_col1, c_col2], {7: 1}, {"7_8": [2, 3, 4, 5]}, bad_cert, {"farkas": 0, "trivial": 0})

    def test_06_hygiene_zero_ascii36_zero_assert_zero_host_paths_and_lean(self) -> None:
        files = [
            TOOLS_DIR / "verify_zar14x20_w134_unified_chain_20261215.py",
            TOOLS_DIR / "verify_zar14x20_w134_n8eq3_p3_p4_20261222.py",
            DATA_DIR / "zar14x20_w134_unified_chain_manifest_20261215.json",
            DATA_DIR / "zar14x20_w134_frontier_88_to_79_certs.json",
            DATA_DIR / "zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215.json.xz.b64",
            DATA_DIR / "zar14x20_w134_n8eq3_p4_orb7_certs_20261215.json.xz.b64",
            REPO_ROOT / "formal" / "Zar14x20W134UnifiedChainAccounting20261215.lean",
            REPO_ROOT / "reports" / "ZAR14X20_W134_COI0_OVGE7_UNIFIED_P3P4_20261222.md",
            Path(__file__).resolve(),
        ]
        for fp in files:
            self.assertTrue(fp.is_file(), f"Missing deliverable file: {fp}")
            raw = fp.read_bytes()
            self.assertEqual(raw.count(36), 0, f"ASCII-36 found in {fp.name}")
            txt = raw.decode("utf-8")
            self.assertNotIn("/" + "home/", txt, f"Hardcoded host path found in {fp.name}")

        lean_src = (REPO_ROOT / "formal" / "Zar14x20W134UnifiedChainAccounting20261215.lean").read_text(encoding="utf-8")
        for forbidden in ("so" + "rry", "ad" + "mit", "ax" + "iom", "native_" + "decide"):
            self.assertNotIn(forbidden, lean_src)

        stdlib = set(sys.stdlib_module_names)
        local_allowed = {
            "verify_zar14x20_w134_unified_chain_20261215",
            "verify_zar14x20_w134_n8eq3_p3_p4_20261222",
        }
        for py_fp in [fp for fp in files if fp.suffix == ".py"]:
            tree = ast.parse(py_fp.read_text(encoding="utf-8"))
            self.assertEqual(sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert)), 0)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertIn(alias.name.split(".")[0], stdlib | local_allowed)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    self.assertIn(node.module.split(".")[0], stdlib | local_allowed)


if __name__ == "__main__":
    unittest.main(verbosity=2)
