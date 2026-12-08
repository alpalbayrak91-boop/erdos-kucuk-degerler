#!/usr/bin/env python3
"""Unit tests for Zarankiewicz 14x20 w = 134 independent stdlib verifier.

Zero ASCII-36 bytes (USD only), python3 -O safe.
"""

from __future__ import annotations

import copy
from pathlib import Path
import sys
import unittest

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "tools"))
import zarankiewicz_14x20_w134_mir_mbf_verifier as v


class TestZarankiewicz14x20W134Verifier(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.bundle = v.load_bundle()
        cls.summary = v.verify_bundle()

    def test_zero_ascii_36_in_all_deliverables(self) -> None:
        paths = [
            REPO / "data" / "zarankiewicz_14x20_w134_certificates_20261208.json",
            REPO / "tools" / "zarankiewicz_14x20_w134_mir_mbf_verifier.py",
            REPO / "tests" / "test_zarankiewicz_14x20_w134_mir_mbf_verifier.py",
            REPO / "formal" / "Zarankiewicz14x20W134DegreeBarriersSoundness.lean",
        ]
        for p in paths:
            raw = p.read_bytes()
            self.assertNotIn(36, raw, f"Forbidden ASCII-36 byte found in {p.name}")

    def test_kst_census_and_cmax_ge_10_complete_closure(self) -> None:
        self.assertEqual(self.summary["total_kst_col_profiles"], 1857)
        self.assertEqual(self.summary["global_sin_lb"], 1152)
        self.assertEqual(self.summary["by_cmax_closed"][12], 3)
        self.assertEqual(self.summary["by_cmax_closed"][11], 119)
        self.assertEqual(self.summary["by_cmax_closed"][10], 500)
        self.assertEqual(self.summary["closed_count"] + self.summary["open_count"], 1857)
        self.assertGreaterEqual(self.summary["closed_count"], 1769)

    def test_tamper_venn_farkas_rejected(self) -> None:
        pk = "12:1,7:6,6:12,5:1"
        p = v.parse_pkey(pk)
        bad = copy.deepcopy(self.bundle["certificates"][pk])
        if bad["cert"]["kind"] in ("infeas_farkas", "obj_farkas"):
            bad["cert"]["rhs_num"] += 1
        else:
            bad["cert"]["fixed_degs"] = [11]
        with self.assertRaises(v.VerificationError):
            v.verify_profile_record(p, bad)

    def test_tamper_mbf_or_stage3_rejected(self) -> None:
        mbf_keys = [
            k for k, rec in self.bundle["certificates"].items()
            if rec["stage"] in ("stage3_3col_venn_plus_mbf", "stage2_2col_mbf")
        ]
        if mbf_keys:
            pk = mbf_keys[0]
            p = v.parse_pkey(pk)
            bad = copy.deepcopy(self.bundle["certificates"][pk])
            target_list = bad["mbf_refuted"] if "mbf_refuted" in bad else bad["mbf2_refuted"]
            mc = target_list[0]["mbf_cert"]
            if mc["kind"] == "mask_box_infeas_farkas":
                mc["rhs_num"] = 0
            else:
                target_list.pop(0)
            with self.assertRaises(v.VerificationError):
                v.verify_profile_record(p, bad)

    def test_tamper_witness_rejected(self) -> None:
        w75 = list(self.bundle["witnesses"]["z9x19_k32_75"])
        w75[0] ^= 1
        with self.assertRaises(v.VerificationError):
            v.verify_witness_matrix(w75, 9, 19, 75, 1)


if __name__ == "__main__":
    unittest.main()
