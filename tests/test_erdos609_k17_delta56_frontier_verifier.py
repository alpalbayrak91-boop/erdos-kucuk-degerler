#!/usr/bin/env python3
"""Unittest suite for tools/erdos609_k17_delta56_frontier_verifier.py (chr(36)=0, 0.0000 USD)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

TESTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = TESTS_DIR.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from erdos609_k17_delta56_frontier_verifier import (  # noqa: E402
    CLOSED_DELTA56_7,
    EXPECTED_DELTA56_12,
    LEAN_MODULE_PATH,
    OPEN_DELTA56_5,
    REPO_MANIFEST_DIR,
    SHARED_CERT_DIR,
    audit_zero_chr36,
    enumerate_k17_profiles_64,
    verify_all_delta56_and_max36_lemma,
    verify_pure_rup_lrat,
    verify_sharp_36edge_d40_witness,
)


class TestErdos609K17Delta56FrontierVerifier(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = verify_all_delta56_and_max36_lemma(cert_dir=SHARED_CERT_DIR, write_manifest=False)

    def test_01_exact_64_and_12_delta56_census(self) -> None:
        cats = enumerate_k17_profiles_64()
        self.assertEqual(len(cats["all_64"]), 64)
        self.assertEqual(len(cats["prior_ge7_51"]), 51)
        self.assertEqual(cats["symbolic_d4_1"], [(4, 4, 4, 4)])
        self.assertEqual(tuple(cats["delta56_12"]), EXPECTED_DELTA56_12)
        self.assertEqual(len(cats["delta6_8"]), 8)
        self.assertEqual(len(cats["delta5_4"]), 4)

    def test_02_pure_rup_lrat_rejects_rat_negative_hints(self) -> None:
        clauses = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        valid_lrat = ["5 2 0 1 2 0", "6 -2 0 3 4 0", "7 0 5 6 0"]
        st = verify_pure_rup_lrat(2, clauses, valid_lrat)
        self.assertEqual(st["rat_steps"], 0)
        self.assertEqual(st["rup_steps"], 3)
        with self.assertRaises(AssertionError):
            verify_pure_rup_lrat(2, clauses, ["5 2 0 -1 2 0", "6 0 5 0"])

    def test_03_sharp_delta5_max36_lemma_dual_verified(self) -> None:
        lem = self.report["sharp_delta5_max36_lemma"]
        self.assertEqual(lem["rup_steps"], 20999)
        self.assertEqual(lem["del_steps"], 11483)
        self.assertEqual(lem["rat_steps"], 0)
        self.assertTrue(lem["verified_cpp_fast_lrat_check2"])
        self.assertEqual(lem["auxiliary_n16_verified_pure_python_rup_steps"], 6040)
        self.assertEqual(lem["forced_4color_edge_band_delta5"], [28, 36])
        w = verify_sharp_36edge_d40_witness()
        self.assertEqual(w["edges"], 36)
        self.assertEqual(w["min_degree"], 2)
        self.assertEqual(w["max_degree"], 5)
        self.assertEqual(w["odd_girth"], 9)
        self.assertEqual(w["alpha"], 8)

    def test_04_7_closed_and_5_open_delta56_partition(self) -> None:
        cnts = self.report["master_k17_profile_counts"]
        self.assertEqual(cnts["total_canonical_profiles"], 64)
        self.assertEqual(cnts["target_delta56_profiles"], 12)
        self.assertEqual(cnts["closed_delta56_pure_rup_lrat"], 7)
        self.assertEqual(cnts["total_closed_k17_profiles"], 59)
        self.assertEqual(cnts["remaining_open_delta56_profiles"], 5)
        self.assertEqual(
            tuple(tuple(p) for p in self.report["closed_7_delta56_profiles"]),
            CLOSED_DELTA56_7,
        )
        self.assertEqual(
            tuple(tuple(p) for p in self.report["open_5_delta56_profiles"]),
            OPEN_DELTA56_5,
        )
        for rec in self.report["delta56_12_records"]:
            if rec["status"] == "CLOSED_UNSAT_PURE_RUP_LRAT":
                self.assertEqual(rec["rat_steps"], 0)
                self.assertTrue(rec["verified_cpp"])

    def test_05_lean_module_exists_and_zero_chr36_everywhere(self) -> None:
        self.assertTrue(LEAN_MODULE_PATH.exists())
        lean_txt = LEAN_MODULE_PATH.read_text(encoding="utf-8")
        for tok in ("sorryAx", "native_decide"):
            for line in lean_txt.splitlines():
                s = line.strip()
                if not s.startswith("--") and not s.startswith("/-") and not s.startswith("*") and "ZERO" not in s and "0 sorry" not in s:
                    self.assertNotIn(tok, s)
        manifest_p = REPO_MANIFEST_DIR / "delta56_12profiles_manifest_20261208.json"
        tool_p = TOOLS_DIR / "erdos609_k17_delta56_frontier_verifier.py"
        test_p = Path(__file__).resolve()
        aud = audit_zero_chr36([tool_p, test_p, LEAN_MODULE_PATH, manifest_p])
        self.assertEqual(len(aud), 4)
        self.assertTrue(all(v == 0 for v in aud.values()))


if __name__ == "__main__":
    unittest.main()
