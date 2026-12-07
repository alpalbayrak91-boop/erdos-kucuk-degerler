#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for tools/zarankiewicz_14x20_w136_final7_closer.py.

Verifies:
  1. Zero ASCII-36 bytes across verifier, unit tests, Lean 4 file, and certificate JSONs.
  2. Full exact verification of all 7 remaining w = 136 KST profiles (1,195 exact integer
     Farkas certificates + 3 pure-RUP Kissat/LRAT residual proofs + 0 RAT steps -> 520/520).
  3. Live Kissat + drat-trim (-U -L) re-execution when binaries are installed.
  4. Negative tamper rejection on Venn MIR-Farkas, 14-bit Mask-Box-Farkas, and pure-RUP LRAT
     (scale inflation, multiplier sign/perturbation, RAT negative hint injection, non-unit hint).
  5. Cut-soundness fuzzing across random maximal K_{3,3}-free 14x20 binary matrices and
     1_7-orthogonal rank-6 PSD-Mantel contradiction at N_1 = 15.
"""

from __future__ import annotations

import copy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import zarankiewicz_14x20_w136_final7_closer as zc


class TestZarankiewicz14x20W136Final7Closer(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cert5_path = ROOT / "data" / "zar14x20_w136_n8_le1_5prof_certificates.json"
        cls.cert2_path = ROOT / "data" / "zarankiewicz_14x20_w136_final2_p6_p7_certificates.json"
        cls.lrat_path = ROOT / "data" / "zarankiewicz_14x20_w136_final2_p6_p7_lrat.json"
        cls.lean_path = ROOT / "formal" / "Zarankiewicz14x20W136Upper135Soundness.lean"
        cls.closer_path = ROOT / "tools" / "zarankiewicz_14x20_w136_final7_closer.py"
        cls.test_path = Path(__file__).resolve()
        cls.full_result = zc.verify_all_7_profiles(
            cls.cert5_path, cls.cert2_path, cls.lrat_path, run_live_kissat=True
        )

    def test_zero_ascii36_compliance(self) -> None:
        forbidden = chr(36).encode("ascii")
        for path in (
            self.closer_path,
            self.test_path,
            self.lean_path,
            self.cert5_path,
            self.cert2_path,
            self.lrat_path,
        ):
            self.assertTrue(path.exists(), f"Missing deliverable: {path}")
            data = path.read_bytes()
            self.assertNotIn(forbidden, data, f"Forbidden ASCII-36 byte found in {path}")

    def test_all_7_profiles_closed_to_520_of_520(self) -> None:
        res = self.full_result
        self.assertEqual(res["kst_total_profiles_w136"], 520)
        self.assertEqual(res["previously_closed_profiles"], 513)
        self.assertEqual(res["newly_closed_profiles"], 7)
        self.assertEqual(res["total_closed_profiles"], 520)
        self.assertEqual(res["total_exact_integer_farkas_certs"], 1195)
        self.assertEqual(res["total_rat_steps"], 0)
        expected_counts = {
            "8:3,7:11,6:5,5:1": 66,
            "8:3,7:10,6:7": 82,
            "8:2,7:13,6:4,5:1": 38,
            "8:2,7:12,6:6": 64,
            "8:1,7:15,6:3,5:1": 31,
            "8:1,7:14,6:5": 512,
            "7:16,6:4": 402,
        }
        self.assertEqual(set(res["profiles"].keys()), set(expected_counts.keys()))
        for prof, exp_c in expected_counts.items():
            rec = res["profiles"][prof]
            self.assertEqual(rec["status"], "CLOSED_UNSAT")
            self.assertEqual(rec["farkas_certs"], exp_c)

    def test_psd_mantel_rank6_barrier(self) -> None:
        pm = zc.verify_psd_mantel_rank6_barrier()
        self.assertEqual(pm["N_1"], 15)
        self.assertEqual(pm["mantel_edge_cap"], 56)
        self.assertEqual(pm["forced_min_edges"], 58)
        self.assertGreater(pm["forced_min_edges"], pm["mantel_edge_cap"])

    def test_venn_farkas_tamper_rejection(self) -> None:
        b5 = json.loads(self.cert5_path.read_text(encoding="utf-8"))
        p3 = zc.parse_profile("8:2,7:13,6:4,5:1")
        d3 = b5["eliminated_profiles"]["8:2,7:13,6:4,5:1"]
        ap3, _, _ = zc.verify_2col_narrow(p3, d3["pair_narrow_2col"], 136)
        base88 = [(3, 4), (1, 4), (2, 4), (0, 2)]
        good_cert = d3["final_restricted_2col_cert"]
        ub = zc.verify_venn_cert(p3, [8, 8], base88, good_cert, ap=ap3, allowed_vecs={7: {(2, 2, 2, 1)}})
        self.assertLess(ub, 136)

        bad_scale = copy.deepcopy(good_cert)
        bad_scale["scale"] = int(bad_scale["scale"]) + 1
        with self.assertRaises(ValueError):
            zc.verify_venn_cert(p3, [8, 8], base88, bad_scale, ap=ap3, allowed_vecs={7: {(2, 2, 2, 1)}})

        bad_wt = copy.deepcopy(good_cert)
        bad_wt["cuts"][0][1] = 0
        with self.assertRaises(ValueError):
            zc.verify_venn_cert(p3, [8, 8], base88, bad_wt, ap=ap3, allowed_vecs={7: {(2, 2, 2, 1)}})

    def test_mask_box_farkas_tamper_rejection(self) -> None:
        b2 = json.loads(self.cert2_path.read_text(encoding="utf-8"))
        rec = b2["profile_8_1_7_14_6_5"]["c4_canonical_30_clique_certs"][0]
        ap6 = {(6, 6): {0, 1, 2, 3, 4}, (6, 7): {1, 2, 3, 4}, (6, 8): {2, 3, 4}, (7, 7): {2, 3, 4}, (7, 8): {3, 4}}
        cols = [255] + [int(x) for x in rec["c4_cols"]]
        rhs = zc.verify_mask_box_farkas(1, 14, 5, cols, ap6, rec["cert"], forbid_more_c4_on_c0=True)
        self.assertLess(rhs, 0)

        bad_rhs = copy.deepcopy(rec["cert"])
        bad_rhs["rhs"] = int(bad_rhs["rhs"]) - 1
        with self.assertRaises(ValueError):
            zc.verify_mask_box_farkas(1, 14, 5, cols, ap6, bad_rhs, forbid_more_c4_on_c0=True)

    def test_pure_rup_lrat_tamper_and_rat_rejection(self) -> None:
        clauses = [(1,), (-1, 2), (-2,)]
        valid_lrat = "4 0 1 2 3 0\n"
        st = zc.verify_pure_rup_lrat(clauses, valid_lrat)
        self.assertTrue(st["pure_rup"])
        self.assertEqual(st["rat_steps"], 0)

        with self.assertRaises(ValueError):
            zc.verify_pure_rup_lrat(clauses, "4 0 1 -2 3 0\n")

        with self.assertRaises(ValueError):
            zc.verify_pure_rup_lrat(clauses, "4 2 0 1 2 0\n")

    def test_cut_soundness_fuzz(self) -> None:
        fuzz = zc.fuzz_cut_soundness(num_matrices=8, seed=20261206)
        self.assertEqual(fuzz["violations"], 0)
        self.assertGreater(fuzz["cut_evaluations"], 100)


if __name__ == "__main__":
    unittest.main()
