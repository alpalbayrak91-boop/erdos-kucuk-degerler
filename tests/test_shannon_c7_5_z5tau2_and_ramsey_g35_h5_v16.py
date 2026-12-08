#!/usr/bin/env python3
"""Unit test suite for AlpLab KONU-4 v16 (STRAT-B6FC650390) Live Colab Pro/Ultra package."""
from __future__ import annotations

import json
import unittest
from pathlib import Path

from tools.shannon_c7_5_z5tau2_and_ramsey_g35_h5_v16 import (
    build_equivariant_adj,
    enumerate_all14_triangle_free_h5,
    verify_c7_5_independent_set,
    verify_pure_rup_lrat_lines,
    verify_ramsey_n40_graph,
    verify_v16_bundle,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestShannonC7Z5Tau2AndRamseyG35H5V16(unittest.TestCase):
    def test_01_full_v16_colab_bundle_verification(self) -> None:
        summary = verify_v16_bundle(REPO_ROOT)
        self.assertEqual(
            summary["bundle_sha256"],
            "3569bed2950854b1fc418ff41ad0af0ba4450eb7ebef4f84980dfcead0820ce6",
        )
        self.assertEqual(
            summary["colab_log_sha256"],
            "975d8b2e24d42a538e238cea8f8a3fc683f197e3ebd17acb96c876923a28c057",
        )
        self.assertEqual(summary["shannon_z5_tau2_size"], 362)
        self.assertEqual(
            summary["shannon_z5_tau2_sha256"],
            "d9546b12782a96678233c8dc6c865f116eb25a261b03a355caf14eda7722d5ca",
        )
        self.assertEqual(summary["shannon_cyclic5_sigma_size"], 308)
        self.assertEqual(summary["shannon_nonps_size"], 365)
        self.assertEqual(summary["g35_h5_labeled_tf5"], 388)
        self.assertEqual(summary["g35_h5_classes_unsat"], 14)
        self.assertEqual(summary["g35_h5_total_pure_rup_steps"], 805485)
        self.assertEqual(summary["c5_g35_best_exact_i10"], 372)
        self.assertEqual(summary["ramsey_z5_deg9_exact_i10"], 759)
        self.assertEqual(summary["ramsey_z5_deg10_exact_i10"], 135)

    def test_02_exhaustive_1024_five_vertex_triangle_free_census(self) -> None:
        total, tf_lab, ord14 = enumerate_all14_triangle_free_h5()
        self.assertEqual(total, 1024)
        self.assertEqual(tf_lab, 388)
        self.assertEqual(len(ord14), 14)
        self.assertTrue(all(len(edges) <= 6 for edges in ord14))

    def test_03_pure_rup_lrat_verifier_accepts_valid_and_rejects_rat_or_bad_hint(self) -> None:
        cnf = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        lrat_ok = [
            "5 2 0 1 2 0",
            "6 -2 0 3 4 0",
            "7 0 5 6 0",
        ]
        res = verify_pure_rup_lrat_lines(cnf, lrat_ok)
        self.assertTrue(res["verified"])
        self.assertEqual(res["rat_steps"], 0)
        self.assertEqual(res["derived_rup_steps"], 3)
        with self.assertRaises(ValueError):
            verify_pure_rup_lrat_lines(cnf, ["5 2 0 -1 2 0", "6 0 5 0"])
        with self.assertRaises(ValueError):
            verify_pure_rup_lrat_lines(cnf, ["5 2 0 1 0"])

    def test_04_shannon_verifier_rejects_32clique_conflict(self) -> None:
        with self.assertRaises(ValueError):
            verify_c7_5_independent_set([[0, 0, 0, 0, 0], [1, 1, 0, 6, 1]])

    def test_05_ramsey_z5_records_improve_over_v15(self) -> None:
        polish = json.loads(
            (
                REPO_ROOT
                / "data"
                / "verified_witnesses"
                / "strat_b6fc650390_v16_z5_post_polish_witnesses.json"
            ).read_text(encoding="utf-8")
        )
        r9 = polish["z5_8orbit_deg_le_9_record"]
        r10 = polish["z5_8orbit_deg_le_10_record"]
        v9 = verify_ramsey_n40_graph(build_equivariant_adj(r9["z5_bits"], 8, 5))
        v10 = verify_ramsey_n40_graph(build_equivariant_adj(r10["z5_bits"], 8, 5))
        self.assertEqual(v9["triangles"], 0)
        self.assertLessEqual(v9["max_deg"], 9)
        self.assertEqual(v9["exact_i10"], 759)
        self.assertLess(v9["exact_i10"], 993)
        self.assertEqual(v10["triangles"], 0)
        self.assertLessEqual(v10["max_deg"], 10)
        self.assertEqual(v10["exact_i10"], 135)
        self.assertLess(v10["exact_i10"], 175)

    def test_06_zero_currency_symbols_across_all_v16_artifacts(self) -> None:
        paths = [
            REPO_ROOT / "formal" / "ShannonC7Z5SublatticeAndG35Order40Soundness.lean",
            REPO_ROOT / "tools" / "shannon_c7_5_z5tau2_and_ramsey_g35_h5_v16.py",
            REPO_ROOT / "tests" / "test_shannon_c7_5_z5tau2_and_ramsey_g35_h5_v16.py",
            REPO_ROOT / "notebooks" / "colab_shannon_c7_5_368_and_ramsey_r3_10_v16.ipynb",
            REPO_ROOT / "docs" / "colab_shannon_ramsey_v16_STRAT-B6FC650390.log",
            REPO_ROOT / "data" / "verified_witnesses" / "strat_b6fc650390_v16_colab_live_bundle.json",
            REPO_ROOT / "data" / "verified_witnesses" / "strat_b6fc650390_v16_z5_post_polish_witnesses.json",
        ]
        for p in paths:
            self.assertTrue(p.exists(), f"Missing v16 file: {p}")
            self.assertNotIn(chr(36), p.read_text(encoding="utf-8"), f"Currency symbol found in {p}")


if __name__ == "__main__":
    unittest.main()
