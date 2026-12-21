#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
Unit test suite for STRAT-357D6C218C (v47_mulayimabi98, Carbon):
Unified Parallel Google Colab Free-Tier Shannon C_7^5 + Ramsey R(3, 10; 40) Verified Witness Sweep.
Zero raw assert statements (uses unittest.TestCase methods only), zero ASCII 36, zero hardcoded host paths.
"""
from __future__ import annotations

import importlib.util
import json
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
VERIFIER_PATH = ROOT / "tools" / "verify_shannon_ramsey_v47_mulayimabi98_strat_357d6c218c.py"


def _load_verifier():
    spec = importlib.util.spec_from_file_location("verify_v47_mula", VERIFIER_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load verifier from {VERIFIER_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestShannonRamseyV47Mulayimabi98(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.mod = _load_verifier()
        cls.report = cls.mod.verify_all()

    def test_full_coi0_verification_passes(self) -> None:
        self.assertTrue(bool(self.report["ok"]))
        self.assertEqual(self.report["paket_kodu"], "STRAT-357D6C218C")
        self.assertEqual(self.report["version"], "v47_mulayimabi98")
        self.assertEqual(self.report["model"], "Carbon")

    def test_shannon_30basin_and_highs_lp_barrier(self) -> None:
        sh = self.report["shannon_summary"]
        self.assertGreaterEqual(int(sh["best_verified_size"]), 367)
        self.assertEqual(int(sh["new_B22_to_B29_2slabs_infeasible"]), 280)
        self.assertEqual(sh["cumulative_30basin_1_2_3_4_slabs"], [1050, 3150, 4200, 2100])
        self.assertEqual(int(sh["open_u6_highs_lp_floor_ub"]), 54)
        self.assertGreaterEqual(int(sh["total_distinct_lee_367_classes_verified"]), 30)

    def test_ramsey_198_rem1to3_and_780_178edge_closures(self) -> None:
        rm = self.report["ramsey_summary"]
        self.assertEqual(int(rm["remaining_54x2_rem1to3_2v_models_optimal"]), 108)
        self.assertEqual(int(rm["cumulative_rem1to3_2v_models_optimal"]), 198)
        self.assertEqual(
            int(rm["deg9_178edge_infeasible_pairs_of_780"]) + int(rm["deg9_178edge_feasible_optimal_pairs_of_780"]),
            780,
        )
        self.assertEqual(int(rm["deg9_178edge_infeasible_pairs_of_780"]), 649)
        self.assertEqual(int(rm["deg9_178edge_feasible_optimal_pairs_of_780"]), 131)
        self.assertLessEqual(int(rm["best_deg9"]["exact_I10"]), 20)
        self.assertLessEqual(int(rm["best_unrestricted"]["exact_I10"]), 17)

    def test_parallel_colab_telemetry_and_oneri_separation(self) -> None:
        q = self.report["colab_quota_summary"]
        self.assertEqual(int(q["active_sessions_after"]), 0)
        self.assertGreater(float(q["parallel_overlap_s"]), 0.0)
        unv = json.loads((ROOT / "unverified" / "STRAT-357D6C218C" / "strat_357d6c218c_oneri_unverified.json").read_text(encoding="utf-8"))
        self.assertEqual(unv["etiket"], "ONERI")
        self.assertEqual(int(unv["oneri_record_count"]), len(unv["records"]))
        neg = self.report["negative_self_tests_4_of_4"]
        self.assertTrue(all(bool(v) for v in neg.values()))


if __name__ == "__main__":
    unittest.main()
