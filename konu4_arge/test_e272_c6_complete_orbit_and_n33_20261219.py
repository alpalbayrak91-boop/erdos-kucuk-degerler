#!/usr/bin/env python3
"""
Unit test suite for Erdos #272 c = 6 Analytical Orbit-Block Lower Bounds
and Small-N Phase Transition / Universal N >= 33 Combinatorial Verifier.

Packet: FLEX-OM-DERIN-00DECD55 (KONU-4-ONCU-ARGE-VITRIN, fsporkulubu9)
"""

from __future__ import annotations

import ast
import json
import sys
import tempfile
import unittest
from pathlib import Path

CUR_DIR = Path(__file__).resolve().parent
if str(CUR_DIR) not in sys.path:
    sys.path.insert(0, str(CUR_DIR))

import e272_c6_complete_orbit_and_n33_verifier_20261219 as vmod


class TestErdos272C6OrbitAndN33(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp_dir = tempfile.TemporaryDirectory()
        cls.cert_path = Path(cls.tmp_dir.name) / "cert.json"
        cls.report = vmod.run_all_verifications(cls.cert_path)

    @classmethod
    def tearDownClass(cls) -> None:
        cls.tmp_dir.cleanup()

    def test_01_ast_zero_assert_and_zero_ascii36_hygiene(self) -> None:
        targets = [
            CUR_DIR / "e272_c6_complete_orbit_and_n33_verifier_20261219.py",
            Path(__file__).resolve(),
        ]
        for p in targets:
            src = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, f"Forbidden ASCII-36 found in {p.name}")
            tree = ast.parse(src, filename=str(p))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {p.name}")

    def test_02_dyadic_blocks_and_11_partitions(self) -> None:
        mod_a = self.report["module_a_dyadic_blocks_and_p6_partitions"]
        self.assertEqual(mod_a["p6_count"], 11)
        self.assertEqual(mod_a["r_odd_ge_3_count"], 7)
        self.assertGreaterEqual(mod_a["c6_double_occupancy_min_phi"], 3)
        self.assertEqual(mod_a["connected_blocks_checked"], 861)

    def test_03_c6_star_three_dyadic_blocks_inside_two_orbits(self) -> None:
        c6_star = (-8, -6, -2, 2, 6, 8)
        blks = vmod.dyadic_blocks(c6_star)
        self.assertEqual(blks, [(-8, 8), (-6, 6), (-2, 2)])
        self.assertEqual(vmod.phi_min_of_set(c6_star), 3)

    def test_04_subgroup_interval_and_scaling_invariance(self) -> None:
        mod_b = self.report["module_b_subgroup_interval_and_scaling"]
        self.assertEqual(mod_b["subgroup_interval_trials"], 5000)
        self.assertEqual(mod_b["counterexamples"], 0)
        self.assertEqual(mod_b["scaling_g_verified_max"], 12)

    def test_05_single_kink_same_sign_refutation_and_opposite_sign_closure(self) -> None:
        mod_c = self.report["module_c_r_blk_1_single_kink"]
        self.assertTrue(mod_c["same_sign_d9_t3_x8_1step_counterexample_confirmed"])
        self.assertEqual(mod_c["single_kink_configs_verified"], 125)
        self.assertEqual(mod_c["opposite_sign_1step_survivors"], 0)

    def test_06_two_block_51_42_33_obstructions(self) -> None:
        mod_d = self.report["module_d_r_blk_2_two_blocks"]
        self.assertGreater(mod_d["checked_51_configs"], 100)
        self.assertGreater(mod_d["checked_42_configs"], 200)
        self.assertGreater(mod_d["checked_33_cross_orbit_configs"], 500)
        self.assertEqual(mod_d["sporadic_33_pair_2_12_survivors"], [4, 6])
        self.assertEqual(mod_d["sporadic_33_pair_m4_3_survivors"], [])

    def test_07_exact_n7_and_n8_including_crooked_sets(self) -> None:
        n78 = self.report["module_e_phase_transitions_and_n33_induction"]["n7_n8_exact"]
        self.assertEqual(n78["N7_exact_M6"], 0)
        self.assertEqual(n78["N7_exact_Delta6"], 21)
        self.assertEqual(n78["N8_exact_M6_including_crooked"], 16)
        self.assertEqual(n78["N8_exact_Delta6_including_crooked"], 12)

    def test_08_all_six_phase_transition_seeds_and_n17_improvement(self) -> None:
        seeds = self.report["module_e_phase_transitions_and_n33_induction"]["phase_seeds"]
        by_n = {row["N0"]: row for row in seeds}
        self.assertEqual(by_n[8]["delta_upper_bound"], 12)
        self.assertEqual(by_n[9]["delta_upper_bound"], 7)
        self.assertEqual(by_n[13]["delta_upper_bound"], 6)
        self.assertEqual(by_n[17]["delta_upper_bound"], 5)
        self.assertEqual(by_n[17]["g_card"], 131)
        self.assertEqual(by_n[25]["delta_upper_bound"], 4)
        self.assertEqual(by_n[33]["delta_upper_bound"], 3)
        self.assertEqual(by_n[33]["g_card"], 525)
        self.assertEqual(by_n[33]["pairwise_ap_checks"], 137550)

    def test_09_step_extension_n34_to_n36(self) -> None:
        exts = self.report["module_e_phase_transitions_and_n33_induction"]["n34_to_n36_step_extensions"]
        self.assertEqual([e["N"] for e in exts], [34, 35, 36])
        self.assertEqual([e["g_card"] for e in exts], [558, 592, 627])
        self.assertTrue(all(e["delta"] == 3 for e in exts))

    def test_10_certificate_json_roundtrip(self) -> None:
        loaded = json.loads(self.cert_path.read_text(encoding="utf-8"))
        self.assertEqual(loaded["status"], "ALL_CHECKS_PASSED")
        self.assertEqual(len(loaded["module_e_phase_transitions_and_n33_induction"]["n33_z34_sets"]), 34)


if __name__ == "__main__":
    unittest.main(verbosity=2)
