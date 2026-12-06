#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit & Fault-Injection Tests for Clean-Room Referee BLG-6C0F4E13.

Strict KURAL-3: 0 ASCII-36 bytes, currency written exclusively as USD.
"""

from __future__ import annotations

import ast
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools import referee_blg_6c0f4e13_shannon_ramsey as ref  # noqa: E402


class TestRefereeBlg6c0f4e13CleanRoom(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = ref.run_full_referee_audit(run_lean_compiler=True)

    def test_zero_candidate_imports_and_zero_ascii36(self) -> None:
        ref_path = ROOT / "tools" / "referee_blg_6c0f4e13_shannon_ramsey.py"
        test_path = pathlib.Path(__file__).resolve()
        for p in (ref_path, test_path):
            raw = p.read_bytes()
            self.assertEqual(raw.count(36), 0, f"ASCII-36 byte found in {p}")

        tree = ast.parse(ref_path.read_text(encoding="utf-8"))
        imported_names = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                imported_names.extend(alias.name for alias in node.names)
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported_names.append(node.module)
        for mod in imported_names:
            self.assertNotIn("shannon_c7", mod)
            self.assertNotIn("ramsey_r3_10", mod)

    def test_coi_disclosure_and_top_level_verdict(self) -> None:
        self.assertTrue(self.report["all_ok"])
        self.assertEqual(self.report["verdict"], "DOGRULANDI")
        self.assertEqual(self.report["cost_usd"], "0.0000 USD")
        coi = self.report["coi_audit"]
        self.assertEqual(coi["producer_account"], "fsporkulubu9@gmail.com")
        self.assertEqual(coi["executing_account"], "fsporkulubu9@gmail.com")
        self.assertFalse(coi["coi_zero"])
        self.assertEqual(
            coi["coi_status"],
            "SAME_PRODUCER_ACCOUNT_CLEAN_ROOM_REVERIFICATION",
        )

    def test_shannon_c7_5_c7_10_and_c7_200_exact_bounds(self) -> None:
        sh = self.report["shannon_c7"]
        self.assertTrue(sh["ok"])

        base = sh["c7_5_base"]
        self.assertEqual(base["profile"], [367, 8, 367, 322])
        self.assertEqual(base["h_count"], 26)
        self.assertEqual(base["v_count"], 19)
        self.assertEqual(base["o_count"], 322)
        self.assertEqual(base["all_16807_uncovered_vertices"], 0)
        self.assertEqual(base["all_16807_private_outside_count"], 8)
        self.assertTrue(base["hv_disjoint"])
        self.assertTrue(base["sx_disjoint"])

        c10 = sh["c7_10_star_square"]
        self.assertEqual(c10["size"], 134753)
        self.assertEqual(c10["unordered_pairs_exhaustively_checked"], 9079118128)
        self.assertEqual(c10["duplicates"], 0)
        self.assertEqual(c10["intra_fiber_conflicts"], 0)
        self.assertEqual(c10["cross_fiber_conflicts"], 0)
        self.assertEqual(c10["profile"], [134753, 5152, 134689, 105709])
        self.assertEqual(c10["sha256"], ref.EXPECTED_C7_10_SHA256)

        traj = sh["c7_200_trajectory"]
        self.assertEqual(traj["a200_digits"], 103)
        self.assertTrue(
            traj["exact_int_inequality_a200_times_10000_pow_200_ge_32588_pow_200"]
        )
        self.assertFalse(traj["exact_int_inequality_k100_ge_32588"])
        self.assertTrue(traj["exact_lean_12dp_inequality_holds"])
        self.assertTrue(traj["strictly_beats_gao_321"])
        self.assertEqual(
            traj["theta_c7_200_floor_22dp"],
            "3.2588053698854655725829",
        )

    def test_ramsey_12_order39_witnesses_and_nonisomorphism(self) -> None:
        rm = self.report["ramsey_r3_10"]
        self.assertTrue(rm["ok"])
        self.assertEqual(rm["witness_count"], 12)
        self.assertEqual(
            rm["edge_spectrum"],
            [172, 171, 170, 169, 168, 167, 166, 165, 164, 163, 162, 162],
        )
        self.assertEqual(rm["distinct_degree_sequence_signatures"], 12)
        self.assertEqual(rm["distinct_exact_i9_counts"], 12)
        self.assertEqual(rm["distinct_wl_signatures"], 12)
        if rm["nauty_checked"]:
            self.assertEqual(rm["nauty_unique_canonical_labels"], 12)
        self.assertEqual(rm["total_one_vertex_n40_extensions_checked"], 20527)
        self.assertEqual(rm["valid_one_vertex_n40_extensions"], 0)
        self.assertEqual(rm["global_min_one_vertex_n40_i10"], 444)
        for w in rm["witnesses"]:
            self.assertEqual(w["n"], 39)
            self.assertTrue(w["loopless"])
            self.assertTrue(w["symmetric"])
            self.assertEqual(w["triangles"], 0)
            self.assertEqual(w["exact_i10_count"], 0)
            self.assertEqual(w["alpha"], 9)

    def test_lean4_trust0_and_sha256_audit(self) -> None:
        fl = self.report["files_and_lean4"]
        self.assertTrue(fl["ok"])
        self.assertTrue(fl["all_sha256_match"])
        self.assertEqual(fl["total_ascii36_bytes"], 0)
        self.assertEqual(fl["lean_static"]["theorem_count"], 19)
        self.assertEqual(fl["lean_static"]["sorry_token_count"], 0)
        if fl["lean_compile"]["executed"]:
            self.assertEqual(fl["lean_compile"]["exit_code"], 0)
            self.assertEqual(fl["lean_compile"]["axiom_lines_count"], 19)
            self.assertFalse(fl["lean_compile"]["has_sorryAx"])
            self.assertFalse(fl["lean_compile"]["has_ofReduceBool"])
            self.assertFalse(fl["lean_compile"]["has_classical_choice"])

    def test_fault_injection_detectors(self) -> None:
        # Confusable pair in C_7^5 must be rejected
        bad_c7 = ref.verify_c7_5_independent_set_clean(
            [(0, 0, 0, 0, 0), (1, 1, 6, 0, 1)]
        )
        self.assertFalse(bad_c7["valid"])
        self.assertGreaterEqual(bad_c7["conflicts"], 1)

        # Non-confusable pair in C_7^5 (distance 2 in coord 0) must pass
        good_c7 = ref.verify_c7_5_independent_set_clean(
            [(0, 0, 0, 0, 0), (2, 0, 0, 0, 0)]
        )
        self.assertTrue(good_c7["valid"])

        # Empty 10-vertex graph has C(10, 10) = 1 independent 10-set
        empty10 = [0] * 10
        self.assertEqual(
            ref.count_independent_sets_exact(empty10, (1 << 10) - 1, 10),
            1,
        )
        # Complete graph K_10 has 0 independent 2-sets
        k10 = [((1 << 10) - 1) ^ (1 << v) for v in range(10)]
        self.assertEqual(
            ref.count_independent_sets_exact(k10, (1 << 10) - 1, 2),
            0,
        )


if __name__ == "__main__":
    unittest.main()
