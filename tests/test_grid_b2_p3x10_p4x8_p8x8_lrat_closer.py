#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit test suite for tools/grid_b2_p3x10_p4x8_p8x8_lrat_closer.py.

Covers:
  - FLEX-202612071729-A4AF4C: b_2(P_3 x P_10) = 9 and b_2(P_4 x P_8) = 9 pure-RUP LRAT (RAT = 0)
  - KONU-4 Ozel Direktif (3): b_2(P_8 x P_8) = 12 (11 vs 12 resolution) + COI=0 dual-referee audit
  - Adversarial pure-RUP LRAT kernel rejection tests (RAT hints, missing empty clause, bad hints)
  - Zero ASCII-36 (chr(36) == 0), zero ast.Assert, 0.0000 USD hygiene
"""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from tools import grid_b2_p3x10_p4x8_p8x8_lrat_closer as closer


class TestGridB2LratCloser(unittest.TestCase):
    def test_01_hygiene_zero_chr36_and_zero_ast_assert(self) -> None:
        targets = [
            PROJECT_ROOT / "tools" / "grid_b2_p3x10_p4x8_p8x8_lrat_closer.py",
            Path(__file__).resolve(),
            closer.FRONTIER_JSON_PATH,
        ]
        if closer.MANIFEST_JSON_PATH.is_file():
            targets.append(closer.MANIFEST_JSON_PATH)
        details = closer.audit_file_hygiene(targets)
        self.assertGreaterEqual(len(details), 3)
        for info in details.values():
            self.assertEqual(info["chr36_count"], 0)
            self.assertEqual(info["ast_assert_count"], 0)

    def test_02_orbit_algebra_and_lex_prefix_compatibility(self) -> None:
        o_3x10 = closer.compute_s2_s3_orbits(3, 10)
        self.assertEqual(o_3x10["vertices"], 30)
        self.assertEqual(o_3x10["aut_order"], 4)
        self.assertEqual(o_3x10["can_pairs_total"], 130)
        self.assertEqual(o_3x10["overlap_can_pairs"], 22)
        self.assertEqual(o_3x10["disjoint_can_pairs"], 108)
        self.assertEqual(o_3x10["kept_t3_s3_triples"], 596)
        self.assertTrue(o_3x10["lex_prefix_compatibility_ok"])

        o_4x8 = closer.compute_s2_s3_orbits(4, 8)
        self.assertEqual(o_4x8["vertices"], 32)
        self.assertEqual(o_4x8["aut_order"], 4)
        self.assertEqual(o_4x8["overlap_can_pairs"], 21)
        self.assertTrue(o_4x8["lex_prefix_compatibility_ok"])

        o_8x8 = closer.compute_s2_s3_orbits(8, 8)
        self.assertEqual(o_8x8["vertices"], 64)
        self.assertEqual(o_8x8["aut_order"], 8)
        self.assertEqual(o_8x8["can_pairs_total"], 278)
        self.assertEqual(o_8x8["overlap_can_pairs"], 28)
        self.assertEqual(o_8x8["disjoint_can_pairs"], 250)
        self.assertTrue(o_8x8["lex_prefix_compatibility_ok"])

    def test_03_three_simulator_parity_and_lyapunov_perimeter(self) -> None:
        diag = []
        for k in range(1, 9):
            w = closer.DIAGONAL_WITNESSES_N1_TO_N8[k]
            s1 = closer.simulate_b2_set_lyapunov(k, k, w)
            ok2, cnt2, tr2 = closer.simulate_b2_grid2d(k, k, w)
            ok3, cnt3, tr3 = closer.simulate_b2_bitboard(k, k, w)
            self.assertTrue(s1["ok"])
            self.assertTrue(ok2)
            self.assertTrue(ok3)
            self.assertEqual(cnt2, k * k)
            self.assertEqual(cnt3, k * k)
            self.assertEqual(s1["trace_counts"], tr2)
            self.assertEqual(tr2, tr3)
            self.assertEqual(s1["trace_semi_perims"][-1], 2 * k)
            if len(w) > 1:
                prev = closer.simulate_b2_set_lyapunov(k, k, w[:-1])
                self.assertFalse(prev["ok"])
            diag.append(len(w))
        self.assertEqual(diag, [1, 3, 5, 6, 8, 9, 10, 12])

        for m, n, gkey in ((3, 10, "P_3xP_10"), (4, 8, "P_4xP_8")):
            for w in closer.WITNESSES_PART_A[gkey]:
                self.assertEqual(len(w), 9)
                s1 = closer.simulate_b2_set_lyapunov(m, n, w)
                ok2, cnt2, tr2 = closer.simulate_b2_grid2d(m, n, w)
                ok3, cnt3, tr3 = closer.simulate_b2_bitboard(m, n, w)
                self.assertTrue(s1["ok"] and ok2 and ok3)
                self.assertEqual(cnt2, m * n)
                self.assertEqual(cnt3, m * n)
                self.assertEqual(s1["trace_counts"], tr2)
                self.assertEqual(tr2, tr3)
                self.assertFalse(closer.simulate_b2_set_lyapunov(m, n, w[:-1])["ok"])

        for w in closer.WITNESSES_P8X8_T12:
            self.assertEqual(len(w), 12)
            s1 = closer.simulate_b2_set_lyapunov(8, 8, w)
            ok2, cnt2, tr2 = closer.simulate_b2_grid2d(8, 8, w)
            ok3, cnt3, tr3 = closer.simulate_b2_bitboard(8, 8, w)
            self.assertTrue(s1["ok"] and ok2 and ok3)
            self.assertEqual(cnt2, 64)
            self.assertEqual(s1["trace_counts"], tr2)
            self.assertEqual(tr2, tr3)
            self.assertFalse(closer.simulate_b2_set_lyapunov(8, 8, w[:-1])["ok"])

        with self.assertRaises(RuntimeError):
            closer.simulate_b2_set_lyapunov(3, 10, [(3, 0)])

    def test_04_pure_python_lrat_kernel_soundness_and_rat_rejection(self) -> None:
        # Valid 2-variable pure-RUP UNSAT proof: (x1) & (-x1 | x2) & (-x2)
        cls = [(1,), (-1, 2), (-2,)]
        valid_lrat = "4 2 0 1 2 0\n5 0 4 3 0\n"
        res_ok = closer.verify_lrat_pure_rup_python(2, cls, valid_lrat)
        self.assertTrue(res_ok.verified)
        self.assertEqual(res_ok.rat_steps, 0)
        self.assertEqual(res_ok.empty_clause_id, 5)

        # Adversarial 1: Negative hint ID (RAT step) must be strictly rejected
        rat_lrat = "4 2 0 1 -2 0\n5 0 4 3 0\n"
        res_rat = closer.verify_lrat_pure_rup_python(2, cls, rat_lrat)
        self.assertFalse(res_rat.verified)
        self.assertEqual(res_rat.rat_steps, 1)
        self.assertIn("rat_hint_forbidden", res_rat.reason)

        # Adversarial 2: Missing empty clause must be rejected
        no_empty = "4 2 0 1 2 0\n"
        res_ne = closer.verify_lrat_pure_rup_python(2, cls, no_empty)
        self.assertFalse(res_ne.verified)
        self.assertEqual(res_ne.reason, "missing_empty_clause")

        # Adversarial 3: Invalid RUP deduction must be rejected
        bad_rup = "4 -1 0 2 0\n5 0 1 4 0\n"
        res_bad = closer.verify_lrat_pure_rup_python(2, cls, bad_rup)
        self.assertFalse(res_bad.verified)

    def test_05_small_grid_calibration_unrestricted_vs_s2s3_vs_cpsat(self) -> None:
        cal = closer.run_small_grid_calibration()
        self.assertEqual(cal["P_1xP_1"]["exact_b2"], 1)
        self.assertEqual(cal["P_2xP_2"]["exact_b2"], 3)
        self.assertEqual(cal["P_3xP_3"]["exact_b2"], 5)
        self.assertEqual(cal["P_4xP_4"]["exact_b2"], 6)

    def test_06_part_a_p3x10_and_p4x8_pure_rup_lrat_certificates(self) -> None:
        for m, n, tag in ((3, 10, "b2_p3x10_t8_s2s3"), (4, 8, "b2_p4x8_t8_s2s3")):
            top, cls, _ = closer.build_pure_s2_s3_zero_barrier_cnf(m, n, 8, enable_symmetry=True)
            expected_cnf = (
                f"p cnf {top} {len(cls)}\n"
                + "\n".join(" ".join(map(str, c)) + " 0" for c in cls)
                + "\n"
            )
            cnf_gz = closer.CERT_DIR / f"{tag}.cnf.gz"
            lrat_gz = closer.CERT_DIR / f"{tag}.lrat.gz"
            self.assertTrue(cnf_gz.is_file(), f"Missing {cnf_gz}")
            self.assertTrue(lrat_gz.is_file(), f"Missing {lrat_gz}")
            info = closer.verify_stored_lrat_pair(cnf_gz, lrat_gz, force_python_kernel=False)
            self.assertTrue(info["verified"])
            self.assertEqual(info["rat_steps"], 0)
            self.assertEqual(info["cnf_bytes"], len(expected_cnf))

    def test_07_part_b_p8x8_t11_frontier107_quad_engine_and_coi0(self) -> None:
        self.assertTrue(closer.FRONTIER_JSON_PATH.is_file())
        fdoc = json.loads(closer.FRONTIER_JSON_PATH.read_text(encoding="utf-8"))
        self.assertEqual(fdoc["t10_layers"], [28, 1102, 36586, 8832, 0])
        self.assertEqual(fdoc["t11_min_layers"], [28, 1102, 36586, 891780, 9321640, 3171021, 41412, 107])
        self.assertEqual(fdoc["t11_max_layers"], fdoc["t11_min_layers"])
        self.assertTrue(fdoc["dual_engine_orbit_bijection"])

        fver = closer.verify_p8x8_frontier107_independent(fdoc["frontier_t9_hex"])
        self.assertEqual(fver["frontier_count"], 107)
        self.assertEqual(fver["bitboard_2step_completions"], 0)
        self.assertEqual(fver["cpsat_status"], "INFEASIBLE")
        self.assertTrue(fver["pysat_cadical195_unsat"])
        self.assertTrue(fver["pure_rup_lrat"]["verified"])
        self.assertEqual(fver["pure_rup_lrat"]["rat_steps"], 0)

        coi = closer.check_coi0_governance(fdoc)
        self.assertTrue(coi["coi0_vs_blg_fd9e1d97"])
        self.assertTrue(coi["coi0_vs_flex_parent"])
        self.assertTrue(coi["self_coi_oeis_promotion_blocked"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
