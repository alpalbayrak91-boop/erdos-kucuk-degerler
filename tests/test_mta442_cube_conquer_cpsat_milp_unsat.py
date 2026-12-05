# SPDX-License-Identifier: MIT
"""Unit tests for STRAT-A8CD650E70 M_TA(4, 4, 2) = 10 witnesses, Cube-and-Conquer, and LRAT UNSAT certificates."""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import mta442_cube_conquer_cpsat_milp_unsat as mod  # noqa: E402

CERT_DIR = REPO_ROOT / "data" / "mta442_unsat_certificates"


class TestMta442CubeConquerUnsatCertificates(unittest.TestCase):
    def test_committed_tight_shard_lrat_unsat_certificates(self) -> None:
        expected_shards = {
            1: (4, 5),
            2: (6, 7),
            3: (10, 11),
            4: (4, 5),
        }
        report = json.loads((CERT_DIR / "mta442_witnesses_and_unsat_report.json").read_text(encoding="utf-8"))
        self.assertEqual(report["m_ta_4_4_2"]["exact_value"], 10)
        self.assertTrue(report["m_ta_4_4_2"]["upper_bound_proved"])

        for d_min, (opt_sz, refute_k) in expected_shards.items():
            cnf_path = CERT_DIR / f"mta442_d{d_min}_ge{refute_k}.cnf"
            lrat_path = CERT_DIR / f"mta442_d{d_min}_ge{refute_k}.lrat"
            self.assertTrue(cnf_path.is_file(), f"Missing {cnf_path}")
            self.assertTrue(lrat_path.is_file(), f"Missing {lrat_path}")

            cnf_text = cnf_path.read_text(encoding="utf-8")
            lrat_text = lrat_path.read_text(encoding="utf-8")
            nvars_disk, clauses_disk = mod.parse_dimacs_cnf(cnf_text)
            nvars_gen, clauses_gen, _ = mod.encode_mta_at_least_k_cnf(4, 4, d_min, refute_k)
            self.assertEqual(nvars_disk, nvars_gen)
            self.assertEqual(clauses_disk, clauses_gen)

            verdict = mod.verify_lrat_proof(clauses_disk, lrat_text.splitlines())
            self.assertTrue(verdict["verified"], f"LRAT failed on d_min={d_min}: {verdict}")
            self.assertTrue(verdict["derived_empty_clause"])

            meta = report["m_ta_4_4_2"]["by_d_min"][str(d_min)]["tight_lrat_unsat_certificate"]
            self.assertEqual(meta["optimal_size"], opt_sz)
            self.assertEqual(meta["cnf_sha256"], hashlib.sha256(cnf_text.encode("utf-8")).hexdigest())
            self.assertEqual(meta["lrat_sha256"], verdict["lrat_sha256"])

    def test_d3_cube_and_conquer_8_cubes_partition_and_lrat(self) -> None:
        bundle_path = CERT_DIR / "mta442_d3_depth3_cubes_ge11.json"
        self.assertTrue(bundle_path.is_file())
        bundle = json.loads(bundle_path.read_text(encoding="utf-8"))
        branch_vars = bundle["branch_vars_1indexed"]
        cubes_list = [c["cube_lits"] for c in bundle["cubes"]]
        cover = mod.verify_cube_partition_completeness(branch_vars, cubes_list)
        self.assertTrue(cover["complete"])
        self.assertEqual(cover["covered"], 8)

        for c_entry in bundle["cubes"]:
            self.assertEqual(c_entry["cpsat_status"], "INFEASIBLE")
            self.assertEqual(c_entry["milp_status"], "INFEASIBLE")
            self.assertTrue(c_entry["engines_agree"])
            _, clauses, _ = mod.encode_mta_at_least_k_cnf(4, 4, 3, 11, cube_lits=c_entry["cube_lits"])
            verdict = mod.verify_lrat_proof(clauses, c_entry["lrat_lines"])
            self.assertTrue(verdict["verified"])
            self.assertEqual(verdict["lrat_sha256"], c_entry["lrat_certificate"]["lrat_sha256"])

    def test_lrat_verifier_rejects_tampered_proofs(self) -> None:
        # Unsatisfiable 2-var formula: (1), (-1 V 2), (-2)
        clauses = [[1], [-1, 2], [-2]]
        valid_lrat = ["4 0 1 2 3 0"]
        self.assertTrue(mod.verify_lrat_proof(clauses, valid_lrat)["verified"])

        # Non-unit hint rejection
        bad_nonunit = ["4 0 2 1 3 0"]
        self.assertFalse(mod.verify_lrat_proof(clauses, bad_nonunit)["verified"])

        # Missing empty clause rejection
        incomplete = ["4 2 0 1 2 0"]
        self.assertFalse(mod.verify_lrat_proof(clauses, incomplete)["verified"])

        # Missing hint ID rejection
        missing_id = ["4 0 1 99 0"]
        self.assertFalse(mod.verify_lrat_proof(clauses, missing_id)["verified"])

    def test_extremal_uniqueness_48_labeled_codes_and_f4_rs_n5(self) -> None:
        w10 = mod.make_ag23_disjoint_union_witness(4)
        self.assertEqual(len(w10), 10)
        ok10, desc10, err10 = mod.verify_2ta_bruteforce(w10)
        self.assertTrue(ok10)
        self.assertIsNone(err10)
        self.assertEqual(desc10, 432)

        uniq = mod.enumerate_all_mta442_size10_witnesses()
        self.assertEqual(uniq["labeled_size10_count"], 48)
        self.assertTrue(uniq["all_bruteforce_verified"])
        self.assertTrue(uniq["all_isomorphic_to_ag23_plus_singleton"])
        self.assertEqual(uniq["monomial_orbit_count"], 1)

        rs16 = mod.make_f4_reed_solomon_n5_witness()
        self.assertEqual(len(rs16), 16)
        ok16, desc16, err16 = mod.verify_2ta_bruteforce(rs16)
        self.assertTrue(ok16)
        self.assertIsNone(err16)
        self.assertEqual(desc16, 1920)

    def test_modal_budget_guard_and_zero_currency_symbol_rule(self) -> None:
        guard = mod.ModalFreeTierBudgetGuard(spent_nano_usd=0, daily_spent_nano_usd=0)
        est = guard.estimate_nano_usd(cpu_cores=1.0, ram_gib=0.5, wall_sec=2.0) * 12
        verdict = guard.evaluate(est)
        self.assertTrue(verdict.admitted)
        self.assertFalse(verdict.daily_alarm_triggered)

        blocked = mod.ModalFreeTierBudgetGuard(spent_nano_usd=28_499_999_000).evaluate(50_000)
        self.assertFalse(blocked.admitted)

        preflight_missing = mod.check_modal_token_preflight(home_dir="/nonexistent_dir_modal_test", environ={})
        self.assertFalse(preflight_missing["ready"])
        self.assertEqual(preflight_missing["status"], "ALP_GEREKLI")

        checked_files = [
            REPO_ROOT / "tools" / "mta442_cube_conquer_cpsat_milp_unsat.py",
            REPO_ROOT / "formal" / "Mta442ExactBoundAndUniversalClosedForm.lean",
            REPO_ROOT / "reports" / "STRAT_A8CD650E70_MTA442_UNSAT_VE_SINIR_RAPORU.md",
            REPO_ROOT / "tests" / "test_mta442_cube_conquer_cpsat_milp_unsat.py",
            CERT_DIR / "mta442_witnesses_and_unsat_report.json",
        ]
        for p in checked_files:
            raw = p.read_bytes()
            self.assertNotIn(36, raw, f"Forbidden ASCII-36 byte found in {p}")

    @unittest.skipUnless(mod.HAS_ORTOOLS and mod.HAS_SCIPY_MILP, "Requires ortools and scipy")
    def test_live_dual_engine_cpsat_and_milp_escalating_cube(self) -> None:
        res = mod.solve_cube_escalating_dual_engine(
            {
                "cube_id": 0,
                "n": 4,
                "q": 4,
                "d_min": 3,
                "cube_lits": [1, 2, 3],
                "target_min_size": 11,
                "emit_lrat": True,
                "time_ladder_sec": [0.5, 2.0, 8.0],
            }
        )
        self.assertEqual(res["cpsat"]["status"], "INFEASIBLE")
        self.assertEqual(res["milp_highs"]["status"], "INFEASIBLE")
        self.assertTrue(res["engines_agree"])
        self.assertTrue(res["lrat_certificate"]["verified"])


if __name__ == "__main__":
    unittest.main()
