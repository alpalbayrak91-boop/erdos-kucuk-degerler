# SPDX-License-Identifier: MIT
"""Unit tests for M_TA(4, 4, 2) = 10 and M_TA(5, 4, 2) = 16 Cube-and-Conquer CP-SAT/MILP + LRAT UNSAT certificates."""
from __future__ import annotations

import hashlib
import json
import pathlib
import re
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import mta442_cube_conquer_cpsat_milp_unsat as mod  # noqa: E402

CERT_DIR_442 = REPO_ROOT / "data" / "mta442_unsat_certificates"
CERT_DIR_542 = REPO_ROOT / "data" / "mta542_unsat_certificates"


class TestMta442AndMta542CubeConquerUnsatCertificates(unittest.TestCase):
    def test_committed_mta442_tight_shard_lrat_unsat_certificates(self) -> None:
        expected_shards = {
            1: (4, 5),
            2: (6, 7),
            3: (10, 11),
            4: (4, 5),
        }
        report = json.loads((CERT_DIR_442 / "mta442_witnesses_and_unsat_report.json").read_text(encoding="utf-8"))
        self.assertEqual(report["m_ta_4_4_2"]["exact_value"], 10)
        self.assertTrue(report["m_ta_4_4_2"]["upper_bound_proved"])

        for d_min, (opt_sz, refute_k) in expected_shards.items():
            cnf_path = CERT_DIR_442 / f"mta442_d{d_min}_ge{refute_k}.cnf"
            lrat_path = CERT_DIR_442 / f"mta442_d{d_min}_ge{refute_k}.lrat"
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

    def test_mta442_d3_cube_and_conquer_8_cubes_partition_and_lrat(self) -> None:
        bundle_path = CERT_DIR_442 / "mta442_d3_depth3_cubes_ge11.json"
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

    def test_committed_mta542_tight_and_ge17_lrat_unsat_certificates(self) -> None:
        report_path = CERT_DIR_542 / "mta542_witnesses_and_unsat_report.json"
        self.assertTrue(report_path.is_file(), f"Missing {report_path}")
        report = json.loads(report_path.read_text(encoding="utf-8"))
        m542 = report["m_ta_5_4_2"]
        self.assertEqual(m542["exact_value"], 16)
        self.assertEqual(m542["stratum_optimal_sizes_d1_to_d5"], [4, 6, 10, 16, 4])
        self.assertTrue(m542["upper_bound_16_proved"])
        self.assertTrue(m542["lower_bound_16_verified"])
        self.assertTrue(m542["mds_d4_structural_forcing"])

        expected_tight = {
            1: (4, 5),
            2: (6, 7),
            3: (10, 11),
            4: (16, 17),
            5: (4, 5),
        }
        probs_cache = {d: mod.build_mta_shard_hypergraph(5, 4, d) for d in (1, 2, 3, 4, 5)}

        for d_min, (opt_sz, refute_k) in expected_tight.items():
            d_entry = m542["by_d_min"][str(d_min)]
            self.assertEqual(d_entry["cpsat_optimal_size"], opt_sz)
            self.assertEqual(d_entry["ge17_cpsat_status"], "INFEASIBLE")
            self.assertEqual(d_entry["ge17_milp_status"], "INFEASIBLE")
            self.assertTrue(d_entry["ge17_dual_engines_agree"])

            ok_w, _, _ = mod.verify_2ta_bruteforce(d_entry["witness"])
            self.assertTrue(ok_w)
            self.assertEqual(len(d_entry["witness"]), opt_sz)

            cnf_path = CERT_DIR_542 / f"mta542_d{d_min}_ge{refute_k}.cnf"
            lrat_path = CERT_DIR_542 / f"mta542_d{d_min}_ge{refute_k}.lrat"
            self.assertTrue(cnf_path.is_file(), f"Missing {cnf_path}")
            self.assertTrue(lrat_path.is_file(), f"Missing {lrat_path}")

            cnf_text = cnf_path.read_text(encoding="utf-8")
            lrat_text = lrat_path.read_text(encoding="utf-8")
            nvars_disk, clauses_disk = mod.parse_dimacs_cnf(cnf_text)
            nvars_gen, clauses_gen, _ = mod.encode_mta_clique_selector_at_least_k_cnf(
                5, 4, d_min, refute_k, prob=probs_cache[d_min]
            )
            self.assertEqual(nvars_disk, nvars_gen)
            self.assertEqual(clauses_disk, clauses_gen)

            verdict = mod.verify_lrat_proof(clauses_disk, lrat_text.splitlines())
            self.assertTrue(verdict["verified"], f"M_TA(5,4,2) LRAT failed on d={d_min}: {verdict}")
            self.assertEqual(verdict["lrat_sha256"], d_entry["tight_lrat_unsat_certificate"]["lrat_sha256"])

        # Also check standalone d_min=3 |C|>=17 single-RUP LRAT certificate
        cnf_d3_17 = (CERT_DIR_542 / "mta542_d3_ge17.cnf").read_text(encoding="utf-8")
        lrat_d3_17 = (CERT_DIR_542 / "mta542_d3_ge17.lrat").read_text(encoding="utf-8")
        nv17, cls17 = mod.parse_dimacs_cnf(cnf_d3_17)
        nv17_g, cls17_g, _ = mod.encode_mta_clique_selector_at_least_k_cnf(5, 4, 3, 17, prob=probs_cache[3])
        self.assertEqual(nv17, nv17_g)
        self.assertEqual(cls17, cls17_g)
        v17 = mod.verify_lrat_proof(cls17, lrat_d3_17.splitlines())
        self.assertTrue(v17["verified"])
        self.assertEqual(v17["lrat_steps"], 1)

        # Verify both d3 and d4 depth-3 Cube-and-Conquer bundles for |C| >= 17
        for tag, d_val in (("d3", 3), ("d4", 4)):
            bpath = CERT_DIR_542 / f"mta542_{tag}_depth3_cubes_ge17.json"
            self.assertTrue(bpath.is_file(), f"Missing {bpath}")
            bundle = json.loads(bpath.read_text(encoding="utf-8"))
            cover = mod.verify_cube_partition_completeness(
                bundle["branch_vars_1indexed"], [c["cube_lits"] for c in bundle["cubes"]]
            )
            self.assertTrue(cover["complete"])
            self.assertEqual(cover["covered"], 8)
            for c_entry in bundle["cubes"]:
                self.assertEqual(c_entry["cpsat_status"], "INFEASIBLE")
                self.assertEqual(c_entry["milp_status"], "INFEASIBLE")
                self.assertTrue(c_entry["engines_agree"])
                _, cls_cube, _ = mod.encode_mta_clique_selector_at_least_k_cnf(
                    5, 4, d_val, 17, cube_lits=c_entry["cube_lits"], prob=probs_cache[d_val]
                )
                vcube = mod.verify_lrat_proof(cls_cube, c_entry["lrat_lines"])
                self.assertTrue(vcube["verified"])
                self.assertEqual(vcube["lrat_sha256"], c_entry["lrat_certificate"]["lrat_sha256"])

    def test_lrat_verifier_rejects_tampered_proofs(self) -> None:
        clauses = [[1], [-1, 2], [-2]]
        valid_lrat = ["4 0 1 2 3 0"]
        self.assertTrue(mod.verify_lrat_proof(clauses, valid_lrat)["verified"])

        bad_nonunit = ["4 0 2 1 3 0"]
        self.assertFalse(mod.verify_lrat_proof(clauses, bad_nonunit)["verified"])

        incomplete = ["4 2 0 1 2 0"]
        self.assertFalse(mod.verify_lrat_proof(clauses, incomplete)["verified"])

        missing_id = ["4 0 1 99 0"]
        self.assertFalse(mod.verify_lrat_proof(clauses, missing_id)["verified"])

    def test_extremal_uniqueness_48_mta442_and_96_mta542_reed_solomon(self) -> None:
        w10 = mod.make_ag23_disjoint_union_witness(4)
        self.assertEqual(len(w10), 10)
        ok10, desc10, err10 = mod.verify_2ta_bruteforce(w10)
        self.assertTrue(ok10)
        self.assertIsNone(err10)
        self.assertEqual(desc10, 432)

        uniq442 = mod.enumerate_all_mta442_size10_witnesses()
        self.assertEqual(uniq442["labeled_size10_count"], 48)
        self.assertTrue(uniq442["all_bruteforce_verified"])
        self.assertTrue(uniq442["all_isomorphic_to_ag23_plus_singleton"])
        self.assertEqual(uniq442["monomial_orbit_count"], 1)

        rs16 = mod.make_f4_reed_solomon_n5_witness()
        self.assertEqual(len(rs16), 16)
        ok16, desc16, err16 = mod.verify_2ta_bruteforce(rs16)
        self.assertTrue(ok16)
        self.assertIsNone(err16)
        self.assertEqual(desc16, 1920)

        uniq542 = mod.enumerate_all_mta542_size16_witnesses()
        self.assertEqual(uniq542["labeled_size16_count"], 96)
        self.assertEqual(uniq542["matched_reed_solomon_orbit_count"], 96)
        self.assertTrue(uniq542["all_bruteforce_verified"])
        self.assertTrue(uniq542["all_isomorphic_to_f4_reed_solomon"])
        self.assertEqual(uniq542["monomial_orbit_count"], 1)

        rs6 = mod.make_f4_reed_solomon_n6_extended_witness()
        self.assertEqual(len(rs6), 16)
        ok6, desc6, err6 = mod.verify_2ta_bruteforce(rs6)
        self.assertTrue(ok6)
        self.assertIsNone(err6)
        self.assertEqual(desc6, 3456)

    def test_lean4_modules_hygiene_and_zero_currency_symbol_rule(self) -> None:
        guard = mod.ModalFreeTierBudgetGuard(spent_nano_usd=0, daily_spent_nano_usd=0)
        est = guard.estimate_nano_usd(cpu_cores=1.0, ram_gib=0.5, wall_sec=2.0) * 21
        verdict = guard.evaluate(est)
        self.assertTrue(verdict.admitted)
        self.assertFalse(verdict.daily_alarm_triggered)

        blocked = mod.ModalFreeTierBudgetGuard(spent_nano_usd=28_499_999_000).evaluate(50_000)
        self.assertFalse(blocked.admitted)

        preflight_missing = mod.check_modal_token_preflight(home_dir="/nonexistent_dir_modal_test", environ={})
        self.assertFalse(preflight_missing["ready"])
        self.assertEqual(preflight_missing["status"], "ALP_GEREKLI")

        lean_442 = REPO_ROOT / "formal" / "Mta442ExactBoundAndUniversalClosedForm.lean"
        lean_542 = REPO_ROOT / "formal" / "Mta542ReedSolomonExactAndCliqueCounterSoundness.lean"
        for lp in (lean_442, lean_542):
            self.assertTrue(lp.is_file(), f"Missing {lp}")
            code_lines = [
                ln.split("--", 1)[0]
                for ln in lp.read_text(encoding="utf-8").splitlines()
                if not ln.strip().startswith("--")
            ]
            stripped_code = "\n".join(code_lines)
            self.assertIsNone(re.search(r"\bsorry\b", stripped_code))
            self.assertIsNone(re.search(r"\bdecide\b", stripped_code))
            self.assertIsNone(re.search(r"\bnative_decide\b", stripped_code))

        checked_files = [
            REPO_ROOT / "tools" / "mta442_cube_conquer_cpsat_milp_unsat.py",
            lean_442,
            lean_542,
            REPO_ROOT / "reports" / "STRAT_A8CD650E70_MTA442_UNSAT_VE_SINIR_RAPORU.md",
            REPO_ROOT / "reports" / "STRAT_A8CD650E70_MODAL_MTA542_UNSAT_VE_SINIR_RAPORU.md",
            REPO_ROOT / "tests" / "test_mta442_cube_conquer_cpsat_milp_unsat.py",
            CERT_DIR_442 / "mta442_witnesses_and_unsat_report.json",
            CERT_DIR_542 / "mta542_witnesses_and_unsat_report.json",
        ]
        internal_prefix = "/" + "home" + "/" + "alp"
        for p in checked_files:
            raw = p.read_bytes()
            self.assertNotIn(36, raw, f"Forbidden ASCII-36 byte found in {p}")
            self.assertNotIn(internal_prefix, raw.decode("utf-8"), f"Internal path leaked in {p}")

    @unittest.skipUnless(mod.HAS_ORTOOLS and mod.HAS_SCIPY_MILP, "Requires ortools and scipy")
    def test_live_dual_engine_cpsat_and_milp_escalating_cubes(self) -> None:
        res_442 = mod.solve_cube_escalating_dual_engine(
            {
                "cube_id": 0,
                "n": 4,
                "q": 4,
                "d_min": 3,
                "cube_lits": [1, 2, 3],
                "target_min_size": 11,
                "emit_lrat": True,
                "cnf_encoding": "direct",
                "time_ladder_sec": [0.5, 2.0, 8.0],
            }
        )
        self.assertEqual(res_442["cpsat"]["status"], "INFEASIBLE")
        self.assertEqual(res_442["milp_highs"]["status"], "INFEASIBLE")
        self.assertTrue(res_442["engines_agree"])
        self.assertTrue(res_442["lrat_certificate"]["verified"])

        res_542 = mod.solve_cube_escalating_dual_engine(
            {
                "cube_id": 0,
                "n": 5,
                "q": 4,
                "d_min": 4,
                "cube_lits": [1, -2, -3],
                "target_min_size": 17,
                "emit_lrat": True,
                "cnf_encoding": "clique_selector",
                "time_ladder_sec": [0.5, 2.0, 8.0],
            }
        )
        self.assertEqual(res_542["cpsat"]["status"], "INFEASIBLE")
        self.assertEqual(res_542["milp_highs"]["status"], "INFEASIBLE")
        self.assertTrue(res_542["engines_agree"])
        self.assertTrue(res_542["lrat_certificate"]["verified"])


if __name__ == "__main__":
    unittest.main()
