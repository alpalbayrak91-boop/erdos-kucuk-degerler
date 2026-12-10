# SPDX-License-Identifier: MIT
"""Unit tests for STRAT-502705FE69 Modal deployed parallel SAT, Python CE & Colab handoff suite."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from budget_guard import FreeTierBudgetGuard
import strat_502705fe69_modal_deploy_sat_colab as mod


class TestStrat502705FE69ModalSuite(unittest.TestCase):
    def test_vdw_3_4_sat_and_cube_unsat(self) -> None:
        r_sat = mod.solve_sat_cube_shard_core({
            "shard_id": "test-vdw17", "problem": "vdw_3_4", "n": 17, "assumptions": []
        })
        self.assertEqual(r_sat["cadical195"], "SAT")
        self.assertEqual(r_sat["glucose42"], "SAT")
        self.assertTrue(r_sat["dual_solver_agree"])
        self.assertTrue(r_sat["witness_verified"])

        r_unsat = mod.solve_sat_cube_shard_core({
            "shard_id": "test-vdw18-c0", "problem": "vdw_3_4", "n": 18, "assumptions": [-1, -2, -3]
        })
        self.assertEqual(r_unsat["cadical195"], "UNSAT")
        self.assertEqual(r_unsat["glucose42"], "UNSAT")
        self.assertTrue(r_unsat["dual_solver_agree"])

    def test_ramsey_r34_sat_and_cube_unsat(self) -> None:
        r_sat = mod.solve_sat_cube_shard_core({
            "shard_id": "test-r34-8", "problem": "ramsey_r34", "n": 8, "assumptions": []
        })
        self.assertEqual(r_sat["cadical195"], "SAT")
        self.assertTrue(r_sat["dual_solver_agree"])
        self.assertTrue(r_sat["witness_verified"])

        r_unsat = mod.solve_sat_cube_shard_core({
            "shard_id": "test-r34-9-c0", "problem": "ramsey_r34", "n": 9, "assumptions": [1, 2, 3]
        })
        self.assertEqual(r_unsat["cadical195"], "UNSAT")
        self.assertEqual(r_unsat["glucose42"], "UNSAT")
        self.assertTrue(r_unsat["dual_solver_agree"])

    def test_erdos_straus_ce_shard_zero_ce(self) -> None:
        res = mod.run_erdos_straus_ce_shard_core({"shard_id": "test-es", "lo": 25, "hi": 2000})
        self.assertGreater(res["primes_checked"], 0)
        self.assertEqual(res["primes_checked"], res["verified_ok"])
        self.assertEqual(res["counterexamples_found"], 0)

    def test_colab_ramsey_n40_single_vertex(self) -> None:
        res = mod.run_colab_ramsey_n40_shard_core({
            "shard_id": "test-ramsey-v0", "vertices": [0], "time_limit_sec": 5.0
        })
        self.assertEqual(res["vertices_tested"], 1)
        self.assertTrue(res["all_optimal"])
        self.assertTrue(res["all_pysat_unsat_for_zero"])
        self.assertGreaterEqual(res["global_min_exact_i10"], 1)

    def test_colab_shannon_c7_5_audit_and_swap(self) -> None:
        s0 = mod.build_p4_manifold_state(0)
        p4 = [v for v in s0 if v not in mod.CORE_357]
        res = mod.run_colab_shannon_c7_5_shard_core({
            "shard_id": "test-shannon-s0",
            "audit_masks": [0, 1],
            "verify_core_357": False,
            "swap_cases": [{"state_mask": 0, "r_vertices": [p4[0], p4[2]]}],
            "time_limit_sec": 5.0,
        })
        self.assertEqual(res["states_audited"], 2)
        self.assertEqual(res["swap_cases_checked"], 1)
        self.assertTrue(res["all_dual_solver_agree"])

    def test_budget_guard_free_tier_and_zero_dollar_symbol(self) -> None:
        guard = FreeTierBudgetGuard(monthly_pool_usd=30.0, safe_cap_usd=28.5, daily_alarm_usd=0.50)
        dec_ok = guard.reserve("pilot", 1_000_000)
        self.assertTrue(dec_ok.admitted)
        dec_block = guard.reserve("huge", 600_000_000)
        self.assertFalse(dec_block.admitted)
        self.assertEqual(dec_block.reason, "BLOCKED_DAILY_ALARM_EXCEEDED")
        rep = guard.report()
        self.assertEqual(rep["net_billed_usd"], 0.0)
        self.assertNotIn(chr(36), json.dumps(rep))
        src = (ROOT / "strat_502705fe69_modal_deploy_sat_colab.py").read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)


if __name__ == "__main__":
    unittest.main()
