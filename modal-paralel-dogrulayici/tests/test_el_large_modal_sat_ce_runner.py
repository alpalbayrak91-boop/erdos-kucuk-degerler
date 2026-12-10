# SPDX-License-Identifier: MIT
"""Unit tests for STRAT-D79560D7B7 el_large_modal_sat_ce_runner.py."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import el_large_modal_sat_ce_runner as runner  # noqa: E402
from budget_guard import FreeTierBudgetGuard  # noqa: E402


class TestElLargeModalSatCeRunner(unittest.TestCase):
    def test_is_nonempty_ap(self) -> None:
        self.assertFalse(runner.is_nonempty_ap([]))
        self.assertTrue(runner.is_nonempty_ap([4]))
        self.assertTrue(runner.is_nonempty_ap([2, 9]))
        self.assertTrue(runner.is_nonempty_ap([1, 3, 5, 7]))
        self.assertFalse(runner.is_nonempty_ap([1, 3, 7]))

    def test_php_and_ramsey_cnf_builders(self) -> None:
        nv_php, cl_php = runner.build_php_cnf(6, 5)
        self.assertEqual(nv_php, 30)
        self.assertEqual(len(cl_php), 6 + 5 * 15)
        nv_r, cl_r = runner.build_ramsey_r33_k6_cnf()
        self.assertEqual(nv_r, 15)
        self.assertEqual(len(cl_r), 40)

    def test_erdos272_gp2_avoider_cnf_n6(self) -> None:
        built = runner.build_erdos272_gp2_avoider_cnf(6, 17)
        self.assertEqual(built["u_elements"], [1, 3, 5])
        self.assertEqual(built["target_size"], 17)
        self.assertGreater(built["num_candidates"], 0)
        self.assertGreater(len(built["conflict_clauses"]), 0)

    def test_ce_shard_core_small_n(self) -> None:
        res = runner.run_el_large_ce_shard_core(
            {"shard_id": "test-n7-8", "n_values": [7, 8], "trials_per_n": 15, "seed": 42}
        )
        self.assertTrue(res["gp2_all_lean_bounds_hold"])
        self.assertEqual(res["el_large_counterexample_count"], 0)
        self.assertGreater(res["d_big_checks"], 0)

    def test_budget_guard_fail_closed_daily_alarm(self) -> None:
        g = FreeTierBudgetGuard(monthly_pool_usd=30.0, safe_cap_usd=28.5, daily_alarm_usd=0.50)
        dec_ok = g.reserve("small", 100_000_000)  # 0.10 USD
        self.assertTrue(dec_ok.admitted)
        dec_block = g.reserve("too_big", 450_000_000)  # +0.45 USD > 0.50 USD daily alarm
        self.assertFalse(dec_block.admitted)
        self.assertEqual(dec_block.reason, "BLOCKED_DAILY_ALARM_EXCEEDED")
        g.rollback("small", 100_000_000)
        rep = g.report()
        self.assertEqual(rep["net_billed_usd"], 0.0)
        self.assertEqual(rep["reserved_nano_usd"], 0)

    def test_default_workloads_shape(self) -> None:
        sat_shards, ce_shards = runner.build_default_workloads()
        self.assertEqual(len(sat_shards), 11)
        self.assertEqual(len(ce_shards), 6)


if __name__ == "__main__":
    unittest.main()
