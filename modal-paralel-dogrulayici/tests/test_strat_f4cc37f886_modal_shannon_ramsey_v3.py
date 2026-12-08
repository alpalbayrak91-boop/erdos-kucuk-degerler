# SPDX-License-Identifier: MIT
"""Unit tests for strat_f4cc37f886_modal_shannon_ramsey_v3.py."""
from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest

MOD_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(MOD_DIR) not in sys.path:
    sys.path.insert(0, str(MOD_DIR))

import strat_f4cc37f886_modal_shannon_ramsey_v3 as mod  # noqa: E402


class TestStratF4CC37F886ModalV3(unittest.TestCase):
    def test_modal_preflight_fail_closed_no_token(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            res = mod.dispatch_modal_or_preflight(
                mode="modal",
                region="us-east",
                home_dir=tmp,
                environ={},
            )
            self.assertEqual(res["status"], "ALP_GEREKLI")
            self.assertEqual(res["actual_modal_spent_usd"], 0.0)
            self.assertEqual(res["net_billed_usd"], 0.0)
            self.assertIn("KOK_NEDEN:", res["root_cause_one_line"])
            self.assertNotIn(chr(36), json.dumps(res))

    def test_budget_and_pilot_caps(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            res_wall = mod.dispatch_modal_or_preflight(
                mode="modal",
                pilot_wall_sec=301.0,
                home_dir=tmp,
                environ={},
            )
            self.assertEqual(res_wall["status"], "BLOCKED_BUDGET_OR_PILOT_CAP")
            res_cap = mod.dispatch_modal_or_preflight(
                mode="modal",
                spent_nano_usd=28_500_000_000,
                pilot_wall_sec=60.0,
                home_dir=tmp,
                environ={},
            )
            self.assertEqual(res_cap["status"], "BLOCKED_BUDGET_OR_PILOT_CAP")
            with self.assertRaises(ValueError):
                mod.dispatch_modal_or_preflight(mode="modal", region="invalid-region", home_dir=tmp, environ={})

    def test_shannon_p4_manifold_state_builder_and_sat_shard(self) -> None:
        s121 = mod.build_p4_manifold_state(121)
        self.assertEqual(len(s121), 367)
        self.assertEqual(len(set(s121)), 367)
        for i in range(len(s121)):
            for j in range(i + 1, len(s121)):
                self.assertFalse(mod.c7_5_adjacent(s121[i], s121[j]))
        out = mod.run_shannon_p4_manifold_sat_shard({
            "shard_id": 1,
            "cases": [{"state_mask": 0, "r_vertices": [10217, 12604, 14733, 15685]}],
        })
        self.assertEqual(out["checked_count"], 1)
        self.assertEqual(out["witnesses_found"], 0)
        det = out["details"][0]
        self.assertEqual(det["freed_count"], 5)
        if det["cpsat_status"] != "SKIPPED":
            self.assertEqual(det["cpsat_exact_alpha"], 3)
        if det["pysat_cadical195"] != "SKIPPED":
            self.assertEqual(det["pysat_cadical195"], "UNSAT")

    def test_ramsey_n40_vertex_rewire_shard(self) -> None:
        out = mod.run_ramsey_n40_vertex_rewire_sat_shard({
            "shard_id": 2,
            "vertices": [0],
            "time_limit_sec": 5.0,
        })
        self.assertEqual(out["vertices_tested"], 1)
        det = out["details"][0]
        self.assertEqual(det["v_del"], 0)
        self.assertEqual(det["i10_in_V_minus_v"], 19)
        self.assertEqual(det["pysat_cadical195_I10_eq_0"], "UNSAT")
        if det["cpsat_status"] != "SKIPPED":
            self.assertEqual(det["cpsat_status"], "OPTIMAL")
            self.assertEqual(det["exact_min_i10"], 21)

    def test_currency_kural3_no_dollar_sign(self) -> None:
        src = (MOD_DIR / "strat_f4cc37f886_modal_shannon_ramsey_v3.py").read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)


if __name__ == "__main__":
    unittest.main()
