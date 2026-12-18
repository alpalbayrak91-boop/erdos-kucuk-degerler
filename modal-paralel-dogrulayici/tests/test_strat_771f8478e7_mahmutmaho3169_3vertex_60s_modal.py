# SPDX-License-Identifier: MIT
"""Unit tests for STRAT-771F8478E7 (EYLEM-183436) 3-Vertex 60s CP-SAT & 7-Topology
Bitset-Neighborhood Closure module (positive + negative mutation tests, zero ast.Assert,
zero ASCII-36).
"""
from __future__ import annotations

import pathlib
import sys
import unittest

THIS_DIR = pathlib.Path(__file__).resolve().parent
PARENT_DIR = THIS_DIR.parent
if str(PARENT_DIR) not in sys.path:
    sys.path.insert(0, str(PARENT_DIR))

from budget_guard import FreeTierBudgetGuard, NANO_USD_PER_USD  # noqa: E402
import strat_771f8478e7_mahmutmaho3169_3vertex_60s_modal as mod  # noqa: E402


def _build_toy_c5_plus_isolated_12() -> list[int]:
    """12-vertex triangle-free graph: two disjoint C_5 cycles + 2 isolated vertices."""
    masks = [0] * 12
    for base in (0, 5):
        for i in range(5):
            u = base + i
            v = base + ((i + 1) % 5)
            masks[u] |= 1 << v
            masks[v] |= 1 << u
    return masks


class TestStrat771f8478e7Modal3Vertex60s(unittest.TestCase):
    def test_zero_currency_symbol_in_sources(self) -> None:
        mod_file = PARENT_DIR / "strat_771f8478e7_mahmutmaho3169_3vertex_60s_modal.py"
        self.assertNotIn(chr(36), mod_file.read_text(encoding="utf-8"))
        self.assertNotIn(chr(36), pathlib.Path(__file__).read_text(encoding="utf-8"))

    def test_budget_guard_admits_and_blocks_daily_alarm(self) -> None:
        guard = FreeTierBudgetGuard(
            monthly_pool_usd=30.0,
            safe_cap_usd=28.5,
            daily_alarm_usd=0.50,
            spent_nano_usd=5 * NANO_USD_PER_USD,
            daily_spent_nano_usd=0,
        )
        est_ok = guard.estimate_shard_nano_usd(4.0, 2.0, 65.0) * 16
        dec_ok = guard.reserve("STRAT-771F8478E7", est_ok)
        self.assertTrue(dec_ok.admitted)
        guard.rollback("STRAT-771F8478E7", est_ok, reason="TEST_CLEANUP")

        dec_block = guard.reserve("OVER_DAILY", int(0.60 * NANO_USD_PER_USD))
        self.assertFalse(dec_block.admitted)
        self.assertEqual(dec_block.reason, "BLOCKED_DAILY_ALARM_EXCEEDED")

    def test_verify_ramsey_graph_exact_positive_and_negative_mutations(self) -> None:
        masks = _build_toy_c5_plus_isolated_12()
        ver = mod.verify_ramsey_graph_exact(masks)
        self.assertTrue(ver["ok"])
        self.assertEqual(ver["triangles"], 0)
        self.assertEqual(ver["edges"], 10)

        # Negative mutation 1: inject a triangle (0-1-2)
        tri_masks = list(masks)
        tri_masks[0] |= 1 << 2
        tri_masks[2] |= 1 << 0
        ver_tri = mod.verify_ramsey_graph_exact(tri_masks)
        self.assertGreater(ver_tri["triangles"], 0)
        self.assertFalse(ver_tri["is_ramsey_r3_10_witness"])

        # Negative mutation 2: break adjacency symmetry
        asym_masks = list(masks)
        asym_masks[0] |= 1 << 11
        ver_asym = mod.verify_ramsey_graph_exact(asym_masks)
        self.assertFalse(ver_asym["ok"])

    def test_v5_exact_and_7branch_solver_agree_on_toy_graph(self) -> None:
        try:
            import ortools  # noqa: F401
            import pysat  # noqa: F401
            import scipy  # noqa: F401
        except ImportError:
            self.skipTest("Solver libraries only required inside Modal container")
        masks = _build_toy_c5_plus_isolated_12()
        p_a = {
            "triple_rank": 0,
            "triple": [9, 10, 11],
            "adj_masks": masks,
            "max_deg_cap": 3,
            "time_limit_sec": 5.0,
            "num_workers": 2,
        }
        ra = mod.solve_ramsey_3vertex_v5_exact_60s_core(p_a)
        self.assertEqual(ra["cpsat_status"], "OPTIMAL")
        self.assertEqual(ra["exact_min_i10_deg_le_9"], ra["cpsat_lower_bound"])

        p_b = {
            "triple_rank": 0,
            "triple": [9, 10, 11],
            "adj_masks": masks,
            "max_deg_cap": 3,
            "refute_threshold": 1,
        }
        rb = mod.solve_ramsey_3vertex_7branch_exact_core(p_b)
        self.assertEqual(ra["exact_min_i10_deg_le_9"], rb["exact_opt_e_ge_1"])


if __name__ == "__main__":
    unittest.main()
