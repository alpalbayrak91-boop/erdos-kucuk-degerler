# SPDX-License-Identifier: MIT
"""Unit tests for STRAT-771F8478E7 (EYLEM-183436) 3-Vertex CP-SAT 60s Closure &
6-Branch Channelled Exact E(T) Decomposition + e(T)=0 Dual-SAT/CP-SAT Verifier.

Compatible with both `python3` and `python3 -O` (zero raw `assert` statements).
"""
from __future__ import annotations

import ast
import pathlib
import sys
import unittest

THIS_DIR = pathlib.Path(__file__).resolve().parent
MODAL_ROOT = THIS_DIR.parent
if str(MODAL_ROOT) not in sys.path:
    sys.path.insert(0, str(MODAL_ROOT))

import strat_771f8478e7_eylem183436_3vertex_60s_modal as mod  # noqa: E402
from budget_guard import FreeTierBudgetGuard, NANO_USD_PER_USD  # noqa: E402

try:
    import ortools  # type: ignore  # noqa: F401
    HAS_ORTOOLS = True
except ImportError:
    HAS_ORTOOLS = False

try:
    import pysat  # type: ignore  # noqa: F401
    HAS_PYSAT = True
except ImportError:
    HAS_PYSAT = False


def _make_cycle_graph(n: int) -> list[int]:
    masks = [0] * n
    for i in range(n):
        j = (i + 1) % n
        masks[i] |= 1 << j
        masks[j] |= 1 << i
    return masks


class TestStrat771f8478e7Eylem183436(unittest.TestCase):
    def test_kural3_zero_ascii36_and_zero_ast_assert_and_zero_host_path(self) -> None:
        mod_path = MODAL_ROOT / "strat_771f8478e7_eylem183436_3vertex_60s_modal.py"
        test_path = pathlib.Path(__file__).resolve()
        for fp in (mod_path, test_path):
            src = fp.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, f"ASCII 36 found in {fp.name}")
            self.assertNotIn("/" + "home/" + "alp", src, f"Hardcoded host path in {fp.name}")
            tree = ast.parse(src, filename=fp.name)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"Raw assert found in {fp.name}")

    def test_cycle_c11_exact_verifier_and_negative_triangle_detection(self) -> None:
        c11 = _make_cycle_graph(11)
        ver = mod.verify_ramsey_graph_exact(c11, indep_k=4)
        self.assertTrue(ver["ok"])
        self.assertEqual(ver["n"], 11)
        self.assertEqual(ver["edges"], 11)
        self.assertEqual(ver["triangles"], 0)
        self.assertEqual(ver["min_deg"], 2)
        self.assertEqual(ver["max_deg"], 2)
        # Number of 4-independent sets in C_11 is (11 / 4) * C(11 - 4 - 1, 4 - 1) = (11/4)*20 = 55
        self.assertEqual(ver["exact_Ik"], 55)

        # Negative mutation 1: inject triangle (0,1,2)
        tri_mut = list(c11)
        tri_mut[0] |= 1 << 2
        tri_mut[2] |= 1 << 0
        ver_tri = mod.verify_ramsey_graph_exact(tri_mut, indep_k=4)
        self.assertGreater(ver_tri["triangles"], 0)

        # Negative mutation 2: break symmetry
        asym_mut = list(c11)
        asym_mut[0] |= 1 << 5
        ver_asym = mod.verify_ramsey_graph_exact(asym_mut, indep_k=4)
        self.assertFalse(ver_asym["ok"])

    def test_sanitize_host_paths_replaces_home_and_projects(self) -> None:
        sample = {
            "a": str(pathlib.Path.home() / ".modal.toml"),
            "b": [str(mod.PROJECTS_DIR / "erdos-kucuk-degerler" / "x.json")],
        }
        cleaned = mod.sanitize_host_paths(sample)
        self.assertEqual(cleaned["a"], "~/.modal.toml")
        self.assertEqual(cleaned["b"][0], "<PROJECTS_ROOT>/erdos-kucuk-degerler/x.json")

    def test_free_tier_budget_guard_reservation_and_daily_cap(self) -> None:
        guard = FreeTierBudgetGuard(
            monthly_pool_usd=30.0,
            safe_cap_usd=28.5,
            daily_alarm_usd=0.50,
            spent_nano_usd=7_330_000_000,
            daily_spent_nano_usd=127_100_000,
        )
        est = (
            guard.estimate_shard_nano_usd(2.0, 1.0, 12.0)
            + guard.estimate_shard_nano_usd(4.0, 2.0, 65.0) * 32
            + guard.estimate_shard_nano_usd(4.0, 2.0, 90.0) * 3
        )
        dec = guard.reserve("STRAT-771F8478E7", est)
        self.assertTrue(dec.admitted)
        self.assertEqual(dec.reason, "ADMITTED_FREE_TIER")
        self.assertLess(est / NANO_USD_PER_USD, 0.20)
        guard.commit("STRAT-771F8478E7", est, est // 2)
        rep = guard.report()
        self.assertEqual(rep["net_billed_usd"], 0.0)
        self.assertTrue(rep["hard_limit_enforced"])

        # Negative check: exceeding daily 0.50 USD alarm is blocked fail-closed
        dec_bad = guard.reserve("OVER_DAILY", 500_000_000)
        self.assertFalse(dec_bad.admitted)
        self.assertEqual(dec_bad.reason, "BLOCKED_DAILY_ALARM_EXCEEDED")

    def test_v25_seed_loading_and_16_triple_determinism_when_present(self) -> None:
        if not mod.V25_RAMSEY_PATH.is_file():
            return
        seeds = mod.load_ramsey_v25_seeds()
        triples = mod.build_eylem183436_16_triples(seeds["deg9_masks"])
        self.assertEqual(len(triples), 16)
        self.assertEqual(triples, mod.EXPECTED_V5_16_TRIPLES)
        for t in triples:
            _, m37, _, _ = mod.extract_induced_complement_triple(seeds["deg9_masks"], t)
            self.assertEqual(len(mod.enumerate_indep_sets_bitmask(m37, 10)), 0)

    @unittest.skipUnless(HAS_ORTOOLS and HAS_PYSAT, "Requires ortools and python-sat")
    def test_monolithic_vs_6branch_exact_equivalence_on_synthetic_c11(self) -> None:
        c11 = _make_cycle_graph(11)
        payload = {
            "shard_id": 0,
            "graph_label": "c11_synthetic_k4_deg3",
            "adj_masks": c11,
            "triple": [0, 3, 7],
            "max_deg_cap": 3,
            "indep_k": 4,
            "time_limit_sec": 10.0,
            "branch_opt_sec": 5.0,
            "branch_refute_sec": 3.0,
            "e0_cpsat_sec": 5.0,
            "e0_target_max_ik": 10,
            "run_e0_checks": True,
            "num_workers": 2,
        }
        mono = mod.solve_monolithic_3vertex_60s_core(payload)
        decomp = mod.solve_decomposed_6branch_plus_e0_core(payload)
        self.assertEqual(mono["cpsat_status"], "OPTIMAL")
        self.assertEqual(decomp["composite_status"], "OPTIMAL")
        self.assertEqual(
            mono["exact_min_i10_deg_le_9"], decomp["composite_min_ub"]
        )
        self.assertEqual(
            mono["cpsat_lower_bound"], decomp["composite_certified_lb"]
        )
        self.assertIsNotNone(mono["witness_verification"])
        self.assertIsNotNone(decomp["best_witness_verification"])
        self.assertEqual(mono["witness_verification"]["triangles"], 0)
        self.assertEqual(decomp["best_witness_verification"]["triangles"], 0)
        self.assertLessEqual(mono["witness_verification"]["max_deg"], 3)
        self.assertLessEqual(decomp["best_witness_verification"]["max_deg"], 3)
        e0_ds = decomp["branch_7_e0_zero_ik_dualsat"]
        self.assertTrue(e0_ds["engines_agree"])


if __name__ == "__main__":
    unittest.main()
