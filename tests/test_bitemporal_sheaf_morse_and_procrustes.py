"""Unit tests for Sheaf Laplacian O(d) Procrustes measurement (fundamental cycle holonomy +
SO(d) rotation spectrum), Curry-Ghrist-Nanda Discrete Morse Lean-Python sync (14 Lean theorems),
CohomologyObstructionError gating, and MemoryArena N=12 closed-loop simulation & scope.

Package: STRAT-EA96D09EDD
"""

from __future__ import annotations

import math
import unittest

from tools.bitemporal_sheaf_morse_and_arena_audit import (
    CohomologyObstructionError,
    build_memoryarena_closed_loop_scope,
    compile_procedural_capsule,
    run_lean_python_morse_sync_audit,
    run_memoryarena_n12_closed_loop_simulation,
    ParamComplex1D,
    CapsuleNode,
    TransitionEdge,
    mat_from,
)
from tools.sheaf_laplacian_procrustes_eval import run_procrustes_suite


class TestSheafLaplacianProcrustes(unittest.TestCase):
    def test_procrustes_suite_witnesses_and_fundamental_cycles(self) -> None:
        res = run_procrustes_suite(seed=20261202)
        self.assertEqual(res["witness_count"], 15)
        by_name = {w["scenario"]: w for w in res["witnesses"]}

        # Acyclic chains have H^1 = 0, lambda_0 = 0, dim H^0 = d, 0 fundamental cycles
        for d in (2, 8, 32):
            w = by_name[f"acyclic_chain4_d{d}"]
            self.assertEqual(w["num_fundamental_cycles"], 0)
            self.assertEqual(w["dim_h0_num"], d)
            self.assertEqual(w["dim_h1_num"], 0)
            self.assertAlmostEqual(w["lambda_0"], 0.0, places=9)
            self.assertLessEqual(w["max_procrustes_ortho_err"], 1e-12)

        # Twisted 3-cycle (M = -I_d) has lambda_0 = 1.0 and holonomy_defect = 2*sqrt(d)
        for d in (2, 8, 16):
            w = by_name[f"twisted_cycle3_negI_d{d}"]
            self.assertEqual(w["num_fundamental_cycles"], 1)
            self.assertEqual(w["dim_h0_num"], 0)
            self.assertAlmostEqual(w["lambda_0"], 1.0, places=6)
            self.assertAlmostEqual(w["cycle_holonomy_defect_fro"], 2.0 * math.sqrt(d), places=5)

        # Frustrated diamond-with-chord has 2 fundamental cycles; chord twist yields defect = 2*sqrt(4) = 4.0
        dm = by_name["frustrated_diamond5_d4"]
        self.assertEqual(dm["num_fundamental_cycles"], 2)
        self.assertEqual(dm["dim_h0_num"], 0)
        self.assertEqual(dm["dim_h1_num"], 4)
        self.assertGreater(dm["lambda_0"], 0.7)
        self.assertAlmostEqual(dm["cycle_holonomy_defect_fro"], 4.0, places=5)

        # Noise sweep monotonically increases holonomy defect and lambda_0
        s0 = by_name["noisy_ring6_d16_sigma0p0"]
        s1 = by_name["noisy_ring6_d16_sigma0p05"]
        s2 = by_name["noisy_ring6_d16_sigma0p25"]
        self.assertLess(s0["cycle_holonomy_defect_fro"], s1["cycle_holonomy_defect_fro"])
        self.assertLess(s1["cycle_holonomy_defect_fro"], s2["cycle_holonomy_defect_fro"])
        self.assertLess(s0["lambda_0"], s1["lambda_0"])
        self.assertLess(s1["lambda_0"], s2["lambda_0"])

        # Continuous SO(d) holonomy sweep matches exact analytical lambda_0 = 2*(1 - cos(theta/3))
        for name, theta in (
            ("so2_cycle3_theta_pi4", math.pi / 4.0),
            ("so2_cycle3_theta_pi2", math.pi / 2.0),
            ("so4_cycle3_theta_pi2", math.pi / 2.0),
        ):
            w = by_name[name]
            expected_l0 = 2.0 * (1.0 - math.cos(theta / 3.0))
            self.assertAlmostEqual(w["lambda_0"], expected_l0, places=6)
            self.assertEqual(w["dim_h0_num"], 0)


class TestDiscreteMorseLeanPythonSync(unittest.TestCase):
    def test_sync_audit_and_14_lean_theorems_present(self) -> None:
        audit = run_lean_python_morse_sync_audit()
        self.assertTrue(audit["all_sync_checks_passed"])
        sync = audit["lean_theorem_sync"]
        self.assertEqual(sync["expected_count"], 14)
        self.assertTrue(sync["declared_match"])
        self.assertTrue(sync["print_axioms_match"])
        self.assertEqual(sync["missing_declarations"], [])
        self.assertEqual(sync["missing_print_axioms"], [])

        by_case = {c["case"]: c for c in audit["cases"]}
        self.assertTrue(by_case["chain3Sheaf"]["provenance_lossless"])
        self.assertFalse(by_case["chain3Sheaf"]["obstruction_caught"])
        self.assertTrue(by_case["untwistedCycle3Sheaf"]["obstruction_caught"])
        self.assertTrue(by_case["twistedCycle3Sheaf"]["obstruction_caught"])
        self.assertEqual(by_case["twistedCycle3Sheaf"]["integral_torsion_order_over_Z"], 2)
        self.assertTrue(by_case["frustrated_diamond5_O2"]["obstruction_caught"])
        self.assertEqual(by_case["frustrated_diamond5_O2"]["dim_h1"], 2)

    def test_explicit_cohomology_obstruction_error_raised(self) -> None:
        uc3 = ParamComplex1D.from_capsule_graph(
            [CapsuleNode("v0", 1), CapsuleNode("v1", 1), CapsuleNode("v2", 1)],
            [
                TransitionEdge("e0", "v0", "v1", 1, mat_from([[1]]), mat_from([[1]])),
                TransitionEdge("e1", "v1", "v2", 1, mat_from([[1]]), mat_from([[1]])),
                TransitionEdge("e2", "v2", "v0", 1, mat_from([[1]]), mat_from([[1]])),
            ],
        )
        with self.assertRaises(CohomologyObstructionError):
            compile_procedural_capsule(uc3, require_h1_zero=True)


class TestMemoryArenaScopeAndSimulation(unittest.TestCase):
    def test_small_sample_scope_and_4arm_closed_loop_sim(self) -> None:
        scope = build_memoryarena_closed_loop_scope()
        self.assertEqual(scope["sample_size_n"], 12)
        self.assertEqual(scope["total_token_budget_cap"], 48000)
        self.assertEqual(scope["paid_api_budget_usd"], 0.0)
        self.assertEqual(scope["retrieval_only_verified_queries"], 100)
        self.assertIn("DOGRULANMAMIS", scope["live_llm_closed_loop_status"])

        sim = run_memoryarena_n12_closed_loop_simulation()
        self.assertEqual(sim["sample_size_n"], 12)
        self.assertIn("DOGRULANMAMIS", sim["live_llm_rollout_status"])
        arms = sim["arms"]
        self.assertEqual(arms["B0_naive_rag"]["sim_tsr_pct"], 0.0)
        self.assertEqual(arms["B0_naive_rag"]["ghost_resurrection_rate_pct"], 100.0)
        self.assertEqual(arms["B1_bitemporal_kg"]["ghost_resurrection_rate_pct"], 0.0)
        self.assertEqual(arms["B1_bitemporal_kg"]["multi_agent_convergence_defect_pct"], 100.0)
        self.assertEqual(arms["B2_agm_bt_crdt"]["multi_agent_convergence_defect_pct"], 0.0)
        self.assertAlmostEqual(arms["B2_agm_bt_crdt"]["sim_tsr_pct"], 66.67, places=2)
        self.assertEqual(arms["B3_full_sheaf_focus"]["sim_tsr_pct"], 100.0)
        self.assertEqual(arms["B3_full_sheaf_focus"]["h1_cycle_recall_pct"], 100.0)
        self.assertTrue(arms["B3_full_sheaf_focus"]["within_48k_budget"])
        self.assertGreater(arms["B3_full_sheaf_focus"]["peak_token_reduction_vs_b0_pct"], 40.0)


if __name__ == "__main__":
    unittest.main()
