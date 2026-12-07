#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Strict (-O -W error) unit tests for KONU-12 Dalga-11 (ultra-2, COI=0):
Exact K_E(2m, 5) Helical Excess OGF & Unified Closed Form, Fibonacci Cube Gamma_n
Jacobi Sweep & Bipartite 2-Torsion Audit, McAfee Shill & VCG Residual-Concavity
Sybil Dichotomy, and Directed Temporal Exploration (arXiv:2609.34339v2).
"""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import konu12_ultra2_helical_ogf_fibcube_sybil_temporal_suite as suite  # noqa: E402


class TestKonu12Dalga11Suite(unittest.TestCase):
    def test_ke_and_mob_w5_unified_closed_forms_ogf_and_covering(self) -> None:
        for m in (2, 3):
            self.assertEqual(
                suite.exact_c2_surface_w5("Mob", 2 * m, m + 1),
                suite.c2_mob_even_w5_closed(m),
            )
            self.assertEqual(
                suite.exact_c2_surface_w5("KE", 2 * m, m + 1),
                suite.c2_ke_even_w5_unified_closed(m),
            )
        self.assertEqual(
            suite.exact_c2_surface_w5("Mob", 3, 3),
            suite.CERTIFIED_MOB_ODD_W5_M1_TO_6[0],
        )
        self.assertEqual(
            suite.exact_c2_surface_w5("KE", 3, 3),
            suite.CERTIFIED_KE_ODD_W5_M1_TO_6[0],
        )

        cov = suite.verify_covering_commutation_ke_w5_vs_w15(4)
        self.assertEqual(cov["mismatches"], 0)
        self.assertEqual(cov["percolating"], 232)

        self.assertEqual(
            [suite.c2_mob_even_w5_closed(m) for m in range(2, 12)],
            suite.CERTIFIED_MOB_EVEN_W5_M2_TO_11,
        )
        self.assertEqual(
            [suite.c2_ke_even_w5_unified_closed(m) for m in range(2, 14)],
            suite.CERTIFIED_KE_EVEN_W5_M2_TO_13,
        )
        self.assertEqual(
            [suite.ke_even_w5_unified_reduced(m) for m in range(2, 14)],
            suite.CERTIFIED_KE_REDUCED_M2_TO_13,
        )
        self.assertEqual(
            [suite.helical_delta_closed(m) for m in range(2, 14)],
            suite.CERTIFIED_HELICAL_DELTA_M2_TO_13,
        )

        d_ogf = suite.helical_delta_ogf_terms(18)
        u_ogf = suite.ke_even_w5_reduced_ogf_terms(18)
        for k in range(18):
            m = k + 2
            self.assertEqual(d_ogf[k], suite.helical_delta_closed(m))
            self.assertEqual(u_ogf[k], suite.ke_even_w5_unified_reduced(m))
            self.assertEqual(
                suite.ke_even_w5_prehelical_reduced(m) - d_ogf[k],
                u_ogf[k],
            )

    def test_audit1_fibonacci_cube_jacobi_bug_and_torsion_laws(self) -> None:
        res = suite.audit_fib_cube_episode_26040()
        bug = res["gamma6_buggy_100rot"]
        ok = res["gamma6_converged"]
        q4 = res["q4_converged"]
        assert isinstance(bug, dict) and isinstance(ok, dict) and isinstance(q4, dict)

        self.assertGreater(float(bug["off_frob"]), 1.5)
        self.assertEqual(bug["n_dist"], 21)
        self.assertAlmostEqual(float(bug["p_max"]), 0.320417, places=5)
        self.assertAlmostEqual(float(bug["tvd"]), 0.091420, places=5)

        self.assertLess(float(ok["off_frob"]), 1e-11)
        self.assertEqual(ok["rotations"], 751)
        self.assertEqual(ok["n_dist"], 19)
        self.assertAlmostEqual(float(ok["p_max"]), 0.283704, places=5)
        self.assertAlmostEqual(float(ok["tvd"]), 0.131347, places=5)

        self.assertEqual(q4["n_dist"], 5)
        self.assertAlmostEqual(float(q4["p_max"]), 0.999937, places=5)
        self.assertAlmostEqual(float(q4["tvd"]), 0.421875, places=6)

        self.assertEqual(
            [suite.fib_cube_real_nullity_closed(n) for n in range(1, 16)],
            suite.CERTIFIED_FIBCUBE_REAL_NULLITY_1_TO_15,
        )
        self.assertEqual(
            [suite.fib_cube_distinct_eigs_closed(n) for n in range(1, 16)],
            suite.CERTIFIED_FIBCUBE_DISTINCT_EIGS_1_TO_15,
        )
        gf2_1_to_11 = res["gf2_nullity_1_to_11"]
        self.assertEqual(gf2_1_to_11, suite.CERTIFIED_FIBCUBE_GF2_NULLITY_1_TO_15[:11])
        for idx in range(8):
            self.assertEqual(
                suite.CERTIFIED_FIBCUBE_GF2_NULLITY_1_TO_15[idx],
                suite.CERTIFIED_FIBCUBE_REAL_NULLITY_1_TO_15[idx],
            )
        self.assertEqual(suite.CERTIFIED_FIBCUBE_GF2_NULLITY_1_TO_15[8], 5)
        self.assertEqual(suite.CERTIFIED_FIBCUBE_REAL_NULLITY_1_TO_15[8], 3)
        for nu_f2, nu_r in zip(
            suite.CERTIFIED_FIBCUBE_GF2_NULLITY_1_TO_15,
            suite.CERTIFIED_FIBCUBE_REAL_NULLITY_1_TO_15,
        ):
            self.assertGreaterEqual(nu_f2, nu_r)
            self.assertEqual((nu_f2 - nu_r) % 2, 0)

    def test_audit2_mcafee_riskless_shill_and_vcg_second_difference(self) -> None:
        r100 = suite.audit_mcafee_vcg_episode_26025(100, 20261206)
        r200 = suite.audit_mcafee_vcg_episode_26025(200, 20261206)
        self.assertAlmostEqual(r100["vcg_mean_bb"], -23.4759, places=3)
        self.assertAlmostEqual(r100["mcafee_mean_bb"], 58.4607, places=3)
        self.assertEqual(r100["vcg_max_grid_sybil"], 0.0)
        self.assertAlmostEqual(r100["mcafee_grid_rate"], 0.49, places=6)
        self.assertAlmostEqual(r100["mcafee_grid_mean_gain"], 7.1133, places=3)
        self.assertAlmostEqual(r100["mcafee_exact_rate"], 0.60, places=6)
        self.assertAlmostEqual(r100["mcafee_exact_mean_gain"], 10.1835, places=3)
        self.assertEqual(r100["shill_wins"], 0.0)

        self.assertAlmostEqual(r200["vcg_mean_bb"], -24.0588, places=3)
        self.assertAlmostEqual(r200["mcafee_mean_bb"], 55.4828, places=3)
        self.assertAlmostEqual(r200["mcafee_exact_rate"], 0.58, places=6)
        self.assertAlmostEqual(r200["mcafee_exact_mean_gain"], 10.0108, places=3)
        self.assertEqual(r200["shill_wins"], 0.0)

        conc = suite.vcg_two_unit_sybil_analysis(v1=10, v2=100, w0=0, w1=45, w2=75)
        self.assertEqual(conc["sybil_gain"], conc["second_diff"])
        self.assertEqual(conc["sybil_gain"], -15)

        nonconc = suite.vcg_two_unit_sybil_analysis(v1=60, v2=80, w0=0, w1=10, w2=70)
        self.assertEqual(nonconc["pay_truth_2"], 70)
        self.assertEqual(nonconc["pay_sybil_total"], 20)
        self.assertEqual(nonconc["sybil_gain"], 50)
        self.assertEqual(nonconc["sybil_gain"], nonconc["second_diff"])

    def test_audit3_temporal_exploration_trap_and_tournaments(self) -> None:
        for n in (6, 8, 10, 12, 14):
            self.assertEqual(suite.episode_26050_adversarial_cycles_time(n), 3 * (n // 2 - 1))

        for d, m_sp, expected_n, expected_t in ((2, 3, 13, 26), (2, 4, 14, 29), (2, 5, 15, 32)):
            n_tot, edges, formula_t = suite.build_deg3_quadratic_trap(d, m_sp)
            self.assertEqual(n_tot, expected_n)
            self.assertEqual(formula_t, expected_t)
            self.assertTrue(suite.is_strongly_connected(n_tot, edges))
            self.assertLessEqual(suite.max_undirected_degree(n_tot, edges), 3)
            bfs_t = suite.min_temporal_exploration_time(
                n_tot, lambda _step, e=edges: e, start_vertex=0, max_steps=expected_t + 3
            )
            self.assertEqual(bfs_t, expected_t)

        ta = suite.audit_tournaments_and_blowup()
        self.assertEqual(ta["n3_pairs_unexplorable_at_2"], 2)
        self.assertEqual(ta["n3_triples_unexplorable_at_3"], 0)
        self.assertEqual(ta["blowup_opt_n3_6_9"], {3: 3, 6: 7, 9: 11})

    def test_artifact_hygiene_and_24_lean_theorems(self) -> None:
        paths = [
            REPO_ROOT / "formal" / "Konu12HelicalOgfFibCubeSybilTemporal.lean",
            REPO_ROOT / "tools" / "konu12_ultra2_helical_ogf_fibcube_sybil_temporal_suite.py",
            REPO_ROOT / "tests" / "test_konu12_ultra2_helical_ogf_fibcube_sybil_temporal_suite.py",
        ]
        lean_src = paths[0].read_text(encoding="utf-8")
        self.assertEqual(lean_src.count("\ntheorem "), 24)
        for bad_kw in ("sorry", "decide", "Classical", "axiom "):
            self.assertNotIn(bad_kw, lean_src)
        for p in paths:
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"ASCII-36 found in {p.name}")
            self.assertNotIn("/" + "home/", txt, f"Host path found in {p.name}")


if __name__ == "__main__":
    unittest.main()
