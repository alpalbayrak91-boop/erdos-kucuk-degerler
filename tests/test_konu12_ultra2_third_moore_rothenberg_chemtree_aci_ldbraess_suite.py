# SPDX-License-Identifier: MIT
"""Unit tests for KONU-12 Dalga-24 (ultra-2) verification suite."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

_REPO_ROOT = Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from tools.konu12_ultra2_third_moore_rothenberg_chemtree_aci_ldbraess_suite import (
    LD_BRAESS_TREES_3_TO_14,
    LD_IMMUNE_TREES_3_TO_14,
    LD_INVARIANT_TREES_3_TO_14,
    LD_PLUS_CHORDS_3_TO_14,
    ROTH_3STEP_1_TO_30,
    ROTH_ALL_1_TO_30,
    USGS_EMPIRICAL_BENCHMARKS,
    WITNESS_ROWS_DALGA24,
    W_MIN_EXACT_3_TO_26,
    build_spherical_tree_edges,
    build_subcubic_n36_counterexample,
    count_rothenberg_scales_fast,
    eval_serial_union_wiener_diam_girth_defect,
    is_rothenberg_strictly_proper,
    locating_domination_number,
    min_log_concavity_ratio,
    quadratic_second_moore_wall,
    run_unclamped_aci,
    third_moore_wall_double_wiener_bound,
    tree_indep_poly_from_edges,
)


class TestKonu12Dalga24Suite(unittest.TestCase):
    def test_01_complete_wiener_closure_n16_to_n26_witnesses(self) -> None:
        for n, row in WITNESS_ROWS_DALGA24.items():
            w, diam, girth, defect = eval_serial_union_wiener_diam_girth_defect(row)
            self.assertEqual(w, W_MIN_EXACT_3_TO_26[n])
            self.assertEqual(diam, 3)
            if n >= 19:
                self.assertEqual(girth, 5)
                self.assertEqual(defect, 0)
                self.assertEqual(w, quadratic_second_moore_wall(n))
            else:
                self.assertLessEqual(girth, 4)
                self.assertGreaterEqual(defect, 4)

    def test_02_pre_robertson_anomalies_n16_n17_n18(self) -> None:
        self.assertEqual(W_MIN_EXACT_3_TO_26[16], 216)
        self.assertEqual(W_MIN_EXACT_3_TO_26[17] - quadratic_second_moore_wall(17), 6)
        self.assertEqual(W_MIN_EXACT_3_TO_26[18] - quadratic_second_moore_wall(18), 2)
        for n in range(19, 25):
            d2 = W_MIN_EXACT_3_TO_26[n + 2] - 2 * W_MIN_EXACT_3_TO_26[n + 1] + W_MIN_EXACT_3_TO_26[n]
            self.assertEqual(d2, 3)

    def test_03_third_moore_wall_dominance_from_n53(self) -> None:
        self.assertLessEqual(third_moore_wall_double_wiener_bound(52), 3 * 52 * 52 - 23 * 52 + 16)
        for n in range(53, 80):
            self.assertGreater(
                third_moore_wall_double_wiener_bound(n),
                3 * n * n - 23 * n + 16,
            )

    def test_04_rothenberg_exact_counts_and_n10_extinction(self) -> None:
        for n in range(1, 18):
            ca, c3 = count_rothenberg_scales_fast(n)
            self.assertEqual(ca, ROTH_ALL_1_TO_30[n - 1])
            self.assertEqual(c3, ROTH_3STEP_1_TO_30[n - 1])
        self.assertEqual(ROTH_3STEP_1_TO_30[8], 3)
        self.assertEqual(ROTH_3STEP_1_TO_30[9], 0)
        self.assertEqual(ROTH_3STEP_1_TO_30[10], 5)
        self.assertTrue(is_rothenberg_strictly_proper((2, 2, 3, 2, 3)))
        self.assertFalse(is_rothenberg_strictly_proper((2, 2, 1, 2, 2, 2, 1)))

    def test_05_rothenberg_period6_monotonicity_drop_cascade(self) -> None:
        drops = [n for n in range(1, 30) if ROTH_ALL_1_TO_30[n] < ROTH_ALL_1_TO_30[n - 1]]
        # 1-indexed n -> n+1 drops occur strictly at n in {15, 21, 27} == 3 (mod 6)
        self.assertEqual(drops, [15, 21, 27])
        self.assertEqual(ROTH_ALL_1_TO_30[14] - ROTH_ALL_1_TO_30[15], 2)
        self.assertEqual(ROTH_ALL_1_TO_30[20] - ROTH_ALL_1_TO_30[21], 6)
        self.assertEqual(ROTH_ALL_1_TO_30[26] - ROTH_ALL_1_TO_30[27], 26)

    def test_06_subcubic_n36_counterexample_refutes_log_concavity(self) -> None:
        n, edges = build_subcubic_n36_counterexample()
        self.assertEqual(n, 36)
        self.assertEqual(len(edges), 35)
        mdeg, poly = tree_indep_poly_from_edges(n, edges)
        self.assertEqual(mdeg, 3)
        ratio, k = min_log_concavity_ratio(poly)
        self.assertEqual(k, 18)
        self.assertEqual((poly[17], poly[18], poly[19]), (8431, 89, 1))
        self.assertLess(ratio, 1.0)

    def test_07_subcubic_and_chemical_infinite_gated_family_decay(self) -> None:
        n40, e40 = build_spherical_tree_edges((3, 2, 1, 2, 1))
        d40, p40 = tree_indep_poly_from_edges(n40, e40)
        r40, _ = min_log_concavity_ratio(p40)
        self.assertEqual((n40, d40), (40, 3))
        self.assertAlmostEqual(r40, (111 * 111) / 20170.0, places=9)

        n88, e88 = build_spherical_tree_edges((3, 2, 1, 2, 1, 2, 1))
        d88, p88 = tree_indep_poly_from_edges(n88, e88)
        r88, _ = min_log_concavity_ratio(p88)
        self.assertEqual((n88, d88), (88, 3))
        self.assertLess(r88, 0.02)

        nc40, ec40 = build_spherical_tree_edges((3, 3, 1, 1, 1))
        dc40, pc40 = tree_indep_poly_from_edges(nc40, ec40)
        rc40, _ = min_log_concavity_ratio(pc40)
        self.assertEqual((nc40, dc40), (40, 4))
        self.assertAlmostEqual(rc40, (108 * 108) / 23985.0, places=9)

    def test_08_aci_invariant_box_and_finite_window_drift_bound(self) -> None:
        cal = [0.05 * i for i in range(1, 41)]
        # Adversarial regime jump: 150 small residuals followed by 250 huge shock residuals
        test = [0.1] * 150 + [9.5] * 250 + [0.2] * 150
        alpha, gamma = 0.10, 0.02
        hits, traj = run_unclamped_aci(cal, test, alpha=alpha, gamma=gamma)
        lo_bound = -gamma * (1.0 - alpha) - 1e-12
        hi_bound = 1.0 + gamma * alpha + 1e-12
        for a_val in traj:
            self.assertGreaterEqual(a_val, lo_bound)
            self.assertLessEqual(a_val, hi_bound)
        w = 200
        max_theoretical_drift = (1.0 + gamma) / (gamma * w) + 1e-12
        for start in range(len(hits) - w + 1):
            win_err = 1.0 - (sum(hits[start : start + w]) / w)
            self.assertLessEqual(abs(win_err - alpha), max_theoretical_drift)

    def test_09_usgs_comcat_empirical_doublet_benchmarks(self) -> None:
        rc = USGS_EMPIRICAL_BENCHMARKS["ridgecrest_2019"]
        self.assertGreater(rc.aci002_worst_window_cov - rc.static_worst_window_cov, 0.18)
        self.assertAlmostEqual(rc.aci002_overall_cov, 0.90, delta=0.002)
        km = USGS_EMPIRICAL_BENCHMARKS["kahramanmaras_2023"]
        self.assertGreater(km.aci002_worst_window_cov - km.static_worst_window_cov, 0.05)
        self.assertAlmostEqual(km.aci002_overall_cov, 0.90, delta=0.004)

    def test_10_ld_single_edge_lipschitz_and_p5_braess(self) -> None:
        # Path P_5: 0-1-2-3-4
        adj = [0] * 5
        for i in range(4):
            adj[i] |= 1 << (i + 1)
            adj[i + 1] |= 1 << i
        g0 = locating_domination_number(5, adj)
        self.assertEqual(g0, 2)
        plus = []
        for u in range(5):
            for v in range(u + 2, 5):
                a2 = list(adj)
                a2[u] |= 1 << v
                a2[v] |= 1 << u
                g1 = locating_domination_number(5, a2)
                self.assertLessEqual(abs(g1 - g0), 1)
                if g1 > g0:
                    plus.append((u, v))
        self.assertEqual(plus, [(0, 3), (1, 4)])

    def test_11_ld_path_mod5_phase_law_n5_to_11(self) -> None:
        for pn in range(5, 11):
            adj = [0] * pn
            for i in range(pn - 1):
                adj[i] |= 1 << (i + 1)
                adj[i + 1] |= 1 << i
            g0 = locating_domination_number(pn, adj)
            self.assertEqual(g0, (2 * pn + 4) // 5)
            plus_cnt = 0
            for u in range(pn):
                for v in range(u + 2, pn):
                    a2 = list(adj)
                    a2[u] |= 1 << v
                    a2[v] |= 1 << u
                    if locating_domination_number(pn, a2) > g0:
                        plus_cnt += 1
            expected = 2 * (pn // 5) if pn % 5 == 0 else 0
            self.assertEqual(plus_cnt, expected)

    def test_12_ld_extended_n3_to_14_census_identities(self) -> None:
        a000055 = {
            3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23,
            9: 47, 10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159,
        }
        for n, tot in a000055.items():
            self.assertEqual(LD_BRAESS_TREES_3_TO_14[n] + LD_IMMUNE_TREES_3_TO_14[n], tot)
        self.assertGreater(LD_INVARIANT_TREES_3_TO_14[11], LD_INVARIANT_TREES_3_TO_14[12])
        self.assertLess(LD_INVARIANT_TREES_3_TO_14[13], LD_INVARIANT_TREES_3_TO_14[14])
        self.assertEqual(LD_PLUS_CHORDS_3_TO_14[13], 948)
        self.assertEqual(LD_PLUS_CHORDS_3_TO_14[14], 2533)


if __name__ == "__main__":
    unittest.main()
