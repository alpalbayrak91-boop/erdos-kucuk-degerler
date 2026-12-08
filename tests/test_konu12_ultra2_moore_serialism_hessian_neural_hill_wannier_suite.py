# SPDX-License-Identifier: MIT
"""Unit test suite for KONU-12 Ultra-2 Wave-22 (12 tests, -O and pytest -W error clean)."""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest
import numpy as np

_REPO_ROOT = str(Path(__file__).resolve().parents[1])
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

from tools.konu12_ultra2_moore_serialism_hessian_neural_hill_wannier_suite import (
    D2_ROW_PI0_EXACT,
    MOORE_UNDIR_PI0_EXACT,
    WIENER_MIN_SERIAL_EXACT,
    WITNESS_ROW_N13,
    WITNESS_ROW_N14,
    WITNESS_ROW_N15,
    analytic_cross_token_hessian,
    analytic_first_token_hessian,
    analyze_wannier_glauber_small,
    commutator_operator_on_sym,
    enumerate_1d_and_s1_neural_codes_small,
    enumerate_mncf_truth_tables_n2,
    enumerate_small_serial_rows,
    evaluate_serial_row_graph,
    hill_mncf_exact_egf,
    make_orthogonal_heads,
    mu_hill_closed_forms,
    mu_spike_closed_form,
    svd_traceless_commutant_recover,
    verify_liu_2026_n5_witness,
)


class TestKonu12Ultra2Dalga22Suite(unittest.TestCase):
    def test_01_small_serial_row_census_n3_to_n7(self) -> None:
        for n in range(3, 8):
            res = enumerate_small_serial_rows(n)
            self.assertEqual(res["d2_pi0"], D2_ROW_PI0_EXACT[n])
            if n >= 4:
                self.assertEqual(res["moore_undir"], MOORE_UNDIR_PI0_EXACT[n])
            self.assertEqual(res["w_min"], WIENER_MIN_SERIAL_EXACT[n])

    def test_02_razor_edge_n13_moore_witness(self) -> None:
        info13 = evaluate_serial_row_graph(WITNESS_ROW_N13)
        self.assertEqual(info13["edges"], 25)
        self.assertEqual(info13["diameter"], 2)
        self.assertEqual(info13["wiener"], 131)
        self.assertEqual(info13["pairs_dist_ge_3"], 0)

    def test_03_post_moore_n14_anomaly_and_n15_double_endpoint_saturation(self) -> None:
        info14 = evaluate_serial_row_graph(WITNESS_ROW_N14)
        self.assertEqual(info14["edges"], 27)
        self.assertEqual(info14["diameter"], 3)
        self.assertEqual(info14["wiener"], 157)
        self.assertEqual(info14["pairs_dist_ge_3"], 2)

        info15 = evaluate_serial_row_graph(WITNESS_ROW_N15)
        self.assertEqual(info15["edges"], 29)
        self.assertEqual(info15["diameter"], 3)
        self.assertEqual(info15["wiener"], 184)
        self.assertEqual(info15["wiener"], 15 * 15 - 15 - 26)
        self.assertEqual(info15["pairs_dist_ge_3"], 2 * 15 - 27)

    def test_04_cross_token_two_probe_and_rope_skew_recovery(self) -> None:
        bases_sym, heads_sym = make_orthogonal_heads((2, 3, 3), skew_scores=False, seed=21)
        rng = np.random.default_rng(101)
        probes_2 = []
        for _ in range(2):
            x1 = rng.uniform(-0.7, 0.7, size=8)
            x2 = rng.uniform(-0.7, 0.7, size=8)
            hm = analytic_cross_token_hessian(x1, x2, heads_sym)
            probes_2.append(0.5 * (hm + hm.T))
        rec = svd_traceless_commutant_recover(probes_2, bases_sym)
        self.assertEqual(rec["estimated_heads"], 3)
        self.assertLess(float(rec["max_cross_head_sin_theta"]), 1e-8)

        bases_rope, heads_rope = make_orthogonal_heads((4, 4), skew_scores=True, seed=33)
        gram_probes = []
        for _ in range(2):
            x1 = rng.uniform(-0.7, 0.7, size=8)
            x2 = rng.uniform(-0.7, 0.7, size=8)
            hm = analytic_cross_token_hessian(x1, x2, heads_rope)
            gram_probes.append(0.5 * (hm + hm.T))
            gram_probes.append(hm.T @ hm)
        rec_rope = svd_traceless_commutant_recover(gram_probes, bases_rope)
        self.assertEqual(rec_rope["estimated_heads"], 2)
        self.assertLess(float(rec_rope["max_cross_head_sin_theta"]), 1e-7)

    def test_05_first_token_rank2_anchor_threshold_dichotomy(self) -> None:
        _, heads = make_orthogonal_heads((4, 4), skew_scores=False, seed=45)
        rng = np.random.default_rng(202)
        h_list = [
            analytic_first_token_hessian(rng.uniform(-0.8, 0.8, size=8), rng.uniform(-0.8, 0.8, size=8), heads)
            for _ in range(3)
        ]
        op_m2, _ = commutator_operator_on_sym(h_list[:2], traceless_only=False)
        s_m2 = np.linalg.svd(op_m2, compute_uv=False)
        null_m2 = int(np.sum(s_m2 < 1e-8))
        self.assertGreaterEqual(null_m2, 4)

        op_m3, _ = commutator_operator_on_sym(h_list[:3], traceless_only=False)
        s_m3 = np.linalg.svd(op_m3, compute_uv=False)
        null_m3 = int(np.sum(s_m3 < 1e-8))
        self.assertEqual(null_m3, 2)

    def test_06_noisy_svd_commutant_weyl_recovery(self) -> None:
        bases, heads = make_orthogonal_heads((3, 3, 3), skew_scores=False, seed=55)
        rng = np.random.default_rng(303)
        noisy_probes = []
        err_sq_sum = 0.0
        for _ in range(3):
            x1 = rng.uniform(-0.8, 0.8, size=9)
            x2 = rng.uniform(-0.8, 0.8, size=9)
            h0 = analytic_first_token_hessian(x1, x2, heads)
            noise_raw = rng.normal(scale=1e-3, size=(9, 9))
            err = 0.5 * (noise_raw + noise_raw.T)
            err_sq_sum += float(np.linalg.norm(err, ord=2)) ** 2
            noisy_probes.append(h0 + err)
        weyl_bound = 2.0 * math.sqrt(err_sq_sum)
        rec = svd_traceless_commutant_recover(noisy_probes, bases)
        self.assertEqual(rec["estimated_heads"], 3)
        self.assertLessEqual(float(rec["sigma_signal_max"]), weyl_bound)
        self.assertGreater(float(rec["sigma_bulk_min"]), 5.0 * weyl_bound)
        self.assertLess(float(rec["max_cross_head_sin_theta"]), 2e-2)

    def test_07_neural_codes_1d_and_s1_partition_n1_to_n3(self) -> None:
        expected = {
            1: (1, 1, 1, 0, 0, 1, 1),
            2: (3, 4, 4, 1, 1, 4, 5),
            3: (11, 43, 20, 8, 29, 19, 72),
        }
        for n, exp in expected.items():
            res = enumerate_1d_and_s1_neural_codes_small(n)
            got = (
                res["u_r1_gen"], res["l_r1_gen"], res["u_r1_open"],
                res["u_s1_cov"], res["l_s1_cov"], res["u_s1_all"], res["l_s1_all"],
            )
            self.assertEqual(got, exp)
            self.assertEqual(res["u_s1_all"], res["u_r1_gen"] + res["u_s1_cov"])
            self.assertEqual(res["l_s1_all"], res["l_r1_gen"] + res["l_s1_cov"])

    def test_08_liu_2026_sharp_n5_closed_convexity_witness(self) -> None:
        res = verify_liu_2026_n5_witness()
        self.assertEqual(res["len_c4"], 12)
        self.assertEqual(res["len_c5"], 13)
        self.assertTrue(bool(res["same_simplicial_complex"]))
        self.assertTrue(bool(res["missing_max_intersection_mask2"]))

    def test_09_multistate_kr1_fubini_repair_vs_truncated_kr2(self) -> None:
        c3, su3, sg3 = enumerate_mncf_truth_tables_n2(3, "spike")
        self.assertEqual(c3, 270)
        self.assertEqual(su3, Fraction(8, 9))
        self.assertEqual(sg3, Fraction(8, 9))

        c4, su4, _ = enumerate_mncf_truth_tables_n2(4, "spike")
        self.assertEqual(c4, 1344)
        self.assertEqual(su4, Fraction(3, 4))

    def test_10_hill_threshold_canonical_egf_and_subcritical_reversal(self) -> None:
        for p in (2, 3, 4):
            c_tt, su_tt, sg_tt = enumerate_mncf_truth_tables_n2(p, "hill")
            self.assertEqual(c_tt, 4 * p * ((p - 1) ** 4))
            egf = hill_mncf_exact_egf(p, n_max=45)
            c_egf, su_egf, sg_egf = egf[2]
            self.assertEqual(c_egf, c_tt)
            self.assertEqual(su_egf, su_tt)
            self.assertEqual(sg_egf, sg_tt)
            mu_u, mu_g = mu_hill_closed_forms(p)
            self.assertLess(abs(float(egf[45][1]) - mu_u), 1e-12)
            self.assertLess(abs(float(egf[45][2]) - mu_g), 1e-12)

        mu_u3, mu_g3 = mu_hill_closed_forms(3)
        self.assertLess(mu_u3, 1.0)
        self.assertLess(mu_g3, 0.75)
        self.assertGreater(mu_spike_closed_form(3), 1.42)
        mu_u100, mu_g100 = mu_hill_closed_forms(100)
        self.assertLess(abs(mu_u100 - (2.0 / 3.0)), 0.01)
        self.assertLess(mu_g100, 0.025)

    def test_11_wannier_defect_charge_balance_and_t44_vs_k44(self) -> None:
        t44 = analyze_wannier_glauber_small(4, 4, kleinian=False, twist=0)
        self.assertEqual(t44["ground_states"], 42)
        self.assertEqual(t44["jammed"], 42)
        self.assertEqual(t44["single_rattler"], 0)
        self.assertTrue(bool(t44["charge_balance_holds"]))

        k44 = analyze_wannier_glauber_small(4, 4, kleinian=True, twist=0)
        self.assertEqual(k44["ground_states"], 170)
        self.assertEqual(k44["jammed"], 18)
        self.assertEqual(k44["single_rattler"], 16)
        self.assertTrue(bool(k44["charge_balance_holds"]))
        self.assertEqual(k44["nonfrz_self_conjugate"], 0)
        self.assertGreater(int(k44["nonfrz_z2_split"]), 0)

    def test_12_wannier_w3_chiral_annihilation_and_orientable_flp1_zero(self) -> None:
        t34_0 = analyze_wannier_glauber_small(3, 4, kleinian=False, twist=0)
        t34_1 = analyze_wannier_glauber_small(3, 4, kleinian=False, twist=1)
        t34_2 = analyze_wannier_glauber_small(3, 4, kleinian=False, twist=2)
        k34 = analyze_wannier_glauber_small(3, 4, kleinian=True, twist=0)
        for res in (t34_0, t34_1, t34_2):
            self.assertEqual(res["single_rattler"], 0)
            self.assertEqual(res["nonfrz_z2_split"], 0)
            self.assertTrue(bool(res["charge_balance_holds"]))
        self.assertEqual(
            int(t34_0["ground_states"]) + int(t34_1["ground_states"]) + int(t34_2["ground_states"]),
            3 * int(k34["ground_states"]),
        )
        self.assertEqual(k34["single_rattler"], 16)


if __name__ == "__main__":
    unittest.main()
