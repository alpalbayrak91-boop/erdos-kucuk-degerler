# SPDX-License-Identifier: MIT
r"""Unittest suite for KONU-12 Wave-11 Erdos #1032 Gap Closure, Weak-Delta Sunflower Separation & Quorum Gate."""

from __future__ import annotations

import unittest

from tools.konu12_erdos1032_hajos_and_weak_delta_sunflower import (
    ERDOS1032_4REG_SEEDS,
    ERDOSPROBLEMADAY_23_GAP_ORDERS,
    WEAK_DELTA_N6_WITNESS_K3,
    WEAK_DELTA_N6_WITNESS_K4,
    compute_canonical_terms_digest,
    construct_min_deg4_4critical_certified,
    enumerate_sunflower_and_weak_delta,
    hajos_join,
    is_weak_delta_free_family,
    konu12_wave11_term_bound_closure_gate_bps,
    verify_4_critical_graph,
)


class TestKonu12Erdos1032AndWeakDelta(unittest.TestCase):
    def test_01_all_11_seeds_n12_to_n22_are_4regular_4critical(self) -> None:
        self.assertEqual(sorted(ERDOS1032_4REG_SEEDS.keys()), list(range(12, 23)))
        for n in range(12, 23):
            st = verify_4_critical_graph(n, ERDOS1032_4REG_SEEDS[n], use_dual=(n <= 15))
            self.assertTrue(st["is_4_critical"], f"Seed n={n} failed 4-criticality")
            self.assertEqual(st["min_deg"], 4)
            self.assertEqual(st["max_deg"], 4)
            self.assertEqual(st["m"], 2 * n)

    def test_02_hajos_join_closes_all_23_gap_orders_and_n56(self) -> None:
        self.assertEqual(len(ERDOSPROBLEMADAY_23_GAP_ORDERS), 23)
        for n in ERDOSPROBLEMADAY_23_GAP_ORDERS + [23, 24, 25, 26, 56]:
            es, wits = construct_min_deg4_4critical_certified(n)
            self.assertIsNotNone(es)
            st = verify_4_critical_graph(n, es, use_dual=False, witnesses=wits)
            self.assertTrue(st["is_4_critical"], f"Constructed n={n} failed 4-criticality")
            self.assertGreaterEqual(st["min_deg"], 4)
        for n_blind in (23, 27, 33):
            es, _ = construct_min_deg4_4critical_certified(n_blind)
            st_blind = verify_4_critical_graph(n_blind, es, use_dual=False, witnesses=None)
            self.assertTrue(st_blind["is_4_critical"])

    def test_03_hajos_join_order_and_degree_preservation_on_k4(self) -> None:
        k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
        nh, eh = hajos_join(4, k4, (0, 1), 4, k4, (0, 1))
        self.assertEqual(nh, 7)
        st = verify_4_critical_graph(nh, eh, use_dual=True)
        self.assertTrue(st["is_4_critical"])
        self.assertEqual(st["m"], 11)
        self.assertEqual(st["min_deg"], 3)

    def test_04_strong_vs_weak_sunflower_k3_exact_n0_to_n5(self) -> None:
        f_s, t_s, f_w, t_w = [], [], [], []
        for n in range(6):
            ms, ts = enumerate_sunflower_and_weak_delta(n, 3, False)
            mw, tw = enumerate_sunflower_and_weak_delta(n, 3, True)
            f_s.append(ms)
            t_s.append(ts)
            f_w.append(mw)
            t_w.append(tw)
        self.assertEqual(f_s, [1, 2, 3, 5, 8, 12])
        self.assertEqual(t_s, [2, 4, 14, 116, 3628, 882734])
        self.assertEqual(f_w, [1, 2, 3, 5, 7, 9])
        self.assertEqual(t_w, [2, 4, 14, 112, 2576, 184076])

    def test_05_strong_vs_weak_sunflower_k4_exact_n0_to_n4_and_n6_witnesses(self) -> None:
        f_s, t_s, f_w, t_w = [], [], [], []
        for n in range(5):
            ms, ts = enumerate_sunflower_and_weak_delta(n, 4, False)
            mw, tw = enumerate_sunflower_and_weak_delta(n, 4, True)
            f_s.append(ms)
            t_s.append(ts)
            f_w.append(mw)
            t_w.append(tw)
        self.assertEqual(f_s, [1, 2, 4, 7, 12])
        self.assertEqual(t_s, [2, 4, 16, 240, 38592])
        self.assertEqual(f_w, [1, 2, 4, 7, 11])
        self.assertEqual(t_w, [2, 4, 16, 240, 32512])
        self.assertEqual(len(WEAK_DELTA_N6_WITNESS_K3), 12)
        self.assertTrue(is_weak_delta_free_family(WEAK_DELTA_N6_WITNESS_K3, 3))
        self.assertEqual(len(WEAK_DELTA_N6_WITNESS_K4), 25)
        self.assertTrue(is_weak_delta_free_family(WEAK_DELTA_N6_WITNESS_K4, 4))

    def test_06_pure_ast_wave11_gate_co_names_and_traps_19_20(self) -> None:
        self.assertEqual(konu12_wave11_term_bound_closure_gate_bps.__code__.co_names, ())
        d_cand, _ = compute_canonical_terms_digest([2, 4, 14, 116, 3628])
        d_wrong, _ = compute_canonical_terms_digest([1, 2, 3, 5, 7])
        self.assertEqual(
            konu12_wave11_term_bound_closure_gate_bps({
                "cand_digest": d_cand,
                "carbon_digest": d_cand,
                "neon_digest": d_wrong,
                "coi_disjoint": 1,
                "provenance_ok": 1,
                "external_gate_ok": 1,
                "upstream_sorry_cnt": 0,
            }),
            -20000,
        )
        self.assertEqual(
            konu12_wave11_term_bound_closure_gate_bps({
                "cand_digest": d_cand,
                "carbon_digest": d_cand,
                "neon_digest": d_cand,
                "coi_disjoint": 1,
                "provenance_ok": 1,
                "external_gate_ok": 0,
                "upstream_sorry_cnt": 0,
            }),
            -10000,
        )
        self.assertEqual(
            konu12_wave11_term_bound_closure_gate_bps({
                "cand_digest": d_cand,
                "carbon_digest": d_cand,
                "neon_digest": d_cand,
                "coi_disjoint": 1,
                "provenance_ok": 1,
                "external_gate_ok": 1,
                "upstream_sorry_cnt": 1,
            }),
            -12000,
        )
        self.assertEqual(
            konu12_wave11_term_bound_closure_gate_bps({
                "cand_digest": d_cand,
                "carbon_digest": d_cand,
                "neon_digest": d_cand,
                "coi_disjoint": 1,
                "provenance_ok": 1,
                "external_gate_ok": 1,
                "upstream_sorry_cnt": 0,
            }),
            10000,
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
