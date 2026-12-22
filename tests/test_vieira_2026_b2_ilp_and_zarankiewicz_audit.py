#!/usr/bin/env python3
"""Unit test suite (with positive and negative mutant controls) for
tools/vieira_2026_b2_ilp_and_zarankiewicz_audit.py (Package FLEX-202612151734-9A839A).
"""

from __future__ import annotations

import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))

from tools import vieira_2026_b2_ilp_and_zarankiewicz_audit as mod


class TestVieira2026B2AndZarankiewiczAudit(unittest.TestCase):
    def test_strict_vs_monotone_01_ilp_equivalence_on_fans(self) -> None:
        for n in range(1, 10):
            g = mod.build_fan_graph(n)
            expected = mod.fan_closed_form_b2(n)
            b_bit, seq_bit = mod.solve_b2_exact_bitmask(g)
            self.assertEqual(b_bit, expected)
            self.assertIsNone(
                mod.solve_b2_01_ilp_feasibility(g, expected - 1, strict_vieira_mode=True)
            )
            self.assertIsNone(
                mod.solve_b2_01_ilp_feasibility(g, expected - 1, strict_vieira_mode=False)
            )
            s_sol = mod.solve_b2_01_ilp_feasibility(g, expected, strict_vieira_mode=True)
            m_sol = mod.solve_b2_01_ilp_feasibility(g, expected, strict_vieira_mode=False)
            self.assertIsNotNone(s_sol)
            self.assertIsNotNone(m_sol)
            conv = mod.convert_monotone_to_strict_schedule(g, seq_bit)
            self.assertIsNotNone(conv)
            assert conv is not None
            ok_strict, _ = mod.simulate_2burn(g, conv, strict_unburned_activators=True)
            self.assertTrue(ok_strict)

    def test_fan_closed_form_and_31_term_oeis_candidate(self) -> None:
        expected_31 = [
            2, 3, 3, 3, 4, 4, 4, 4, 4, 4,
            5, 5, 5, 5, 5, 5, 5, 5, 5, 6,
            6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7,
        ]
        computed = []
        for n in range(1, 32):
            self.assertEqual(mod.fan_closed_form_b2(n), expected_31[n - 1])
            g = mod.build_fan_graph(n)
            w = mod.construct_fan_optimal_witness(n)
            self.assertEqual(len(w), expected_31[n - 1])
            ok, _ = mod.simulate_2burn(g, w, strict_unburned_activators=True)
            self.assertTrue(ok)
            computed.append(len(w))
        self.assertEqual(computed, expected_31)
        # Critical auto-ignition windows beating hub-first 1 + ceil(sqrt(n)):
        self.assertEqual(mod.fan_closed_form_b2(10), 4)
        self.assertEqual(mod.fan_closed_form_b2(19), 5)
        self.assertEqual(mod.fan_closed_form_b2(30), 6)
        # Unique T=3 reversal where hub-first beats 3-spoke:
        self.assertEqual(mod.fan_closed_form_b2(4), 3)

    def test_negative_control_fan10_fails_in_3_rounds_and_bad_strict_repeat(self) -> None:
        f10 = mod.build_fan_graph(10)
        # 3 rounds cannot burn F_10
        ok_short, _ = mod.simulate_2burn(f10, [2, 5, 8], strict_unburned_activators=False)
        self.assertFalse(ok_short)
        # Repeating vertex 0 twice violates strict Vieira activator constraint
        ok_repeat, _ = mod.simulate_2burn(
            mod.build_fan_graph(2), [0, 0, 1], strict_unburned_activators=True
        )
        self.assertFalse(ok_repeat)

    def test_subcubic_boundary_potential_monotonicity_and_gp15_refutation(self) -> None:
        # GP(15, 2) has 30 vertices: universal subcubic lower bound is ceil(30/4)+1 = 9,
        # exact value is 10, refuting floor(3*15/5) + 2 = 11.
        self.assertEqual(mod.subcubic_potential_lower_bound(30), 9)
        gp15 = mod.build_generalized_petersen(15, 2)
        w15 = mod.CERTIFIED_CUBIC_WITNESSES["GP(15,2)"]
        self.assertEqual(len(w15), 10)
        self.assertLess(len(w15), (3 * 15) // 5 + 2)
        self.assertTrue(mod.simulate_2burn(gp15, w15)[0])

        # Exhaustive Phi check on Flower snark J_3 (12 vertices, 4095 non-empty subsets)
        j3 = mod.build_flower_snark(3)
        for mask in range(1, 1 << 12):
            phi0 = mod.boundary_potential_phi(j3, mask)
            cont = mask
            for u in range(12):
                if not ((mask >> u) & 1):
                    if sum(1 for v in j3[u] if (mask >> v) & 1) >= 2:
                        cont |= 1 << u
            phi1 = mod.boundary_potential_phi(j3, cont)
            self.assertLessEqual(phi1, phi0)

    def test_all_certified_cubic_witnesses_gp_flower_goldberg(self) -> None:
        for h in range(3, 19):
            g = mod.build_generalized_petersen(h, 2)
            if h == 4:
                # GP(4, 2) has inner step k = h / 2, so outer deg = 3, inner deg = 2
                self.assertEqual([len(nbrs) for nbrs in g], [3, 3, 3, 3, 2, 2, 2, 2])
            else:
                for nbrs in g:
                    self.assertEqual(len(nbrs), 3)
            w = mod.CERTIFIED_CUBIC_WITNESSES[f"GP({h},2)"]
            self.assertTrue(mod.simulate_2burn(g, w)[0])
        for m, target in ((3, 5), (5, 8), (7, 10)):
            jm = mod.build_flower_snark(m)
            for nbrs in jm:
                self.assertEqual(len(nbrs), 3)
            w = mod.CERTIFIED_CUBIC_WITNESSES[f"J_{m}"]
            self.assertEqual(len(w), target)
            self.assertTrue(mod.simulate_2burn(jm, w)[0])
        g3 = mod.build_goldberg_snark_g3()
        self.assertEqual(len(g3), 24)
        for nbrs in g3:
            self.assertEqual(len(nbrs), 3)
        wg3 = mod.CERTIFIED_CUBIC_WITNESSES["G_3"]
        self.assertEqual(len(wg3), 9)
        self.assertTrue(mod.simulate_2burn(g3, wg3)[0])

    def test_zarankiewicz_witnesses_k33_free_and_pairwise_nonisomorphic(self) -> None:
        a16 = mod.analyze_zarankiewicz_matrix(mod.ZARANKIEWICZ_MATRICES["AMARO_16X19"])
        f16 = mod.analyze_zarankiewicz_matrix(mod.ZARANKIEWICZ_MATRICES["FEDORENKO_16X19"])
        l16 = mod.analyze_zarankiewicz_matrix(mod.ZARANKIEWICZ_MATRICES["ALPLAB_16X19"])
        for info in (a16, f16, l16):
            self.assertEqual(info["shape"], (16, 19))
            self.assertEqual(info["ones"], 142)
            self.assertEqual(info["k33"], 0)
        self.assertEqual((a16["k32"], a16["k23"], a16["c4"]), (345, 437, 672))
        self.assertEqual((f16["k32"], f16["k23"], f16["c4"]), (357, 443, 678))
        self.assertEqual((l16["k32"], l16["k23"], l16["c4"]), (359, 445, 679))
        self.assertEqual(len({a16["c4"], f16["c4"], l16["c4"]}), 3)

        a14 = mod.analyze_zarankiewicz_matrix(mod.ZARANKIEWICZ_MATRICES["AMARO_14X20"])
        f14 = mod.analyze_zarankiewicz_matrix(mod.ZARANKIEWICZ_MATRICES["FEDORENKO_14X20"])
        for info in (a14, f14):
            self.assertEqual(info["shape"], (14, 20))
            self.assertEqual(info["ones"], 131)
            self.assertEqual(info["k33"], 0)
        self.assertEqual((a14["k32"], a14["k23"], a14["c4"]), (261, 418, 578))
        self.assertEqual((f14["k32"], f14["k23"], f14["c4"]), (263, 427, 583))
        self.assertNotEqual(a14["c4"], f14["c4"])

    def test_negative_control_zarankiewicz_mutant_creates_k33(self) -> None:
        # Force a 3x3 all-ones block in top-left of AMARO_16X19 and verify K_{3,3} > 0
        rows = list(mod.ZARANKIEWICZ_MATRICES["AMARO_16X19"])
        for idx in range(3):
            rows[idx] = "111" + rows[idx][3:]
        mutant = mod.analyze_zarankiewicz_matrix(rows)
        self.assertGreaterEqual(int(mutant["k33"]), 1)


if __name__ == "__main__":
    unittest.main()
