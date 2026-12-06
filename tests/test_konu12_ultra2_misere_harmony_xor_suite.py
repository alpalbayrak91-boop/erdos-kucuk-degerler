#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-12 ultra-2 Wave-1 Misere Node-Kayles, 2D Vowel Harmony & AGL(k,F_2) XOR suite."""

from __future__ import annotations

import os
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import konu12_ultra2_misere_harmony_xor_suite as mod


class TestKonu12Ultra2Wave1Suite(unittest.TestCase):
    def test_misere_kayles_n12_and_suboctic_wild_laws(self) -> None:
        res = mod.enumerate_misere_kayles_trees(12)
        tbl = res["table"]
        for key in ("trees", "norm_P", "mis_P", "both_P", "inv", "htame", "wild", "canon_n"):
            self.assertEqual(tbl[key], mod.N18_CERTIFIED_TABLE[key][:12], msg=f"mismatch in {key}")
        self.assertEqual(tbl["wild"][:7], [0, 0, 0, 0, 0, 0, 0])
        self.assertEqual(tbl["wild"][7:12], [3, 9, 27, 81, 220])
        self.assertEqual(tbl["both_P"][:11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0])

    def test_n11_cross_corridor_entanglement_witness(self) -> None:
        res = mod.enumerate_misere_kayles_trees(11)
        solver: mod.MisereCanonicalSolver = res["solver"]  # type: ignore[assignment]
        unrooted = res["unrooted"]
        tame_55 = [
            c for c in unrooted[11]
            if solver.norm_g[solver.eval_tree(c)] == 5
            and solver.mis_g[solver.eval_tree(c)] == 5
            and solver.tame_type[solver.eval_tree(c)] is not None
        ]
        wild_55 = [
            c for c in unrooted[11]
            if solver.norm_g[solver.eval_tree(c)] == 5
            and solver.mis_g[solver.eval_tree(c)] == 5
            and solver.tame_type[solver.eval_tree(c)] is None
        ]
        self.assertEqual(len(tame_55), 9)
        self.assertEqual(len(wild_55), 3)
        ca = solver.eval_tree(tame_55[0])
        cb = solver.eval_tree(wild_55[0])
        distinguishers = [
            ch for ch in unrooted[10]
            if (solver.mis_g[solver.add(ca, solver.eval_tree(ch))] == 0)
            != (solver.mis_g[solver.add(cb, solver.eval_tree(ch))] == 0)
        ]
        self.assertGreaterEqual(len(distinguishers), 1)

    def test_s8_vowel_harmony_pareto_uniqueness(self) -> None:
        for formants in (mod.FORMANTS_KILIC_2000, mod.FORMANTS_MALKOC_2011):
            out = mod.exact_s8_harmony_census(formants, sigma_bark=0.7, grid_m=18)
            self.assertEqual(out["n_distinct_orbits"], 20160)
            self.assertEqual(out["min_possible_flips"], 12)
            self.assertEqual(out["tr_flips"], 12)
            self.assertEqual(out["n_q3_automorphisms"], 24)
            self.assertEqual(out["n_kaun_o_oe"], 2)
            self.assertEqual(out["kaun_o_oe_rank"], 1)
            self.assertGreater(out["exact_s8_percentile"], 75.0)
            q1, q2 = out["global_max_quartets"]
            same_q = ("ı" in q1 and "ö" in q1) or ("ı" in q2 and "ö" in q2)
            dual_ban = {q1[2], q2[2]} == {"ı", "ö"}
            self.assertTrue(same_q or dual_ban)

    def test_agl_f2_four_orbit_and_r4_gap(self) -> None:
        for n in (5, 6, 7):
            self.assertEqual(
                mod.count_adj_xor_linear(list(range(1, n + 1))),
                mod.count_adj_xor_linear(list(range(0, n))),
            )
        a11 = mod.count_adj_xor_linear(list(range(1, 12)))
        z11 = mod.count_adj_xor_linear(list(range(0, 11)))
        self.assertEqual(a11, 946944)
        self.assertEqual(z11, 946944)
        self.assertEqual(mod.count_adj_xor_linear([1, 2, 3, 4]), 24)
        self.assertEqual(mod.count_adj_xor_linear([0, 1, 2, 3]), 0)

    def test_mod3_distance_balanced_dp(self) -> None:
        unrooted = mod.gen_unrooted_trees(12)
        a_m3 = []
        b_m3 = []
        for n in range(1, 13):
            ca = cb = 0
            for c in unrooted[n]:
                e0, e1, e2 = mod.dist_mod3_counts(mod.canon_to_adj(c))
                if e0 == e1 == e2:
                    ca += 1
                if e1 == e2:
                    cb += 1
            a_m3.append(ca)
            b_m3.append(cb)
        self.assertEqual(a_m3, [1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1])
        self.assertEqual(b_m3, [1, 0, 0, 1, 1, 0, 0, 1, 5, 12, 27, 48])

    def test_hygiene_zero_dollar_and_no_host_path(self) -> None:
        for path in (mod.__file__, __file__):
            with open(os.path.abspath(path), "r", encoding="utf-8") as f:
                txt = f.read()
            self.assertEqual(txt.count(chr(36)), 0)
            self.assertNotIn("/" + "home" + "/", txt)


if __name__ == "__main__":
    unittest.main(verbosity=2)
