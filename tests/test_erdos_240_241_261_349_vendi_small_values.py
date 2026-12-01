#!/usr/bin/env python3
"""Unittest suite for tools/erdos_240_241_261_349_vendi_small_values.py and formal Lean files."""
from __future__ import annotations

import pathlib
import random
import unittest

from tools.erdos_240_241_261_349_vendi_small_values import (
    erdos240_psmooth_gaps,
    erdos241_exact_small_values,
    erdos261_borwein_loring_and_small_n,
    erdos349_completeness_audit,
    erdos_240_241_261_349_gate_bps,
    vendi_residual_ast_operator_benchmark,
)


class TestErdos240241261349VendiSmallValues(unittest.TestCase):
    def test_pure_ast_5ring_gate_invariants_and_pbt(self) -> None:
        self.assertEqual(erdos_240_241_261_349_gate_bps.__code__.co_names, ())
        self.assertEqual(erdos_240_241_261_349_gate_bps(60, 60, 60, 60, 60), 9000)
        self.assertEqual(erdos_240_241_261_349_gate_bps(80, 80, 80, 80, 80), 16000)
        self.assertEqual(erdos_240_241_261_349_gate_bps(100, 100, 100, 100, 100), 31000)
        self.assertEqual(erdos_240_241_261_349_gate_bps(True, 80, 80, 80, 80), -35000)
        self.assertEqual(erdos_240_241_261_349_gate_bps(80, False, 80, 80, 80), -35000)
        self.assertEqual(erdos_240_241_261_349_gate_bps(101, 80, 80, 80, 80), -31000)
        self.assertEqual(erdos_240_241_261_349_gate_bps(-6, 80, 80, 80, 80), -31000)
        self.assertEqual(erdos_240_241_261_349_gate_bps(59, 100, 100, 100, 100), -28000)

        rng = random.Random(20261201)
        for _ in range(2500):
            v = [rng.randint(60, 99) for _ in range(5)]
            base = erdos_240_241_261_349_gate_bps(*v)
            self.assertGreaterEqual(base, 9000)
            self.assertLessEqual(base, 31000)
            v1 = list(v)
            v1[0] += 1
            v2 = list(v)
            v2[1] += 1
            v12 = list(v)
            v12[0] += 1
            v12[1] += 1
            hess = (
                erdos_240_241_261_349_gate_bps(*v12)
                - erdos_240_241_261_349_gate_bps(*v1)
                - erdos_240_241_261_349_gate_bps(*v2)
                + base
            )
            self.assertEqual(hess, 2)

    def test_erdos240_psmooth_gaps(self) -> None:
        r23 = erdos240_psmooth_gaps([2, 3], count=40)
        self.assertEqual(r23["sequence_head_15"][:10], [1, 2, 3, 4, 6, 8, 9, 12, 16, 18])
        self.assertTrue(r23["running_max_nondecreasing"])
        self.assertEqual(r23["max_gap"], 108)

    def test_erdos241_exact_small_values_and_b3_collision(self) -> None:
        res = erdos241_exact_small_values(max_n_r2=18, max_n_r3=24)
        self.assertEqual(
            res["f2_1_to_18"],
            [1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6],
        )
        self.assertEqual(
            res["f3_1_to_24"],
            [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5],
        )
        self.assertFalse(res["greedy_1_2_5_11_is_b3"])
        self.assertEqual(res["b3_thresholds"]["4"]["min_N"], 12)
        self.assertEqual(res["b3_thresholds"]["5"]["min_N"], 24)

    def test_erdos261_borwein_loring_and_small_n(self) -> None:
        res = erdos261_borwein_loring_and_small_n(max_m=8, max_n=12)
        self.assertTrue(res["all_borwein_loring_exact"])
        ns = [r["n"] for r in res["borwein_loring_rows"][:6]]
        self.assertEqual(ns, [1, 4, 11, 26, 57, 120])
        self.assertEqual(len(res["small_n_witnesses_1_to_12"]), 12)
        self.assertEqual(res["small_n_witnesses_1_to_12"]["10"]["min_max_exponent"], 392)

    def test_erdos349_and_vendi_ast_benchmark(self) -> None:
        e349 = erdos349_completeness_audit()
        self.assertTrue(e349["binary_expansion_0_to_256_exact"])
        self.assertEqual(e349["three_halves_two_reachable_mod3"], [0, 1])
        self.assertEqual(e349["three_halves_two_missing_residue_mod3"], 2)

        vendi = vendi_residual_ast_operator_benchmark()
        self.assertTrue(vendi["vendi_target_3_0_met"])
        self.assertTrue(vendi["cone_collapse_confirmed"])
        self.assertGreaterEqual(vendi["residual_edit_footprint_vendi_vs1"], 5.5)
        self.assertLess(vendi["uncentered_wl2_vendi_vs1"], 1.5)

    def test_zero_chr36_across_deliverables(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        targets = [
            root / "tools" / "erdos_240_241_261_349_vendi_small_values.py",
            root / "tests" / "test_erdos_240_241_261_349_vendi_small_values.py",
            root / "formal" / "Erdos261BorweinLoringProof.lean",
            root / "formal" / "Erdos349CompleteProof.lean",
            root / "formal" / "Erdos240_241_SmallValuesAndSidonBridge.lean",
        ]
        for p in targets:
            if p.is_file():
                txt = p.read_text(encoding="utf-8")
                self.assertNotIn(chr(36), txt, f"Forbidden ASCII-36 in {p}")


if __name__ == "__main__":
    unittest.main()
