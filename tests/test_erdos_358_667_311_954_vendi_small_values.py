#!/usr/bin/env python3
"""Unittest suite for tools/erdos_358_667_311_954_vendi_small_values.py and formal Lean files."""
from __future__ import annotations

import pathlib
import random
import unittest

from tools.erdos_358_667_311_954_vendi_small_values import (
    erdos311_exact_delta,
    erdos358_sylvester_audit,
    erdos667_exact_small_h,
    erdos954_rosen_audit,
    erdos_358_667_311_954_gate_bps,
    vendi_erdos_358_667_ast_benchmark,
)


class TestErdos358667311954VendiSmallValues(unittest.TestCase):
    def test_pure_ast_5ring_gate_invariants_and_pbt(self) -> None:
        self.assertEqual(erdos_358_667_311_954_gate_bps.__code__.co_names, ())
        self.assertEqual(erdos_358_667_311_954_gate_bps(60, 60, 60, 60, 60), 9000)
        self.assertEqual(erdos_358_667_311_954_gate_bps(80, 80, 80, 80, 80), 16000)
        self.assertEqual(erdos_358_667_311_954_gate_bps(100, 100, 100, 100, 100), 31000)
        self.assertEqual(erdos_358_667_311_954_gate_bps(True, 80, 80, 80, 80), -35000)
        self.assertEqual(erdos_358_667_311_954_gate_bps(80, False, 80, 80, 80), -35000)
        self.assertEqual(erdos_358_667_311_954_gate_bps(101, 80, 80, 80, 80), -31000)
        self.assertEqual(erdos_358_667_311_954_gate_bps(-6, 80, 80, 80, 80), -31000)
        self.assertEqual(erdos_358_667_311_954_gate_bps(59, 100, 100, 100, 100), -28000)

        rng = random.Random(20261201)
        for _ in range(2500):
            v = [rng.randint(60, 99) for _ in range(5)]
            base = erdos_358_667_311_954_gate_bps(*v)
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
                erdos_358_667_311_954_gate_bps(*v12)
                - erdos_358_667_311_954_gate_bps(*v1)
                - erdos_358_667_311_954_gate_bps(*v2)
                + base
            )
            self.assertEqual(hess, 2)

    def test_erdos358_sylvester_audit(self) -> None:
        res = erdos358_sylvester_audit(64)
        self.assertTrue(res["oeis_A001227_exact_match"])
        self.assertTrue(res["powers_of_two_f_eq_1"])
        self.assertEqual(
            res["f_id_1_to_32"][:15],
            [1, 1, 2, 1, 2, 2, 2, 1, 3, 2, 2, 2, 2, 2, 4],
        )

    def test_erdos667_exact_small_h(self) -> None:
        res = erdos667_exact_small_h()
        self.assertTrue(res["monotone_in_q_verified"])
        self.assertTrue(res["endpoint_q2_half_n_verified"])
        self.assertTrue(res["endpoint_q3_complete_verified"])
        self.assertEqual(res["exact_H_n_p3_q"]["5"][1], 2)
        self.assertEqual(res["exact_H_n_p3_q"]["5"][2], 3)
        self.assertEqual(res["exact_H_n_p3_q"]["6"][1], 3)
        self.assertEqual(res["exact_H_n_p3_q"]["6"][2], 3)
        self.assertEqual(res["exact_H_n_p3_q"]["6"][3], 6)

    def test_erdos311_and_954(self) -> None:
        e311 = erdos311_exact_delta(12)
        self.assertTrue(e311["all_ge_inv_lcm"])
        self.assertEqual(e311["rows"][0]["delta_exact"], "1/1")
        self.assertEqual(e311["rows"][3]["delta_exact"], "1/12")

        e954 = erdos954_rosen_audit(12)
        self.assertTrue(e954["solution_count_at_ak_exact"])
        self.assertTrue(e954["lower_bound_x_le_solution_count_verified"])
        self.assertEqual(e954["rosen_head"][:8], [0, 1, 3, 5, 9, 13, 17, 24])

    def test_vendi_ast_benchmark(self) -> None:
        vendi = vendi_erdos_358_667_ast_benchmark()
        self.assertTrue(vendi["vendi_target_3_0_met"])
        self.assertTrue(vendi["cone_collapse_confirmed"])
        self.assertGreaterEqual(vendi["residual_edit_footprint_vendi_vs1"], 5.0)
        self.assertLess(vendi["uncentered_wl2_vendi_vs1"], 1.5)

    def test_zero_chr36_across_deliverables(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        targets = [
            root / "tools" / "erdos_358_667_311_954_vendi_small_values.py",
            root / "tests" / "test_erdos_358_667_311_954_vendi_small_values.py",
            root / "formal" / "Erdos358FIdProof.lean",
            root / "formal" / "Erdos667MonotoneOnProof.lean",
            root / "formal" / "Erdos311DeltaGeInvLcm.lean",
            root / "formal" / "Erdos954VariantsLower.lean",
        ]
        for p in targets:
            if p.is_file():
                txt = p.read_text(encoding="utf-8")
                self.assertNotIn(chr(36), txt, f"Forbidden ASCII-36 in {p}")


if __name__ == "__main__":
    unittest.main()
