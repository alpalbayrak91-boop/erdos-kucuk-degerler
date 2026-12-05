#!/usr/bin/env python3
"""Unittest suite for konu10_sandpile_rifo_audit_and_chiral_orbits.py."""

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.konu10_sandpile_rifo_audit_and_chiral_orbits import (
    a001519,
    build_hub_graph,
    det_exact,
    evaluate_chiral_sandpile_symmetry_gate,
    fan_f_asm_closed,
    fan_f_tree_a051450,
    fib,
    is_dhar_recurrent,
    is_selig_02_wheel_recurrent,
    lucas,
    run_full_referee_and_discovery_suite,
    wheel_d_asm_closed,
    wheel_d_tree_a103536,
)


class TestKonu10SandpileRifoAuditAndChiralOrbits(unittest.TestCase):
    def test_pure_ast_zero_globals_and_kural3_zero_chr36(self) -> None:
        self.assertEqual(evaluate_chiral_sandpile_symmetry_gate.__code__.co_names, ())
        for rel in (
            "formal/Konu10SandpileRifoAuditAndChiralOrbits.lean",
            "tools/konu10_sandpile_rifo_audit_and_chiral_orbits.py",
            "tests/test_konu10_sandpile_rifo_audit_and_chiral_orbits.py",
        ):
            text = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text)

    def test_rifo_a001519_exact_collapse(self) -> None:
        claimed = [0, 3, 11, 32, 87, 231, 608, 1595, 4179, 10944]
        for idx, n in enumerate(range(3, 13)):
            delta = (lucas(2 * n) - 2) - 2 * fib(2 * n)
            self.assertEqual(delta, claimed[idx])
            self.assertEqual(delta, fib(2 * n - 3) - 2)
            self.assertEqual(delta, a001519(n - 1) - 2)

    def test_chiral_orbit_laws_and_sandpile_group_products(self) -> None:
        rep = run_full_referee_and_discovery_suite()
        self.assertTrue(rep["rifo_a001519_collapse_verified_n2_30"])
        self.assertEqual(
            rep["wheel_d_asm_n3_22"][:10],
            [5, 11, 18, 41, 75, 173, 361, 846, 1900, 4555],
        )
        self.assertEqual(
            rep["fan_f_asm_n1_20"][:10],
            [1, 2, 6, 12, 33, 76, 203, 504, 1330, 3410],
        )
        for n in range(3, 15):
            self.assertEqual(wheel_d_asm_closed(n) - wheel_d_tree_a103536(n), fib(2 * (n // 2)))
        for n in range(1, 15):
            gap = fan_f_asm_closed(n) - fan_f_tree_a051450(n)
            self.assertEqual(gap, 0 if (n % 2 == 0 or n == 1) else fib(n - 1))

    def test_dhar_selig_kirchhoff_equivalence_w5(self) -> None:
        adj = build_hub_graph("wheel", 5)
        lap = [[0] * 5 for _ in range(5)]
        for i in range(5):
            lap[i][i] = len(adj[i])
            for j in adj[i]:
                if j < 5:
                    lap[i][j] -= 1
        self.assertEqual(int(det_exact(lap)), 121)
        dhar_cnt = 0
        for a in range(3):
            for b in range(3):
                for c in range(3):
                    for d in range(3):
                        for e in range(3):
                            z = (a, b, c, d, e)
                            d_ok = is_dhar_recurrent(adj, 5, z)
                            s_ok = is_selig_02_wheel_recurrent(z)
                            self.assertEqual(d_ok, s_ok)
                            if d_ok:
                                dhar_cnt += 1
        self.assertEqual(dhar_cnt, 121)

    def test_gate_scores_and_hard_rejections(self) -> None:
        self.assertEqual(evaluate_chiral_sandpile_symmetry_gate(2, 3, 4, 4, 1, 0, 5, 4, 2, 5, 45, 21), 10000)
        self.assertEqual(evaluate_chiral_sandpile_symmetry_gate(2, 3, 4, 4, 0, 1, 4, 3, 2, 5, 45, 21), 10000)
        self.assertEqual(evaluate_chiral_sandpile_symmetry_gate(2, 3, 4, 4, 1, 1, 5, 4, 2, 5, 45, 21), -33000)
        self.assertEqual(evaluate_chiral_sandpile_symmetry_gate(2, 3, 5, 5, 0, 1, 5, 4, 2, 5, 121, 55), -33000)
        self.assertEqual(evaluate_chiral_sandpile_symmetry_gate(3, 3, 4, 4, 1, 0, 5, 4, 2, 5, 45, 21), -31000)
        self.assertEqual(evaluate_chiral_sandpile_symmetry_gate(2, 3, 3, 4, 1, 0, 5, 4, 2, 5, 45, 21), -32000)
        # Supermodular 2500 bps drop when a soft slot fails
        self.assertEqual(evaluate_chiral_sandpile_symmetry_gate(2, 3, 4, 4, 1, 0, 2, 4, 2, 5, 45, 21), 7500)


if __name__ == "__main__":
    unittest.main()
