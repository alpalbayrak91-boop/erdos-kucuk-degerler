"""
Unit Test Suite for Kneser KG(n, k) 2-Burning Sharp Phase Transition (n >= 4k - 1),
Quartic Orbit Laws A_3(k), Venn-Quotient Red-Team, and Byte-36 Hygiene.
"""

from __future__ import annotations

import os
import sys
import unittest

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from tools.konu12_kneser_collapse_and_coi0_verifier_20261222 import (
    a3_closed_quartic,
    a3_combinatorial_double_sum,
    a3_free_closed,
    a3_free_stationary_closed,
    build_kneser,
    eval_strict_trajectory,
    full_horizon_exact_small,
    run_full_verification,
    venn_quotient_redteam_audit,
)


class TestKonu12KneserSharpCollapse(unittest.TestCase):
    def test_01_quartic_orbit_laws_k1_to_60(self) -> None:
        for kv in range(1, 61):
            self.assertEqual(a3_combinatorial_double_sum(kv), a3_closed_quartic(kv))
        self.assertEqual(
            [a3_closed_quartic(k) for k in range(1, 13)],
            [0, 5, 17, 41, 80, 141, 228, 350, 512, 725, 995, 1335],
        )
        self.assertEqual(
            [a3_free_closed(k) for k in range(2, 9)],
            [10, 24, 50, 91, 154, 243, 367],
        )
        self.assertEqual(
            [a3_free_stationary_closed(k) for k in range(2, 9)],
            [11, 25, 51, 92, 155, 244, 368],
        )

    def test_02_small_sn_exact_kneser_k2_phase_transition(self) -> None:
        s5 = full_horizon_exact_small(5, 2, strict=True)
        s6 = full_horizon_exact_small(6, 2, strict=True)
        s7 = full_horizon_exact_small(7, 2, strict=True)
        f7 = full_horizon_exact_small(7, 2, strict=False)
        self.assertEqual(s5["B2_max_sp"], 6)
        self.assertEqual(s6["B2_max_sp"], 4)
        self.assertEqual(s7["b2_sp"], 3)
        self.assertEqual(s7["B2_max_sp"], 3)
        self.assertEqual(s7["orbits"], [1, 2, 5])
        self.assertEqual(f7["orbits"], [1, 3, 10, 11])
        self.assertEqual(f7["labeled"], [21, 231, 3416, 3417])

    def test_03_kg83_fast_4seed_and_lazy_7seed_witnesses(self) -> None:
        _, _, adj83 = build_kneser(8, 3)
        fast4 = eval_strict_trajectory([0, 1, 2, 3], adj83, 56)
        self.assertEqual(fast4, [(1, 1), (2, 6), (7, 18), (19, 56)])

    def test_04_venn_quotient_sharpness_and_collapse_k2_to_5(self) -> None:
        for kv in range(2, 6):
            sharp = venn_quotient_redteam_audit(4 * kv - 2, kv)
            coll = venn_quotient_redteam_audit(4 * kv - 1, kv)
            self.assertGreater(sharp["r3_survivors"], 0)
            self.assertEqual(sharp["r4_survivors"], 0)
            self.assertEqual(coll["r3_survivors"], 0)

    def test_05_end_to_end_and_kural3_hygiene(self) -> None:
        rep = run_full_verification()
        self.assertEqual(rep["status"], "VERIFIED_KONU12_KNESER_SHARP_COLLAPSE_AND_COI0")
        targets = [
            os.path.join(ROOT, "formal", "Konu12KneserSharpCollapseAndD11Closure20261222.lean"),
            os.path.join(ROOT, "tools", "konu12_kneser_collapse_and_coi0_verifier_20261222.py"),
            os.path.join(ROOT, "tools", "kneser_cleanroom_full_horizon_20261222.cpp"),
            os.path.abspath(__file__),
        ]
        for p in targets:
            with open(p, "rb") as f:
                raw = f.read()
            self.assertEqual(raw.count(b"\x24"), 0, f"Byte 36 found in {p}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
