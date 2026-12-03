"""Unit tests for KONU-10 Mostar-Braess Peripherality Paradox on Trees (n = 3..15)."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools"))

from k10_mostar_braess_trees import (
    EXPECTED_MB_C_N3_TO_15,
    EXPECTED_MB_EVEN_N3_TO_15,
    EXPECTED_MB_L3_N3_TO_15,
    EXPECTED_MB_ODD5_N3_TO_15,
    EXPECTED_MB_T_N3_TO_15,
    EXPECTED_ME_C_N3_TO_15,
    EXPECTED_MR_C_N3_TO_15,
    mostar_braess_cycle_mass_gate_bps,
    run_mostar_braess_census,
    triangle_chord_closed_form_gain,
)


class TestMostarBraessTrees(unittest.TestCase):
    def test_pure_ast_gate_zero_co_names(self):
        self.assertEqual(mostar_braess_cycle_mass_gate_bps.__code__.co_names, ())
        self.assertEqual(mostar_braess_cycle_mass_gate_bps(3, 1, 2), 20000)
        self.assertEqual(mostar_braess_cycle_mass_gate_bps(2, 1, 3), 20000)
        self.assertEqual(mostar_braess_cycle_mass_gate_bps(4, 1, 3), 40000)
        self.assertEqual(mostar_braess_cycle_mass_gate_bps(3, 1, 3), 20000)
        self.assertEqual(mostar_braess_cycle_mass_gate_bps(2, 1, 2), 0)
        self.assertEqual(mostar_braess_cycle_mass_gate_bps(2, 2, 3), 0)

    def test_triangle_closed_form_universal_grid(self):
        for s0 in range(1, 15):
            for s1 in range(1, 15):
                for s2 in range(1, 15):
                    mo_path = abs(s0 - (s1 + s2)) + abs((s0 + s1) - s2)
                    mo_cycle = abs(s0 - s1) + abs(s1 - s2) + abs(s0 - s2)
                    actual_pos = max(0, mo_cycle - mo_path)
                    self.assertEqual(triangle_chord_closed_form_gain(s0, s1, s2), actual_pos)
                    self.assertEqual(mostar_braess_cycle_mass_gate_bps(s0, s1, s2), actual_pos * 10000)

    def test_census_n3_to_11_with_brute_force_parity(self):
        rows = run_mostar_braess_census(max_n=11, brute_check_up_to=9)
        for idx, r in enumerate(rows):
            self.assertEqual(r["MB_C"], EXPECTED_MB_C_N3_TO_15[idx])
            self.assertEqual(r["MB_T"], EXPECTED_MB_T_N3_TO_15[idx])
            self.assertEqual(r["MB_L3"], EXPECTED_MB_L3_N3_TO_15[idx])
            self.assertEqual(r["MB_Even"], EXPECTED_MB_EVEN_N3_TO_15[idx])
            self.assertEqual(r["MB_Odd5"], EXPECTED_MB_ODD5_N3_TO_15[idx])
            self.assertEqual(r["ME_C"], EXPECTED_ME_C_N3_TO_15[idx])
            self.assertEqual(r["MR_C"], EXPECTED_MR_C_N3_TO_15[idx])
            self.assertEqual(r["MB_L3"] + r["MB_Even"] + r["MB_Odd5"], r["MB_C"])


if __name__ == "__main__":
    unittest.main()
