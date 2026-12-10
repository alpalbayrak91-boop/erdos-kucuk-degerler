"""Unit tests for Huckel Graph Energy Braess Paradox on Unlabeled Trees (KONU-10)."""

from __future__ import annotations

import pathlib
import unittest

from tools.k10_huckel_energy_braess_trees import (
    EXACT_A000055_N3_14,
    EXACT_EB_C_N3_14,
    EXACT_EB_T_N3_14,
    enumerate_energy_braess_trees,
    verify_bridge_star_closed_form,
)


class TestK10HuckelEnergyBraessTrees(unittest.TestCase):
    def test_exact_census_n3_to_n11_and_pure_c4_exclusivity(self) -> None:
        for n in range(3, 12):
            res = enumerate_energy_braess_trees(n)
            self.assertEqual(res["tree_count"], EXACT_A000055_N3_14[n])
            self.assertEqual(res["eb_trees"], EXACT_EB_T_N3_14[n])
            self.assertEqual(res["eb_chords"], EXACT_EB_C_N3_14[n])
            self.assertEqual(res["eq_chords"], 0)
            if res["eb_chords"] > 0:
                self.assertEqual(res["by_cycle_len"], {4: res["eb_chords"]})
            else:
                self.assertEqual(res["by_cycle_len"], {})

    def test_n5_nonmonotonic_dip_and_p4_c4_drop(self) -> None:
        self.assertEqual(EXACT_EB_T_N3_14[4], 1)
        self.assertEqual(EXACT_EB_C_N3_14[4], 1)
        self.assertEqual(EXACT_EB_T_N3_14[5], 0)
        self.assertEqual(EXACT_EB_C_N3_14[5], 0)
        r0 = verify_bridge_star_closed_form(0)
        self.assertGreater(r0["delta_E"], 0.13)

    def test_bridge_star_c4_infinite_family_k1_to_k20(self) -> None:
        for k in [1, 2, 3, 4, 5, 8, 12, 20]:
            r = verify_bridge_star_closed_form(k)
            self.assertEqual(r["n"], k + 5)
            self.assertLess(r["analytic_err"], 1e-11)
            self.assertLess(r["delta_E"], -0.35)

    def test_partition_totals_and_zero_dollar_opsec(self) -> None:
        self.assertEqual(sum(EXACT_A000055_N3_14.values()), 5445)
        self.assertEqual(sum(EXACT_EB_T_N3_14.values()), 2412)
        self.assertEqual(sum(EXACT_EB_C_N3_14.values()), 5563)
        mod_path = pathlib.Path(__file__).resolve().parents[1] / "tools" / "k10_huckel_energy_braess_trees.py"
        text = mod_path.read_text(encoding="utf-8")
        self.assertEqual(text.count(chr(36)), 0)


if __name__ == "__main__":
    unittest.main()
