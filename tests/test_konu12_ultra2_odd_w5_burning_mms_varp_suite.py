"""
SPDX-License-Identifier: MIT
Unit tests for KONU-12 Dalga-12 (ultra-2, COI=0) verification & audit suite.
Compatible with both `python3 -O -W error -m unittest -v` and `pytest -W error`.
"""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.konu12_ultra2_odd_w5_burning_mms_varp_suite import (  # noqa: E402
    KE_ODD_P,
    KE_ODD_Q,
    KE_ODD_REDUCED_25,
    MOB_ODD_P,
    MOB_ODD_Q,
    MOB_ODD_REDUCED_25,
    P5_WITNESS_8,
    P6_WITNESS_9,
    audit_bootstrap_grid_burning_blg_8b0ce6d0,
    audit_online_mms_fair_division_blg_098fbfd5,
    audit_varp_neural_fragility_blg_12e178b1,
    expand_rational_ogf,
    ke_odd_w5_closed_form,
    mob_odd_w5_closed_form,
    simulate_grid_burning,
    verify_odd_width5_nonorientable_percolation,
)


class TestKonu12Dalga12Suite(unittest.TestCase):
    def test_odd_width5_ogfs_closed_forms_and_wavefronts(self) -> None:
        res = verify_odd_width5_nonorientable_percolation()
        self.assertTrue(res["small_bruteforce_verified"])
        self.assertTrue(res["wavefront_trichotomy_verified"])
        self.assertEqual(expand_rational_ogf(KE_ODD_P, KE_ODD_Q, 25), list(KE_ODD_REDUCED_25))
        self.assertEqual(expand_rational_ogf(MOB_ODD_P, MOB_ODD_Q, 25), list(MOB_ODD_REDUCED_25))
        for m in range(1, 31):
            if m <= 25:
                self.assertEqual(ke_odd_w5_closed_form(m), KE_ODD_REDUCED_25[m - 1])
                self.assertEqual(mob_odd_w5_closed_form(m), MOB_ODD_REDUCED_25[m - 1])
            else:
                self.assertGreater(ke_odd_w5_closed_form(m), mob_odd_w5_closed_form(m))

    def test_bootstrap_grid_burning_p5_p6_and_4k1_closure(self) -> None:
        res = audit_bootstrap_grid_burning_blg_8b0ce6d0()
        self.assertEqual(res["exact_Pn_x_Pn_1_to_6"], [1, 3, 5, 6, 8, 9])
        ok5, cnt5 = simulate_grid_burning(5, P5_WITNESS_8)
        self.assertTrue(ok5)
        self.assertEqual(cnt5, 25)
        ok6, cnt6 = simulate_grid_burning(6, P6_WITNESS_9)
        self.assertTrue(ok6)
        self.assertEqual(cnt6, 36)

    def test_online_mms_overflow_fix_and_chores_dichotomy(self) -> None:
        res = audit_online_mms_fair_division_blg_098fbfd5()
        self.assertTrue(res["overflow_bug_in_original"])
        self.assertTrue(res["chores_line101_buggy_crashed"])
        self.assertLessEqual(max(res["chores_repaired_costs"][:3]), res["chores_bound_b"] + 1e-6)

    def test_varp_dc_collapse_and_resonance_inversion(self) -> None:
        res = audit_varp_neural_fragility_blg_12e178b1()
        self.assertTrue(res["original_omega_star_all_zero"])
        self.assertAlmostEqual(res["oscillatory_spearman_var3_vs_var1"], -1.0, places=6)
        self.assertLess(res["oscillatory_var3_fragility"][0], 0.08)
        self.assertGreater(res["oscillatory_yw_var1_fragility"][0], max(res["oscillatory_yw_var1_fragility"][1:]))

    def test_source_hygiene_zero_forbidden_tokens(self) -> None:
        for rel in (
            "formal/Konu12OddWidth5PercolationBurningMmsVarp.lean",
            "tools/konu12_ultra2_odd_w5_burning_mms_varp_suite.py",
            "tests/test_konu12_ultra2_odd_w5_burning_mms_varp_suite.py",
        ):
            text = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Literal currency char found in {rel}")
            self.assertNotIn("/" + "home/", text, f"Host path leaked in {rel}")
        lean_text = (ROOT / "formal/Konu12OddWidth5PercolationBurningMmsVarp.lean").read_text(encoding="utf-8")
        for tok in ("sorry", "decide", "Classical", "axiom "):
            self.assertNotIn(tok, lean_text, f"Forbidden Lean token {tok!r} found")


if __name__ == "__main__":
    unittest.main()
