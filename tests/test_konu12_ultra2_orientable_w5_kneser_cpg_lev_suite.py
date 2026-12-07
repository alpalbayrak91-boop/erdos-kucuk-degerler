"""
SPDX-License-Identifier: MIT
Unit tests for KONU-12 Dalga-13 (ultra-2, COI=0) verification & audit suite.
Compatible with both `python3 -O -W error -m unittest -v` and `pytest -W error`.
"""

from __future__ import annotations

from fractions import Fraction
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.konu12_ultra2_orientable_w5_kneser_cpg_lev_suite import (  # noqa: E402
    C_CPG_20,
    CYL_EVEN_L_25,
    CYL_EVEN_P,
    CYL_EVEN_Q,
    CYL_ODD_L_25,
    CYL_ODD_P,
    CYL_ODD_Q,
    DELTA_KT_2L_15,
    DELTA_KT_P,
    DELTA_KT_Q,
    L_CPG_20,
    TORUS_EVEN_5L_25,
    TORUS_EVEN_P,
    TORUS_EVEN_Q,
    TORUS_ODD_10L_25,
    TORUS_ODD_P,
    TORUS_ODD_Q,
    audit_coprime_prime_gap_ep26279,
    audit_kneser_nontame_lly_ep26268,
    audit_wang_lev_sumset_ep26233,
    delta_kt_w5_closed_form,
    expand_rational_ogf,
    kneser_3km1_lly_closed_form,
    torus_odd_w5_closed_form,
    verify_orientable_width5_spectrum,
    wang_z4d_closed_form_metrics,
)


class TestKonu12Dalga13Suite(unittest.TestCase):
    def test_orientable_width5_ogfs_closed_forms_and_soliton_cancellation(self) -> None:
        res = verify_orientable_width5_spectrum()
        self.assertTrue(res["small_bruteforce_verified"])
        self.assertTrue(res["all_four_orientable_ogfs_verified"])
        self.assertTrue(res["even_torus_square_spectrum_verified"])
        self.assertTrue(res["klein_torus_5m_soliton_cancelled"])
        self.assertEqual(expand_rational_ogf(TORUS_ODD_P, TORUS_ODD_Q, 25), list(TORUS_ODD_10L_25))
        self.assertEqual(expand_rational_ogf(TORUS_EVEN_P, TORUS_EVEN_Q, 25), list(TORUS_EVEN_5L_25))
        self.assertEqual(expand_rational_ogf(CYL_EVEN_P, CYL_EVEN_Q, 25), list(CYL_EVEN_L_25))
        self.assertEqual(expand_rational_ogf(CYL_ODD_P, CYL_ODD_Q, 25), list(CYL_ODD_L_25))
        self.assertEqual(expand_rational_ogf(DELTA_KT_P, DELTA_KT_Q, 15), list(DELTA_KT_2L_15))
        for m in range(1, 26):
            self.assertEqual(torus_odd_w5_closed_form(m), TORUS_ODD_10L_25[m - 1])
        for m in range(1, 16):
            self.assertEqual(delta_kt_w5_closed_form(m), DELTA_KT_2L_15[m - 1])

    def test_audit1_kneser_nontame_lly_refutation_and_central_binomial_law(self) -> None:
        res = audit_kneser_nontame_lly_ep26268()
        self.assertTrue(res["conjecture_two_fifths_refuted_at_k5"])
        self.assertTrue(res["non_monotone_sawtooth_at_k6"])
        self.assertEqual(kneser_3km1_lly_closed_form(3, 1), Fraction(2, 5))
        self.assertEqual(kneser_3km1_lly_closed_form(4, 1), Fraction(2, 5))
        self.assertEqual(kneser_3km1_lly_closed_form(5, 1), Fraction(23, 63))
        self.assertEqual(kneser_3km1_lly_closed_form(6, 1), Fraction(13, 33))
        self.assertEqual(kneser_3km1_lly_closed_form(6, 2), Fraction(4, 11))
        self.assertLess(kneser_3km1_lly_closed_form(7, 3), kneser_3km1_lly_closed_form(7, 2))

    def test_audit2_coprime_prime_gap_n20_and_bipartite_cycle_collapse(self) -> None:
        res = audit_coprime_prime_gap_ep26279()
        self.assertTrue(res["even_cycle_twin_prime_exclusion_verified"])
        self.assertEqual(L_CPG_20[13], 22874)
        self.assertEqual(L_CPG_20[19], 509559610)
        self.assertEqual(C_CPG_20[10], 12)
        self.assertEqual(C_CPG_20[11], 10)
        self.assertEqual(C_CPG_20[16], 106820)
        self.assertEqual(C_CPG_20[17], 99070)
        self.assertEqual(C_CPG_20[19], 4363760)

    def test_audit3_wang_z4d_restricted_sumset_unbounded_lev_refutation(self) -> None:
        res = audit_wang_lev_sumset_ep26233()
        self.assertTrue(res["exact_small_d_verified"])
        for d in range(3, 15):
            m = wang_z4d_closed_form_metrics(d)
            self.assertEqual(m["lev_violation_gap"], d - 2)
            self.assertEqual(m["size_A"] + m["size_B"], 4 ** d)
            self.assertEqual(m["size_restricted_sumset"], (4 ** d) - (d + 1))

    def test_source_hygiene_and_24_dalga13_theorems(self) -> None:
        for rel in (
            "formal/Konu12OrientableW5KneserCpgLev.lean",
            "tools/konu12_ultra2_orientable_w5_kneser_cpg_lev_suite.py",
            "tests/test_konu12_ultra2_orientable_w5_kneser_cpg_lev_suite.py",
            "konu12/konu12_ultra2_dalga13_yonlendirilebilir_w5_kneser_cpg_lev_rapor.md",
        ):
            text = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Literal currency char found in {rel}")
            self.assertNotIn("/" + "home/", text, f"Host path leaked in {rel}")
        lean_text = (ROOT / "formal/Konu12OrientableW5KneserCpgLev.lean").read_text(encoding="utf-8")
        for tok in ("sorry", "decide", "Classical", "axiom "):
            self.assertNotIn(tok, lean_text, f"Forbidden Lean token {tok!r} found")
        pub_thms = [
            ln for ln in lean_text.splitlines() if ln.startswith("theorem ")
        ]
        self.assertEqual(len(pub_thms), 24)


if __name__ == "__main__":
    unittest.main()
