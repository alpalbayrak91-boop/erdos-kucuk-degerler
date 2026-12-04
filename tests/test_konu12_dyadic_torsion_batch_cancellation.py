"""Unit tests for Exact 2-Adic Shell Zero-Sum & Odd-Weight Cofactor-2^r Batch Cancellation."""

from __future__ import annotations

import pathlib
import unittest

from tools.konu12_dyadic_torsion_batch_cancellation import (
    build_certificate_bundle,
    dyadic_torsion_batch_gate_bps,
    exact_a_r_closed_form,
    exact_a_r_subset_dp,
    exact_bruteforce_and_coset_law_audit,
    exact_w_r_character_dp,
    exact_w_r_closed_form,
    mixed_batch_universal_order2_count,
)


class TestKonu12DyadicTorsionBatchCancellation(unittest.TestCase):
    def test_ed25519_a3_and_a2_a4_subset_dp_parity(self) -> None:
        for r, horizon in ((1, 14), (2, 14), (3, 14), (4, 11)):
            dp_vals = exact_a_r_subset_dp(r, horizon)
            closed_vals = [exact_a_r_closed_form(r, n) for n in range(1, horizon + 1)]
            self.assertEqual(dp_vals, closed_vals)

        a3_first10 = [exact_a_r_closed_form(3, n) for n in range(1, 11)]
        self.assertEqual(
            a3_first10,
            [0, 21, 156, 1161, 8280, 58461, 410676, 2879121, 20166960, 141208101],
        )
        a4_first8 = [exact_a_r_closed_form(4, n) for n in range(1, 9)]
        self.assertEqual(
            a4_first8,
            [0, 85, 1500, 24073, 371160, 5636125, 85016820, 1278559633],
        )

    def test_w_r_character_dp_vs_closed_form(self) -> None:
        for r in range(1, 6):
            dp_w = exact_w_r_character_dp(r, 12)
            closed_w = [exact_w_r_closed_form(r, n) for n in range(1, 13)]
            self.assertEqual(dp_w, closed_w)

    def test_bruteforce_and_coset_uniformity_law(self) -> None:
        for r, max_n in ((2, 5), (3, 4), (4, 3)):
            for n in range(1, max_n + 1):
                audit = exact_bruteforce_and_coset_law_audit(r, n)
                self.assertEqual(audit["coset_law_mismatches"], 0)
                self.assertEqual(audit["a_r_n"], exact_a_r_closed_form(r, n))
                self.assertEqual(audit["w_r_n"], exact_w_r_closed_form(r, n))
                expected_univ = 1 if (n % 2 == 0) else 0
                self.assertEqual(audit["universal_all_nonzero"], expected_univ)

    def test_mixed_batch_universal_order2_count(self) -> None:
        self.assertEqual(
            [mixed_batch_universal_order2_count(n) for n in range(1, 8)],
            [0, 1, 3, 7, 15, 31, 63],
        )

    def test_pure_ast_gate_invariants_and_supermodularity(self) -> None:
        self.assertEqual(dyadic_torsion_batch_gate_bps.__code__.co_names, ())
        self.assertEqual(dyadic_torsion_batch_gate_bps(True, 156, 1161, 2688, 1, 1), -35000)
        self.assertEqual(dyadic_torsion_batch_gate_bps(-1, 156, 1161, 2688, 1, 1), -31000)
        self.assertEqual(dyadic_torsion_batch_gate_bps(20, 156, 1161, 2688, 1, 1), -29000)
        self.assertEqual(dyadic_torsion_batch_gate_bps(21, 156, 1161, 2688, 0, 1), -29000)
        s11 = dyadic_torsion_batch_gate_bps(21, 156, 1161, 2688, 1, 1)
        s12 = dyadic_torsion_batch_gate_bps(21, 156, 1161, 2688, 1, 2)
        s21 = dyadic_torsion_batch_gate_bps(21, 156, 1161, 2688, 2, 1)
        s22 = dyadic_torsion_batch_gate_bps(21, 156, 1161, 2688, 2, 2)
        self.assertEqual(s11, 10030)
        self.assertEqual(s22 - s21 - s12 + s11, 4)

    def test_bundle_and_opsec_cleanliness(self) -> None:
        bundle = build_certificate_bundle()
        self.assertEqual(bundle["canonical_gate_bps"], 10030)
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        targets = [
            repo_root / "tools" / "konu12_dyadic_torsion_batch_cancellation.py",
            repo_root / "tests" / "test_konu12_dyadic_torsion_batch_cancellation.py",
            repo_root / "formal" / "Konu12DyadicTorsionShellZeroSumSoundness.lean",
        ]
        dollar = chr(36)
        sor_tok = "sor" + "ry"
        for path in targets:
            self.assertTrue(path.is_file(), str(path))
            txt = path.read_text(encoding="utf-8")
            self.assertNotIn(dollar, txt)
            self.assertNotIn(sor_tok, txt.lower())


if __name__ == "__main__":
    unittest.main()
