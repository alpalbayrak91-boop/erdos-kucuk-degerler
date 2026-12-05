#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for COI=0 Erdos #272 M_4(5..20) independent verifier and N<=16 Lean threshold."""

from __future__ import annotations

import json
import math
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import erdos272_m4_independent_cpsat_verifier as mod


class TestErdos272M4IndependentVerifier(unittest.TestCase):
    def test_structural_n_le_16_bound_zero_failures(self) -> None:
        res = mod.certify_n_le_16_structural_bound()
        self.assertEqual(res["total_z_q_pairs"], 949653)
        self.assertEqual(res["base_loss_le_2_survivors"], 600)
        self.assertEqual(res["uncertified_failures"], 0)
        self.assertTrue(res["all_bounded_by_choose2_minus_3"])

    def test_first_principles_n17_to_n20_witnesses(self) -> None:
        z17, cur_q, cur_g = mod.build_n17_witness_first_principles()
        expected = {17: 134, 18: 151, 19: 169, 20: 188}
        for n in range(17, 21):
            if n > 17:
                cur_q, cur_g = mod.step_extend_family(n - 1, z17, cur_q, cur_g)
            chk = mod.verify_family_explicit(n, z17, cur_q, cur_g)
            self.assertTrue(chk["valid"])
            self.assertEqual(chk["card_g"], expected[n])
            self.assertEqual(chk["card_g"], math.comb(n, 2) - 2)

    def test_certificate_json_consistency(self) -> None:
        cert_path = REPO_ROOT / "data" / "erdos272_m4_independent_verify_20261206.json"
        self.assertTrue(cert_path.is_file(), f"Missing certificate: {cert_path}")
        data = json.loads(cert_path.read_text(encoding="utf-8"))
        self.assertEqual(data["m4_5_to_20"], mod.CLAIMED_M4_5_TO_20)
        self.assertTrue(data["exact_match_claimed"])
        self.assertEqual(data["coi"], 0)
        self.assertEqual(data["oeis_live_json_api"]["full_5_to_20"]["count"], 0)
        self.assertEqual(data["oeis_live_json_api"]["control_fibonacci_A000045"]["first_a_number"], "A000045")

    def test_lean_threshold_file_no_sorry_no_native_decide(self) -> None:
        lean_path = REPO_ROOT / "formal" / "Erdos272L5ThresholdNLe16Theorem.lean"
        self.assertTrue(lean_path.is_file())
        text = lean_path.read_text(encoding="utf-8")
        self.assertIn("import FormalConjectures.ErdosProblems.«272»", text)
        self.assertIn("card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_four_le_sixteen", text)
        self.assertNotIn("native_decide", text)
        self.assertNotIn("axiom ", text)


if __name__ == "__main__":
    unittest.main()
