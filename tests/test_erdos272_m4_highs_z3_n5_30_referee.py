#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for erdos272_m4_highs_z3_n5_30_referee.py (COI=0 referee for M_4)."""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys
import unittest

HERE = pathlib.Path(__file__).resolve().parent
REPO_ROOT = HERE.parent
for cand in (REPO_ROOT / "tools", HERE):
    if cand.exists() and str(cand) not in sys.path:
        sys.path.insert(0, str(cand))

import erdos272_m4_highs_z3_n5_30_referee as ref  # noqa: E402


def _make_0based_split(n: int, z1: int, q1: tuple[int, ...]) -> tuple[int, list[int], list[int]]:
    z0 = z1 - 1
    q0 = sorted(x - 1 for x in q1)
    qset = set(q0) | {z0}
    c0 = [i for i in range(n) if i not in qset]
    return z0, q0, c0


class Erdos272M4HighsZ3RefereeTest(unittest.TestCase):
    def test_n6_triplet_agreement_bnb_highs_z3(self) -> None:
        z0, q0, c0 = _make_0based_split(6, 3, (1,))
        cands = ref.generate_ap_candidates_bitmask(6, z0, q0, c0)
        bnb_val, bnb_w = ref.solve_max_clique_bitset_bnb(cands)
        fam_bnb = [ref.mask_to_1based_list(m) for m in bnb_w]
        self.assertEqual(ref.verify_witness_1based(6, 3, [1], fam_bnb)["card_g"], bnb_val)
        if ref.HAS_SCIPY:
            highs_val, highs_w = ref.solve_max_clique_highs_milp(cands)
            self.assertEqual(bnb_val, highs_val)
            fam_h = [ref.mask_to_1based_list(m) for m in highs_w]
            self.assertEqual(ref.verify_witness_1based(6, 3, [1], fam_h)["card_g"], bnb_val)
        if ref.HAS_Z3:
            self.assertEqual(bnb_val, ref.solve_max_clique_z3_maxsmt(cands))

        z0_opt, q0_opt, c0_opt = _make_0based_split(6, 3, (4,))
        cands_opt = ref.generate_ap_candidates_bitmask(6, z0_opt, q0_opt, c0_opt)
        opt_bnb, opt_w = ref.solve_max_clique_bitset_bnb(cands_opt)
        self.assertEqual(opt_bnb, 9)
        fam_opt = [ref.mask_to_1based_list(m) for m in opt_w]
        self.assertEqual(ref.verify_witness_1based(6, 3, [4], fam_opt)["card_g"], 9)
        if ref.HAS_SCIPY:
            opt_highs, _ = ref.solve_max_clique_highs_milp(cands_opt)
            self.assertEqual(opt_highs, 9)
        if ref.HAS_Z3:
            self.assertEqual(ref.solve_max_clique_z3_maxsmt(cands_opt), 9)

    def test_n9_and_n17_sharp_regime_transition_and_n30_extension(self) -> None:
        z0_9, q0_9, c0_9 = _make_0based_split(9, 5, (1, 2, 4, 7))
        cands9 = ref.generate_ap_candidates_bitmask(9, z0_9, q0_9, c0_9)
        val9_bnb, w9_bnb = ref.solve_max_clique_bitset_bnb(cands9)
        self.assertEqual(val9_bnb, 33)
        fam9 = [ref.mask_to_1based_list(m) for m in w9_bnb]
        self.assertEqual(ref.verify_witness_1based(9, 5, [1, 2, 4, 7], fam9)["card_g"], 33)
        if ref.HAS_SCIPY:
            val9_h, _ = ref.solve_max_clique_highs_milp(cands9)
            self.assertEqual(val9_h, 33)

        z17, q17, fam17 = ref.construct_n17_witness()
        self.assertEqual(ref.verify_witness_1based(17, z17, q17, fam17)["card_g"], 134)
        q18, fam18 = ref.step_extend_1based(17, z17, q17, fam17)
        self.assertEqual(ref.verify_witness_1based(18, z17, q18, fam18)["card_g"], 151)

    def test_certificate_json_integrity_and_sha256(self) -> None:
        cert_path = REPO_ROOT / "data" / "erdos272_m4_highs_z3_n5_30_certificate.json"
        data = json.loads(cert_path.read_text(encoding="utf-8"))
        self.assertEqual(data["coi"], 0)
        self.assertEqual(data["offset"], 5)
        self.assertEqual(data["m4_5_to_20"], ref.CLAIMED_M4_5_TO_20)
        self.assertEqual(data["m4_5_to_30"], ref.EXTENDED_M4_5_TO_30)
        self.assertEqual(
            data["m4_5_to_20_canonical_sha256"],
            "ecc6a88a533fed87769d197bfc4878c21a2cce0ddf6b094a6336c9b8ea768ade",
        )
        self.assertEqual(
            data["m4_5_to_30_canonical_sha256"],
            "b948c125e9577e1c05641a325967418209905a089cbd27f0aadcb3e327248ac3",
        )
        self.assertEqual(
            data["script_sha256"],
            hashlib.sha256((REPO_ROOT / "tools" / "erdos272_m4_highs_z3_n5_30_referee.py").read_bytes()).hexdigest(),
        )
        surv = data["n9_to_16_highs_survivor_certificate"]
        self.assertTrue(surv["all_survivors_le_choose2_minus_3"])
        self.assertEqual(surv["min_deficit_on_survivors"], 3)
        self.assertEqual(surv["certified_survivors_solved_by_highs_milp"], 40)


if __name__ == "__main__":
    unittest.main()
