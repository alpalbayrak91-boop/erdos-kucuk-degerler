#!/usr/bin/env python3
"""Unit tests for COI=0 Carbon verification of OEIS-81036-BCB46C-1 and Z/p^k Z closed forms."""

import hashlib
import json
import pathlib
import sys
import unittest

CUR_DIR = pathlib.Path(__file__).resolve().parent
for cand_dir in [CUR_DIR, CUR_DIR.parent / "tools", CUR_DIR.parent / "konu4_arge"]:
    if cand_dir.exists() and str(cand_dir) not in sys.path:
        sys.path.insert(0, str(cand_dir))

import coi0_carbon_affmagma_pk_verify_20261218 as verifier


class TestCoi0CarbonAffMagmaPk(unittest.TestCase):
    def test_01_hygiene_and_sha256_contract(self):
        verifier.self_hygiene_check(verifier.__file__)
        verifier.self_hygiene_check(__file__)
        sha20 = hashlib.sha256(
            json.dumps(verifier.EXPECTED_M_AFF_20, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        self.assertEqual(sha20, verifier.EXPECTED_SHA256_20)

    def test_02_bruteforce_vs_cleanroom_n1_to_6(self):
        for n in range(1, 7):
            self.assertEqual(
                verifier.m_aff_bruteforce_sn(n),
                verifier.compute_m_aff_cleanroom(n),
            )
            self.assertEqual(verifier.compute_m_aff_cleanroom(n), verifier.EXPECTED_M_AFF_20[n - 1])

    def test_03_cleanroom_n7_to_12(self):
        for n in range(7, 13):
            self.assertEqual(verifier.compute_m_aff_cleanroom(n), verifier.EXPECTED_M_AFF_20[n - 1])

    def test_04_odd_prime_p1_p2_p3_closed_forms(self):
        for p, exp_val in [(3, 12), (5, 28), (7, 52), (11, 120), (13, 170), (17, 284), (19, 356), (23, 516)]:
            self.assertEqual(verifier.closed_form_odd_prime(p), exp_val)
        for p, exp_sq in [(3, 83), (5, 563), (7, 2171), (11, 13563), (13, 26719), (17, 79195), (19, 124195)]:
            self.assertEqual(verifier.closed_form_odd_prime_sq(p), exp_sq)
        for p, exp_cb in [(3, 634), (5, 13578), (7, 105090)]:
            self.assertEqual(verifier.closed_form_odd_prime_cube(p), exp_cb)

    def test_05_border_cycle_telescoping_square_law(self):
        for p in [3, 5, 7]:
            self.assertEqual(verifier.count_border_cell_2j_le_k(p, 2, 1), p * p)
        self.assertEqual(verifier.count_border_cell_2j_le_k(2, 3, 1), 11)
        self.assertEqual(verifier.count_border_cell_2j_le_k(2, 4, 2), 17)
        self.assertEqual(verifier.count_border_cell_2j_le_k(3, 3, 1), 62)

    def test_06_interior_nilpotent_closed_form(self):
        int_pow2 = []
        for k in range(1, 7):
            s = sum(
                verifier.closed_form_interior_cell(2, k, i, j)
                for i in range(1, k + 1)
                for j in range(1, k + 1)
            )
            int_pow2.append(s)
        self.assertEqual(int_pow2, [1, 4, 10, 26, 76, 264])
        int_pow3 = [
            sum(
                verifier.closed_form_interior_cell(3, k, i, j)
                for i in range(1, k + 1)
                for j in range(1, k + 1)
            )
            for k in range(1, 5)
        ]
        self.assertEqual(int_pow3, [1, 5, 23, 153])


if __name__ == "__main__":
    unittest.main()
