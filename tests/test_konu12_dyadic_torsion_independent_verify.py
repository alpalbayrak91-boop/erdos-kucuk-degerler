"""Unit tests for independent Z/2^r Z Fourier, transfer-matrix, and OGF verification."""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.konu12_dyadic_torsion_independent_verify import (
    canonical_terms_sha256,
    closed_form_a,
    closed_form_w,
    fourier_character_a_w,
    ogf_recurrence_a,
    run_full_independent_verification,
    transfer_matrix_a,
    verify_ramanujan_character_table,
)


class TestKonu12DyadicTorsionIndependentVerify(unittest.TestCase):
    def test_ramanujan_unit_sums_match_roots_of_unity(self) -> None:
        for r in (2, 3, 4):
            verify_ramanujan_character_table(r)

    def test_four_methods_agree_n1_to_n20(self) -> None:
        for r in (2, 3, 4):
            a_f, w_f = fourier_character_a_w(r, 20)
            a_t = transfer_matrix_a(r, 20)
            a_g, _, _ = ogf_recurrence_a(r, 20)
            a_c = closed_form_a(r, 20)
            w_c = closed_form_w(r, 20)
            self.assertEqual(a_f, a_t)
            self.assertEqual(a_f, a_g)
            self.assertEqual(a_f, a_c)
            self.assertEqual(w_f, w_c)

    def test_oeis_candidates_exact_terms_and_sha256(self) -> None:
        a3_expected_10 = [0, 21, 156, 1161, 8280, 58461, 410676, 2879121, 20166960, 141208101]
        a4_expected_10 = [0, 85, 1500, 24073, 371160, 5636125, 85016820, 1278559633, 19201493040, 288183928165]

        a3, _ = fourier_character_a_w(3, 20)
        a4, _ = fourier_character_a_w(4, 20)

        self.assertEqual(a3[:10], a3_expected_10)
        self.assertEqual(a4[:10], a4_expected_10)
        self.assertEqual(a3[19], 39896131405413801)
        self.assertEqual(a4[19], 166262796607847651747113)

        self.assertEqual(
            canonical_terms_sha256(a3[:10]),
            "c988e84ab15ac415fabaa1a3141aaa193e96793c8d812c9718541123267f2a0f",
        )
        self.assertEqual(
            canonical_terms_sha256(a4[:10]),
            "4c751ed613f3a2612af12dbae3b5440bd288cc207c92d35d3674f1156e0edf8a",
        )

    def test_ogf_polynomials(self) -> None:
        _, p3, q3 = ogf_recurrence_a(3, 10)
        _, p4, q4 = ogf_recurrence_a(4, 10)
        self.assertEqual(p3, [0, 0, 21, -54, 21])
        self.assertEqual(q3, [1, -10, 20, 10, -21])
        self.assertEqual(p4, [0, 0, 85, -625, 1023, -315])
        self.assertEqual(q4, [1, -25, 170, -290, -171, 315])

    def test_full_bundle_runner(self) -> None:
        bundle = run_full_independent_verification(20)
        self.assertEqual(bundle["max_n"], 20)
        self.assertIn("r=3", bundle["results"])
        self.assertIn("r=4", bundle["results"])


if __name__ == "__main__":
    unittest.main()
