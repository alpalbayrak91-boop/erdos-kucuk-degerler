"""Unit tests for tools/eq13102_issue1533_verifier.py (Issue #1533)."""

import os
import random
import unittest

import tools.eq13102_issue1533_verifier as verifier
from tools.eq13102_issue1533_verifier import (
    first_counterexample_e13102,
    first_counterexample_e33273,
    flip_table,
    generate_latin_squares,
    is_latin_square,
    is_left_surjective,
    linear_magma_table,
    run_full_verification,
    satisfies_e13102,
    satisfies_e33273,
    scan_all_magmas,
    scan_linear_magmas,
    scan_n3_left_surjective,
    scan_n4_latin_and_left_surjective,
    scan_n5_latin_sample,
    verify_duality_suite,
)


class TestEq13102Issue1533Verifier(unittest.TestCase):
    def test_flip_table_involution(self) -> None:
        table = [[0, 2, 1], [1, 0, 2], [2, 1, 0]]
        flipped = flip_table(table)
        self.assertEqual(flipped, [[0, 1, 2], [2, 0, 1], [1, 2, 0]])
        self.assertEqual(flip_table(flipped), table)

    def test_trivial_n1_model(self) -> None:
        trivial = [[0]]
        self.assertTrue(satisfies_e13102(trivial))
        self.assertTrue(satisfies_e33273(trivial))
        self.assertIsNone(first_counterexample_e13102(trivial))
        self.assertIsNone(first_counterexample_e33273(trivial))
        res = scan_all_magmas(1)
        self.assertEqual(res["total_magmas"], 1)
        self.assertEqual(res["e13102_models"], 1)
        self.assertEqual(res["e33273_models"], 1)
        self.assertEqual(res["duality_mismatches"], 0)

    def test_exhaustive_n2_no_models(self) -> None:
        res = scan_all_magmas(2)
        self.assertEqual(res["total_magmas"], 16)
        self.assertEqual(res["e13102_models"], 0)
        self.assertEqual(res["e33273_models"], 0)
        self.assertEqual(res["duality_mismatches"], 0)

    def test_exhaustive_n3_left_surjective_no_models(self) -> None:
        res = scan_n3_left_surjective()
        self.assertEqual(res["left_surjective_checked"], 216)
        self.assertEqual(res["latin_squares_subset"], 12)
        self.assertEqual(res["e13102_models"], 0)
        self.assertEqual(res["e33273_models_on_left_surj"], 0)
        self.assertEqual(res["e33273_models_on_right_surj"], 0)

    def test_n4_all_latin_squares_and_sample(self) -> None:
        squares = generate_latin_squares(4)
        self.assertEqual(len(squares), 576)
        self.assertTrue(all(is_latin_square(sq) and is_left_surjective(sq) for sq in squares))
        res = scan_n4_latin_and_left_surjective(left_surjective_sample_size=200, seed=1533)
        self.assertEqual(res["latin_squares_exhaustive_checked"], 576)
        self.assertEqual(res["e13102_latin_models"], 0)
        self.assertEqual(res["e33273_latin_models"], 0)
        self.assertEqual(res["e13102_left_surj_models"], 0)
        self.assertEqual(res["e33273_left_surj_models"], 0)

    def test_n5_latin_sample_no_models(self) -> None:
        res = scan_n5_latin_sample(random_sample_size=300, seed=1533)
        self.assertEqual(res["structured_latin_checked"], 240)
        self.assertEqual(res["random_latin_checked"], 300)
        self.assertEqual(res["total_latin_checked"], 540)
        self.assertEqual(res["e13102_models"], 0)
        self.assertEqual(res["e33273_models"], 0)

    def test_linear_magmas_m2_to_17_no_models(self) -> None:
        res = scan_linear_magmas(2, 17)
        self.assertEqual(res["total_triples_checked"], 23408)
        self.assertEqual(res["total_e13102_models"], 0)
        self.assertEqual(res["total_e33273_models"], 0)
        for entry in res["per_modulus"]:
            self.assertEqual(entry["pass_c1_c2_c3"], 0)
            self.assertEqual(entry["e13102_models"], 0)
            self.assertEqual(entry["e33273_models"], 0)
        self.assertIn("2=1 (mod m)", res["contradiction"])

    def test_duality_property_systematic_and_random(self) -> None:
        res = verify_duality_suite(random_count=300, seed=1533)
        self.assertEqual(res["tables_checked"], 1 + 16 + 216 + 300)
        self.assertEqual(res["mismatches"], 0)
        rng = random.Random(2026)
        for _ in range(50):
            t = [[rng.randrange(4) for _ in range(4)] for _ in range(4)]
            self.assertEqual(satisfies_e13102(flip_table(t)), satisfies_e33273(t))
            self.assertEqual(satisfies_e33273(flip_table(t)), satisfies_e13102(t))

    def test_counterexample_witness_consistency(self) -> None:
        t = linear_magma_table(5, 4, 1, 0)
        ce1 = first_counterexample_e13102(t)
        ce2 = first_counterexample_e33273(t)
        self.assertIsNotNone(ce1)
        self.assertIsNotNone(ce2)
        x, y, z, rhs = ce1
        self.assertNotEqual(rhs, x)
        self.assertEqual(t[y][t[t[z][t[x][t[x][z]]]][y]], rhs)
        x2, y2, z2, rhs2 = ce2
        self.assertNotEqual(rhs2, x2)
        self.assertEqual(t[t[y2][t[t[t[z2][x2]][x2]][z2]]][y2], rhs2)

    def test_full_verification_report_shape(self) -> None:
        rep = run_full_verification()
        self.assertEqual(rep["issue"], "teorth/equational_theories#1533")
        self.assertEqual(rep["n1_exhaustive"]["e13102_models"], 1)
        self.assertEqual(rep["n2_exhaustive"]["e13102_models"], 0)
        self.assertEqual(rep["n3_left_surjective_exhaustive"]["e13102_models"], 0)
        self.assertEqual(rep["n4_latin_and_left_surjective"]["e13102_latin_models"], 0)
        self.assertEqual(rep["n5_latin_sample"]["e13102_models"], 0)
        self.assertEqual(rep["linear_magmas_m2_to_17"]["total_e13102_models"], 0)
        self.assertEqual(rep["duality_suite"]["mismatches"], 0)

    def test_opsec_no_dollar_sign(self) -> None:
        for mod_file in (getattr(verifier, "__file__", None), globals().get("__file__")):
            if mod_file and os.path.isfile(mod_file):
                with open(mod_file, "r", encoding="utf-8") as fh:
                    self.assertNotIn(chr(36), fh.read())


if __name__ == "__main__":
    unittest.main(verbosity=2)
