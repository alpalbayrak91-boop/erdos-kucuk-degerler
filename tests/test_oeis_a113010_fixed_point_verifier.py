# SPDX-License-Identifier: MIT
"""Unit tests for tools.oeis_a113010_fixed_point_verifier."""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT_DIR = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from tools.oeis_a113010_fixed_point_verifier import (
    A113010_CANONICAL_0_TO_58,
    a113010_conventional,
    a113010_lean,
    admissible_exponents_for_digit_length,
    digit_sum_base10,
    digits_base10,
    generate_admissible_digit_lengths,
    generate_self_digit_length_powers,
    lean_reflective_bracket,
    run_defect_census,
    trailing_zero_collapse_defect,
)


class TestOeisA113010FixedPointVerifier(unittest.TestCase):
    def test_canonical_terms_and_zero_boundary_equivalence(self) -> None:
        self.assertEqual(len(A113010_CANONICAL_0_TO_58), 59)
        for n, expected in enumerate(A113010_CANONICAL_0_TO_58):
            self.assertEqual(a113010_lean(n), expected)
            self.assertEqual(a113010_conventional(n), expected)
        self.assertEqual(digits_base10(0), [])
        self.assertEqual(digits_base10(32), [2, 3])
        self.assertNotEqual(a113010_lean(0), 0)

    def test_direct_fixed_points_below_ten_thousand(self) -> None:
        fixed = [n for n in range(10000) if a113010_lean(n) == n]
        self.assertEqual(fixed, [1, 32])

    def test_d1_vs_d2_defect_accounting_and_bands_up_to_5000(self) -> None:
        census = run_defect_census(5000)
        self.assertEqual(census.fixed_points, (1, 32))
        self.assertEqual(census.total_pairs_from_d1, 1577)
        self.assertEqual(census.total_pairs_from_d2, 1568)
        self.assertEqual(len(census.nonpositive_from_d1), 12)
        self.assertEqual(len(census.nonpositive_from_d2), 3)
        self.assertEqual(
            [(r.d, r.s, r.defect) for r in census.nonpositive_from_d2],
            [(2, 5, 0), (10, 9, -8), (1000, 333, -332)],
        )
        self.assertEqual(sum(b.pair_count for b in census.bands), 1577)
        b_d1 = census.bands[0]
        self.assertEqual((b_d1.d_lo, b_d1.d_hi, b_d1.pair_count, b_d1.pos_pair_count), (1, 1, 9, 0))
        self.assertIsNone(b_d1.min_pos_defect_record)
        self.assertAlmostEqual(b_d1.mean_ratio_all, 7129 / 22680, places=9)

        b_3_100 = census.bands[2]
        self.assertEqual((b_3_100.pair_count, b_3_100.pos_pair_count, b_3_100.nonpos_pair_count), (63, 62, 1))
        self.assertIsNotNone(b_3_100.min_pos_defect_record)
        if b_3_100.min_pos_defect_record is not None:
            self.assertEqual(
                (
                    b_3_100.min_pos_defect_record.d,
                    b_3_100.min_pos_defect_record.s,
                    b_3_100.min_pos_defect_record.defect,
                ),
                (4, 5, 2),
            )

    def test_trailing_zero_collapse_counterexample_at_d20000_and_d60000(self) -> None:
        rec_20k = trailing_zero_collapse_defect(2, 4)
        self.assertIsNotNone(rec_20k)
        if rec_20k is not None:
            self.assertEqual((rec_20k.d, rec_20k.s, rec_20k.digit_sum, rec_20k.defect), (20000, 4650, 6157, 1507))
            val_20k = 20000 ** 4650
            self.assertEqual(len(str(val_20k)), 20000)
            self.assertEqual(digit_sum_base10(val_20k), 6157)
            self.assertLess(rec_20k.defect, 20798)

        rec_60k = trailing_zero_collapse_defect(6, 4)
        self.assertIsNotNone(rec_60k)
        if rec_60k is not None:
            self.assertEqual((rec_60k.d, rec_60k.s, rec_60k.digit_sum, rec_60k.defect), (60000, 12557, 44154, 31597))

    def test_lean_reflective_brackets_cover_2_to_250(self) -> None:
        for d in (2, 10, 17, 100, 101, 200, 250):
            bd, s_lo, k = lean_reflective_bracket(d)
            self.assertEqual(bd, d)
            self.assertLess(d ** (s_lo - 1), 10 ** (d - 1))
            self.assertLessEqual(10 ** d, d ** (s_lo + k))
            self.assertEqual(list(range(s_lo, s_lo + k)), admissible_exponents_for_digit_length(d))

    def test_associated_selfpow_and_admissible_sequences(self) -> None:
        expected_selfpow_18 = [
            1, 16, 32, 64, 243, 729, 1024, 4096, 15625, 78125,
            279936, 5764801, 16777216, 387420489, 1000000000,
            25937424601, 743008370688, 1792160394037,
        ]
        self.assertEqual(generate_self_digit_length_powers(14)[:18], expected_selfpow_18)
        expected_admissible_64 = [
            1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
            18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 37, 38, 39, 41,
            43, 45, 47, 48, 50, 52, 54, 56, 57, 59, 61, 63, 64,
        ]
        self.assertEqual(generate_admissible_digit_lengths(64), expected_admissible_64)

    def test_opsec_zero_ascii36_and_zero_host_paths(self) -> None:
        for rel in (
            "formal/OeisA113010FixedPointClassificationSoundness.lean",
            "tools/oeis_a113010_fixed_point_verifier.py",
            "tests/test_oeis_a113010_fixed_point_verifier.py",
        ):
            p = ROOT_DIR / rel
            if p.exists():
                raw = p.read_bytes()
                self.assertEqual(raw.count(36), 0, f"ASCII-36 found in {rel}")
                self.assertNotIn(b"/" + b"home/", raw, f"Host path found in {rel}")


if __name__ == "__main__":
    unittest.main()
