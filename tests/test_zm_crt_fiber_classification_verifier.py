import unittest

from tools.zm_crt_fiber_classification_verifier import (
    classify_zm,
    cyclotomic_poly,
    run_all_verifications,
    verify_crt_lift_complex,
    z6_venn_stratification,
)


class TestZmCrtFiberClassificationVerifier(unittest.TestCase):
    def test_cyclotomic_polynomials(self) -> None:
        self.assertEqual(cyclotomic_poly(6), [1, -1, 1])
        self.assertEqual(cyclotomic_poly(10), [1, -1, 1, -1, 1])
        self.assertEqual(cyclotomic_poly(12), [1, 0, -1, 0, 1])
        self.assertEqual(cyclotomic_poly(15), [1, -1, 0, 1, -1, 1, 0, -1, 1])

    def test_z6_venn_and_automatic_disjointness(self) -> None:
        z6 = z6_venn_stratification()
        self.assertEqual(z6["total_pairs"], 4096)
        self.assertEqual(z6["strict_valid_count"], 13)
        self.assertEqual(z6["strict_nonempty_count"], 12)
        self.assertEqual(z6["ov_diff"], 0)
        self.assertEqual(z6["diag_pf_bal_nonempty"], 24)
        self.assertEqual(z6["total_phi6_balanced"], 346)
        self.assertEqual(z6["aff_z6_stabilizers"], {2: 12, 12: 1})

    def test_prime_power_impossibility(self) -> None:
        for m in (1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16):
            row = classify_zm(m, compute_orbits=False)
            self.assertEqual(row["strict_ne"], 0)
            self.assertEqual(row["ov_diff"], 0)

    def test_two_q_exact_law(self) -> None:
        for q, expected_orbits in ((3, 1), (5, 2), (7, 4)):
            row = classify_zm(2 * q, compute_orbits=True)
            self.assertEqual(row["strict_ne"], 2 * ((1 << q) - 2))
            self.assertEqual(row["ov_diff"], 0)
            self.assertEqual(row["orbits_aff_x_c2"], expected_orbits)

    def test_m12_breakdown_and_equal_size_lift(self) -> None:
        row12 = classify_zm(12, compute_orbits=True)
        self.assertEqual(row12["strict_ne"], 168)
        self.assertEqual(row12["ov_diff"], 576)
        self.assertEqual(row12["orbits_aff_x_c2"], 5)
        self.assertEqual(row12["sizes"]["3,3"], 72)

        lift = verify_crt_lift_complex(12, 5, {0, 1, 4}, {2, 3, 11}, {0, 2})
        self.assertTrue(lift["balanced"])
        self.assertTrue(lift["polygon_free"])
        self.assertEqual(lift["size_lift"], 15)

        ov = verify_crt_lift_complex(12, 5, {0, 1, 4}, {0, 3, 4, 11}, {0, 1})
        self.assertTrue(ov["balanced"])
        self.assertFalse(ov["polygon_free"])

    def test_full_sequence_to_15(self) -> None:
        report = run_all_verifications(15)
        self.assertEqual(
            report["sequence_a_1_to_max"],
            [0, 0, 0, 0, 0, 12, 0, 0, 0, 60, 0, 168, 0, 252, 180],
        )


if __name__ == "__main__":
    unittest.main()
