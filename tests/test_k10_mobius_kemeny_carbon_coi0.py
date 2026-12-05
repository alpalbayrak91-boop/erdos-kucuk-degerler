"""Unit tests for clean-room Carbon COI=0 verifier of K(M_{2n})."""

from fractions import Fraction
import unittest

from tools.k10_mobius_kemeny_carbon_coi0_verifier import (
    CLAIMED_DEN_ALL,
    CLAIMED_NUM_ALL,
    build_circulant_mobius_adjacency,
    build_two_rail_mobius_adjacency,
    chebyshev_tu_at_2,
    exact_reduced_denominator_law,
    kemeny_engine_a_faddeev_leverrier,
    kemeny_engine_b_bareiss_minors,
    kemeny_engine_c_quotient_ring_xgcd,
    run_verification,
)


class TestMobiusKemenyCarbonCoi0(unittest.TestCase):
    def test_labeled_adjacency_identity(self) -> None:
        for n in range(3, 18):
            self.assertEqual(
                build_two_rail_mobius_adjacency(n),
                build_circulant_mobius_adjacency(n),
            )

    def test_three_independent_engines_agree(self) -> None:
        for n in range(3, 11):
            ka, tau_a = kemeny_engine_a_faddeev_leverrier(build_two_rail_mobius_adjacency(n))
            kb, tau_b = kemeny_engine_b_bareiss_minors(n)
            kc, _ = kemeny_engine_c_quotient_ring_xgcd(n)
            self.assertEqual(ka, kb)
            self.assertEqual(kb, kc)
            self.assertEqual(tau_a, tau_b)

    def test_claimed_sequences_n3_to_20(self) -> None:
        res = run_verification()
        self.assertEqual(res["status"], "ALL_CARBON_COI0_CHECKS_PASSED")
        self.assertEqual(tuple(res["numerators_n3_20"]), CLAIMED_NUM_ALL)
        self.assertEqual(tuple(res["denominators_n3_20"]), CLAIMED_DEN_ALL)

    def test_n9_and_n15_denominator_drops(self) -> None:
        t_vals, u_prev = chebyshev_tu_at_2(25)
        k9, _ = kemeny_engine_c_quotient_ring_xgcd(9)
        k15, _ = kemeny_engine_c_quotient_ring_xgcd(15)
        self.assertEqual(k9, Fraction(945, 34))
        self.assertEqual(k15, Fraction(365787, 5302))
        self.assertEqual(exact_reduced_denominator_law(9, t_vals, u_prev), 34)
        self.assertEqual(exact_reduced_denominator_law(15, t_vals, u_prev), 5302)


if __name__ == "__main__":
    unittest.main()
