import unittest
from tools.erdos1056_factorial_bridge_and_a060427 import (
    A060427_KNOWN_2_TO_11,
    A060427_WITNESSES_GE2,
    k_int_algebraic,
    k_int_dp,
    sieve_primes,
    verify_chain_direct,
)


class TestErdos1056BridgeAndA060427(unittest.TestCase):
    def test_dp_matches_algebraic_formula_up_to_200(self):
        for p in sieve_primes(200):
            k1_alg, k2_alg, m_fact, mult1 = k_int_algebraic(p)
            self.assertEqual(k1_alg, k_int_dp(p, min_a0=1), f"p={p} a0>=1")
            self.assertEqual(k2_alg, k_int_dp(p, min_a0=2), f"p={p} a0>=2")
            self.assertEqual(k2_alg, m_fact - 1)
            self.assertEqual(k1_alg, max(mult1, m_fact - 1))

    def test_all_a060427_witnesses_direct_product(self):
        for k, (p, bnd) in A060427_WITNESSES_GE2.items():
            self.assertEqual(p, A060427_KNOWN_2_TO_11[k])
            self.assertEqual(len(bnd) - 1, k)
            self.assertTrue(verify_chain_direct(p, bnd, min_a0=2))

    def test_a0ge1_vs_a0ge2_divergence_witnesses(self):
        # p=5: a0>=1 gives k=2 ([1,2,4]), while a0>=2 gives k=1 ([2,4])
        self.assertTrue(verify_chain_direct(5, [1, 2, 4], min_a0=1))
        self.assertEqual(k_int_algebraic(5)[:2], (2, 1))
        # p=17: a0>=1 gives k=4 ([1,2,6,12,16]), while a0>=2 gives k=3 ([2,6,12,16])
        self.assertTrue(verify_chain_direct(17, [1, 2, 6, 12, 16], min_a0=1))
        self.assertEqual(k_int_algebraic(17)[:2], (4, 3))
        # p=3011: a0>=1 gives k=10, while a0>=2 gives k=9
        self.assertEqual(k_int_algebraic(3011)[:2], (10, 9))

    def test_wilson_palindrome_symmetry_p71_and_p3011(self):
        # For p=71, residue -1 mod 71 has paired boundaries summing to p+1=72 (plus q=70 -> a=71)
        _, bnd71 = A060427_WITNESSES_GE2[6]
        self.assertEqual(bnd71, [8, 10, 20, 52, 62, 64, 71])
        self.assertEqual(bnd71[0] + bnd71[5], 72)
        self.assertEqual(bnd71[1] + bnd71[4], 72)
        self.assertEqual(bnd71[2] + bnd71[3], 72)
        # For p=3011, residue 1 mod 3011 has paired boundaries summing to p+1=3012
        _, bnd3011 = A060427_WITNESSES_GE2[9]
        for i in range(5):
            self.assertEqual(bnd3011[i] + bnd3011[9 - i], 3012)


if __name__ == "__main__":
    unittest.main()
