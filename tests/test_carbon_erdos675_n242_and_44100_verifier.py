import unittest

from tools.carbon_erdos675_n242_and_44100_verifier import (
    J_IDX_675,
    J_VAL_675,
    first_mismatch,
    is_squarefree,
    sieve_primes,
    verify_44100_necessity,
    verify_jump_table,
    verify_n242_unconditional_minimality,
)


class TestCarbonErdos675N242And44100Verifier(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.primes = sieve_primes(65000)
        cls.prime_sq = [p * p for p in cls.primes]
        cls.sqf_small = [False] + [is_squarefree(a, cls.prime_sq) for a in range(1, 301)]

    def test_44100_unconditional_necessity(self) -> None:
        res = verify_44100_necessity(self.prime_sq)
        self.assertEqual(res["thresholds"], {2: 3, 3: 17, 5: 74, 7: 174})
        self.assertEqual(res["max_threshold"], 174)
        self.assertEqual(res["forced_modulus"], 44100)
        self.assertTrue(res["applies_to_n242"])

    def test_jump_table_1_to_18_and_break_289(self) -> None:
        res = verify_jump_table(self.sqf_small, self.prime_sq)
        self.assertEqual(res["verified_count"], 18)
        self.assertEqual(res["last_j_val"], 4108797000)
        self.assertEqual(res["last_break_idx"], 289)
        self.assertTrue(res["matches_expected"])
        self.assertEqual(len(J_VAL_675), 18)
        self.assertEqual(len(J_IDX_675), 19)

    def test_n242_unconditional_minimality_and_shields(self) -> None:
        res = verify_n242_unconditional_minimality(self.primes, self.prime_sq, self.sqf_small)
        self.assertEqual(res["max_k_44100"], 93170)
        self.assertEqual(res["allowed_121_count"], 12)
        self.assertEqual(res["allowed_169_count"], 43)
        self.assertEqual(res["survivors_tested"], 2355)
        self.assertEqual(res["valid_t_in_range"], [4108797000])
        self.assertEqual(res["unique_minimal_t"], 4108797000)
        self.assertEqual(res["break_idx_n"], 289)
        self.assertEqual(res["shields"]["121"], [11, 13])
        self.assertEqual(res["shields"]["169"], [29])
        self.assertEqual(res["shields"]["242"], [11])
        self.assertEqual(res["shields"]["289"], [])
        self.assertEqual(first_mismatch(4108797000, self.sqf_small, self.prime_sq, 295), 289)


if __name__ == "__main__":
    unittest.main()
