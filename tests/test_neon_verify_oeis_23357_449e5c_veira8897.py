import unittest

from tools.neon_verify_oeis_23357_449e5c_veira8897 import (
    CLAIMED_A,
    CLAIMED_C,
    brute_force_paths,
    brute_force_undirected_cycles,
    build_xor_prime_adj,
    held_karp_paths,
    held_karp_undirected_cycles,
)


class TestNeonVerifyOeis23357(unittest.TestCase):
    def test_bruteforce_matches_held_karp_paths(self) -> None:
        for n in range(1, 9):
            self.assertEqual(brute_force_paths(n), held_karp_paths(n))

    def test_bruteforce_matches_held_karp_cycles(self) -> None:
        for n in range(3, 10):
            self.assertEqual(
                brute_force_undirected_cycles(n),
                held_karp_undirected_cycles(n),
            )

    def test_claimed_terms_a_1_to_14(self) -> None:
        got = [held_karp_paths(n) for n in range(1, 15)]
        self.assertEqual(got, CLAIMED_A)

    def test_claimed_terms_c_3_to_14(self) -> None:
        got = [held_karp_undirected_cycles(n) for n in range(3, 15)]
        self.assertEqual(got, CLAIMED_C)

    def test_vertex_9_degree_2_bottleneck(self) -> None:
        adj9 = build_xor_prime_adj(9, 1)
        neighbors = [j + 1 for j in range(9) if (adj9[8] >> j) & 1]
        self.assertEqual(neighbors, [2, 4])
        self.assertLess(held_karp_paths(9), held_karp_paths(8))
        self.assertLess(
            held_karp_undirected_cycles(9),
            held_karp_undirected_cycles(8),
        )

    def test_cayley_complement_isomorphism_at_power_of_two_minus_one(self) -> None:
        for n in (3, 7):
            self.assertEqual(
                held_karp_paths(n, start_val=1),
                held_karp_paths(n, start_val=0),
            )


if __name__ == "__main__":
    unittest.main()
