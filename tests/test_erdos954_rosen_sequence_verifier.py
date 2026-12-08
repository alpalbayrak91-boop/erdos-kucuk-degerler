import unittest

from tools.erdos954_rosen_sequence_verifier import (
    analyze_excess,
    pair_count_bruteforce,
    rosen_sequence,
)


class TestErdos954RosenSequence(unittest.TestCase):
    def test_known_prefix_matches_formal_conjectures(self) -> None:
        expected = [0, 1, 3, 5, 9, 13, 17, 24, 31, 38, 45]
        self.assertEqual(rosen_sequence(len(expected)), expected)

    def test_bruteforce_parity_and_lower_bound(self) -> None:
        seq = rosen_sequence(25)
        for k in range(2, len(seq)):
            # Minimal n property: count(a_0..a_{k-1}, a_k) < a_k and count(..., a_k - 1) >= a_k - 1
            self.assertLess(pair_count_bruteforce(seq, k - 1, seq[k]), seq[k])
            self.assertGreaterEqual(
                pair_count_bruteforce(seq, k - 1, seq[k] - 1), seq[k] - 1
            )
            # Strictly increasing
            self.assertGreater(seq[k], seq[k - 1])
        # Verify x <= solutionCount(x) for all x <= seq[-1] - 1
        for x in range(seq[-1]):
            sc = pair_count_bruteforce(seq, len(seq) - 1, x)
            self.assertGreaterEqual(sc, x)

    def test_analyze_excess_nonnegative(self) -> None:
        rep = analyze_excess(80)
        self.assertEqual(rep["min_excess"], 0)
        self.assertGreater(rep["max_excess"], 0)
        self.assertEqual(rep["first_20_terms"][:11], [0, 1, 3, 5, 9, 13, 17, 24, 31, 38, 45])


if __name__ == "__main__":
    unittest.main()
