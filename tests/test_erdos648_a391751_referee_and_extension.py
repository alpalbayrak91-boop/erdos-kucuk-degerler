import unittest

from tools.erdos648_a391751_referee_and_extension import (
    PUBLISHED_A391751_34,
    compute_a391751_exact_dp,
    compute_a391751_patience,
    run_audit,
)


class TestErdos648A391751RefereeAndExtension(unittest.TestCase):
    def test_duplicate_refutation_and_published_parity(self) -> None:
        res = compute_a391751_patience(limit=5000)
        self.assertEqual(res["a391751"][:34], PUBLISHED_A391751_34)
        j_lt_15 = [3] + [x + 1 for x in res["a391751"][:14]]
        self.assertEqual(
            j_lt_15,
            [3, 5, 9, 17, 33, 49, 55, 65, 109, 121, 129, 193, 226, 244, 257],
        )

    def test_exact_dp_parity(self) -> None:
        res = compute_a391751_patience(limit=2000)
        dp_rec = compute_a391751_exact_dp(dp_limit=2000)
        self.assertEqual(res["a391751"][: len(dp_rec)], dp_rec)
        self.assertEqual(len(dp_rec), 34)

    def test_full_audit_and_extension_to_1000(self) -> None:
        summary = run_audit(limit=2600000, dp_limit=1500, witness_count=60)
        self.assertEqual(summary["status"], "PASS")
        self.assertEqual(summary["verdict_for_J_t_as_new_oeis"], "REJECTED_DUPLICATE_OF_A391751")
        self.assertEqual(summary["a391751_1000th_term"], 2571912)
        self.assertEqual(summary["pow2_exponents_verified"], [2, 21])


if __name__ == "__main__":
    unittest.main()
