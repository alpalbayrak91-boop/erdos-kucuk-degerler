"""Verifier-First unit test suite for OEIS A113258 (FormalConjectures/OEIS/113258.lean)
universal prime-power obstruction theorem and modular certificate verifier.
"""
import pathlib
import re
import unittest

import a113258_power_obstruction as mod

HERE = pathlib.Path(__file__).resolve().parent


class TestA113258PowerObstruction(unittest.TestCase):
    def test_01_exact_initial_terms_match_oeis_and_fc(self):
        # Matches FormalConjectures/OEIS/113258.lean and OEIS A113258
        self.assertEqual(mod.a_exact(1), 1)
        self.assertEqual(mod.a_exact(2), 3)
        self.assertEqual(mod.a_exact(3), 11)
        self.assertEqual(mod.a_exact(4), 125)
        self.assertEqual(mod.a_exact(4), 5 ** 3)
        self.assertEqual(mod.a_exact(5), 16824569)

    def test_02_g1_invariant_mod_3_no_even_powers(self):
        # G1-even: for all n >= 3, a(n) == 2 (mod 3), never a square
        squares_mod_3 = {(b * b) % 3 for b in range(3)}
        self.assertNotIn(2, squares_mod_3)
        for n in range(3, 40):
            self.assertEqual(mod.a_mod(n, 3), 2, f"n={n}")

    def test_03_g1_invariant_mod_p_squared_universal_tail(self):
        # G1-odd-prime: for every odd prime p and n >= 2p, a(n) == p - 1 (mod p^2),
        # and p - 1 is never a p-th power mod p^2.
        for p in [3, 5, 7, 11, 13, 17, 19, 23]:
            p_sq = p * p
            p_powers = {pow(b, p, p_sq) for b in range(p_sq)}
            self.assertNotIn(p - 1, p_powers, f"p={p} failed non-power check")
            for n in range(2 * p, 2 * p + 8):
                self.assertEqual(mod.a_mod(n, p_sq), p - 1, f"p={p}, n={n}")

    def test_04_complete_elimination_primes_up_to_23_for_all_n_gt_4(self):
        # For every prime p in {2, 3, 5, 7, 11, 13, 17, 19, 23}, verify complete
        # elimination of a(n) = b^p for ALL n > 4 (finite prefix + universal tail n >= 2p).
        report = mod.verify_all_prime_exponents([2, 3, 5, 7, 11, 13, 17, 19, 23])
        for p, entry in report.items():
            self.assertTrue(entry["all_n_gt_4_eliminated"], f"p={p} not eliminated")
            self.assertTrue(entry["tail_verified"], f"p={p} tail failed")
            for cert in entry["prefix_certificates"]:
                self.assertTrue(
                    mod.check_modular_certificate(cert["n"], p, cert["modulus"], cert["residue"]),
                    f"Invalid certificate {cert}",
                )

    def test_05_kural3_zero_dollar_hygiene(self):
        for fname in [
            "test_a113258_verifier.py",
            "a113258_power_obstruction.py",
            "OEIS113258PowerObstruction.lean",
            "lakefile.toml",
        ]:
            fpath = HERE / fname
            if fpath.exists():
                text = fpath.read_text(encoding="utf-8")
                self.assertEqual(text.count(chr(36)), 0, f"chr(36) found in {fname}")

    def test_06_proofgate_zero_set_option_and_euler_evaluator(self):
        lean_path = HERE / "OEIS113258PowerObstruction.lean"
        text = lean_path.read_text(encoding="utf-8")
        self.assertEqual(text.count("set_option"), 0, "set_option override must not appear")
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_only, flags=re.M)
        for pattern in [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"(?m)^\s*axiom\b"]:
            self.assertIsNone(re.search(pattern, code_only), f"Forbidden pattern {pattern} found")
        for required in [
            "theorem aModPrime_eq",
            "theorem aModPrimeSq_eq",
            "theorem a_not_seventh_power_of_gt_four",
            "theorem a_not_eleventh_power_of_gt_four",
        ]:
            self.assertIn(required, text)


if __name__ == "__main__":
    unittest.main()
