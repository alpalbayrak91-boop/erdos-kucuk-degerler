"""Repo-level unit tests for OEIS A113258 power obstruction Lean 4 & Python verifier."""
import pathlib
import re
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
MOD_DIR = ROOT / "konu3" / "a113258_power_obstruction"
if str(MOD_DIR) not in sys.path:
    sys.path.insert(0, str(MOD_DIR))

import a113258_power_obstruction as mod  # noqa: E402


class TestA113258PowerObstructionRepo(unittest.TestCase):
    def test_01_exact_initial_terms_match_oeis_and_fc(self):
        self.assertEqual(mod.a_exact(1), 1)
        self.assertEqual(mod.a_exact(2), 3)
        self.assertEqual(mod.a_exact(3), 11)
        self.assertEqual(mod.a_exact(4), 125)
        self.assertEqual(mod.a_exact(5), 16824569)

    def test_02_mod_3_and_universal_odd_prime_tail(self):
        for n in range(3, 30):
            self.assertEqual(mod.a_mod(n, 3), 2)
        for p in [3, 5, 7, 11, 13]:
            p_sq = p * p
            p_powers = {pow(b, p, p_sq) for b in range(p_sq)}
            self.assertNotIn(p - 1, p_powers)
            for n in range(2 * p, 2 * p + 5):
                self.assertEqual(mod.a_mod(n, p_sq), p - 1)

    def test_03_complete_elimination_primes_up_to_23(self):
        report = mod.verify_all_prime_exponents([2, 3, 5, 7, 11, 13, 17, 19, 23])
        for p, entry in report.items():
            self.assertTrue(entry["all_n_gt_4_eliminated"], f"p={p}")

    def test_04_proofgate_zero_set_option_and_euler_evaluator(self):
        lean_path = MOD_DIR / "OEIS113258PowerObstruction.lean"
        text = lean_path.read_text(encoding="utf-8")
        self.assertEqual(text.count("set_option"), 0)
        self.assertEqual(text.count(chr(36)), 0)
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code_only = re.sub(r"--[^\n]*", "", code_only)
        for pattern in [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"(?m)^\s*axiom\b"]:
            self.assertIsNone(re.search(pattern, code_only))
        for required in [
            "theorem aModPrime_eq",
            "theorem aModPrimeSq_eq",
            "theorem a_not_seventh_power_of_gt_four",
            "theorem a_not_eleventh_power_of_gt_four",
        ]:
            self.assertIn(required, text)


if __name__ == "__main__":
    unittest.main()
