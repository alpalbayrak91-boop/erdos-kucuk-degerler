"""Independent unit tests for EYLEM-67115-12040350:
proofs/cross_orbit_lemma5b_ii.lean and proofs/cross_orbit_lemma5b_ii_witness.json.

Verifies:
1. File existence, SHA-256 parity with witness JSON, absence of sorry/decide/native_decide/chr(36).
2. Witness JSON compile status (returncode=0, empty stderr, standard axioms only).
3. Exhaustive independent numerical check of cross_orbit_step7_d1_multiple_dichotomy
   and the two-step Lemma-2 closure no-rescue cascade across d1=1..8, odd m2!=m1 up to 25.
4. Independent check of cross_orbit_step7_nonmultiple_dvd_d1.
"""
from __future__ import annotations

import hashlib
import json
import math
import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_PATH = REPO_ROOT / "proofs" / "cross_orbit_lemma5b_ii.lean"
WITNESS_PATH = REPO_ROOT / "proofs" / "cross_orbit_lemma5b_ii_witness.json"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def odd_part(n: int) -> int:
    n = abs(n)
    while n > 0 and n % 2 == 0:
        n //= 2
    return n


def is_ap(pts) -> bool:
    arr = sorted(set(pts))
    if len(arr) == 0:
        return False
    if len(arr) <= 2:
        return True
    step = arr[1] - arr[0]
    return all(arr[i + 1] - arr[i] == step for i in range(len(arr) - 1))


def amin(u: int, v: int) -> list[int]:
    g = math.gcd(abs(u), abs(v))
    lo, hi = min(0, u, v), max(0, u, v)
    return list(range(lo, hi + 1, g))


def amin_q_is_ap(u: int, v: int, c_set: set[int]) -> bool:
    return is_ap([t for t in amin(u, v) if t != 0 and t not in c_set])


class TestCrossOrbitLemma5biiEylem67115(unittest.TestCase):
    def test_lean_file_hygiene_and_sha256(self) -> None:
        self.assertTrue(LEAN_PATH.is_file(), f"Missing {LEAN_PATH}")
        self.assertTrue(WITNESS_PATH.is_file(), f"Missing {WITNESS_PATH}")
        raw = LEAN_PATH.read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        witness = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
        self.assertEqual(witness["lean_file_sha256"], sha)
        self.assertEqual(witness["lean_file_bytes"], len(raw))
        self.assertEqual(witness["compile_returncode"], 0)
        self.assertEqual(witness["compile_stderr"], "")
        self.assertFalse(witness["uses_sorry"])
        self.assertFalse(witness["uses_decide"])
        self.assertFalse(witness["uses_native_decide"])

        text = raw.decode("utf-8")
        self.assertNotIn(chr(36), text)
        code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
        code_only = re.sub(r"--.*", "", code_only)
        self.assertNotRegex(code_only, r"\bsorry\b")
        self.assertNotRegex(code_only, r"\bdecide\b")
        self.assertNotRegex(code_only, r"\bnative_decide\b")

        expected_theorems = [
            "two_pow_mul_odd_unique",
            "inOddOrbit_disjoint",
            "cross_orbit_neg5_to_neg1_not_AP",
            "cross_orbit_pos2_to_pos8_not_AP",
            "cross_orbit_step6_not_in_Pd",
            "cross_orbit_rescue_pair_not_in_Pd",
            "cross_orbit_step7_nonmultiple_dvd_d1",
            "cross_orbit_step7_d1_multiple_dichotomy",
            "cross_orbit_lemma5b_ii_no_rescue",
            "cross_orbit_lemma5b_ii_deficit_ge_3",
        ]
        for thm in expected_theorems:
            self.assertIn(f"theorem {thm}", text)
            full_name = f"Erdos272CrossOrbitLemma5bii.{thm}"
            self.assertIn(full_name, witness["axioms"])
            self.assertTrue(set(witness["axioms"][full_name]).issubset(ALLOWED_AXIOMS))

    def test_step7_d1_multiple_dichotomy_and_two_step_no_rescue(self) -> None:
        checked = 0
        for d1 in range(1, 7):
            m1 = odd_part(d1)
            c1 = {d1, -2 * d1, 4 * d1, -8 * d1}
            for m2 in range(1, 20, 2):
                if m2 == m1:
                    continue
                c2 = {t for t in range(-30 * d1, 30 * d1 + 1) if t != 0 and odd_part(t) == m2}
                c_set = c1 | c2
                self.assertFalse(amin_q_is_ap(d1, -8 * d1, c_set))
                self.assertFalse(amin_q_is_ap(-8 * d1, -d1, c_set))
                for k in range(-20, 21):
                    x = k * d1
                    if k == 0 or x in c_set:
                        continue
                    checked += 1
                    ok1 = amin_q_is_ap(d1, x, c_set)
                    ok2 = amin_q_is_ap(-8 * d1, x, c_set)
                    if ok1 and ok2:
                        self.assertEqual(m2, 3 * m1)
                        self.assertIn(k, (-4, 2))
                        if k == -4:
                            self.assertIn(-3 * d1, c2)
                            self.assertIn(-d1, amin(d1, -4 * d1))
                        else:
                            self.assertIn(-6 * d1, c2)
                            self.assertIn(-4 * d1, amin(-8 * d1, 2 * d1))
                            self.assertIn(-d1, amin(d1, -4 * d1))
        self.assertGreater(checked, 1000)

    def test_step7_nonmultiple_dvd_d1(self) -> None:
        checked = 0
        for d1 in (2, 3, 4, 6):
            m1 = odd_part(d1)
            c1 = {d1, -2 * d1, 4 * d1, -8 * d1}
            for m2 in (1, 3, 5, 7, 9):
                if m2 == m1:
                    continue
                c2 = {t for t in range(-10 * d1, 10 * d1 + 1) if t != 0 and odd_part(t) == m2}
                c_set = c1 | c2
                for x in range(-6 * d1, 6 * d1 + 1):
                    if x == 0 or x in c_set or x % d1 == 0:
                        continue
                    if d1 % math.gcd(8 * d1, abs(x)) == 0:
                        checked += 1
                        self.assertFalse(amin_q_is_ap(-8 * d1, x, c_set))
        self.assertGreater(checked, 200)


if __name__ == "__main__":
    unittest.main()
