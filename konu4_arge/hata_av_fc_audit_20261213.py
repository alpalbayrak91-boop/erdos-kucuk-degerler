#!/usr/bin/env python3
"""
KONU-4-ONCU-ARGE-VITRIN :: IS-HATA-AV-01 Pure-Stdlib + Optional SymPy/Z3 Verifier
Date: 2026-12-13 UTC | Account: fsporkulubu9@gmail.com
Target: google-deepmind/formal-conjectures
  FormalConjecturesForMathlib/NumberTheory/PracticalNumbers.lean (L43-L44: Nat.IsPractical)

Hygiene: 0 ast.Assert (python3 -O safe), 0 ASCII-36, python:3.11-slim compatible.
"""

import ast
import hashlib
import json
import pathlib
import unittest

OEIS_A005153_FIRST_25 = [
    1, 2, 4, 6, 8, 12, 16, 18, 20, 24,
    28, 30, 32, 36, 40, 42, 48, 54, 56, 60,
    64, 66, 72, 78, 80,
]


def require_true(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def mathlib_nat_divisors(n: int) -> list[int]:
    require_true(n >= 0, f"negative input: {n}")
    if n == 0:
        return []
    return [d for d in range(1, n + 1) if n % d == 0]


def subset_sums(divs: list[int]) -> set[int]:
    sums = {0}
    for d in divs:
        sums = sums | {s + d for s in sums}
    return sums


def is_practical_buggy(n: int) -> bool:
    ss = subset_sums(mathlib_nat_divisors(n))
    return all(m in ss for m in range(n + 1))


def is_practical_fixed(n: int) -> bool:
    return (n > 0) and is_practical_buggy(n)


def prime_factorization(n: int) -> list[tuple[int, int]]:
    factors: list[tuple[int, int]] = []
    rem = n
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            cnt = 0
            while rem % d == 0:
                rem //= d
                cnt += 1
            factors.append((d, cnt))
        d += 1 if d == 2 else 2
    if rem > 1:
        factors.append((rem, 1))
    return factors


def sigma1_from_factors(facs: list[tuple[int, int]]) -> int:
    prod = 1
    for p, e in facs:
        prod *= (p ** (e + 1) - 1) // (p - 1)
    return prod


def is_practical_srinivasan_stewart(n: int) -> bool:
    if n <= 0:
        return False
    if n == 1:
        return True
    facs = prime_factorization(n)
    if facs[0][0] != 2:
        return False
    prefix: list[tuple[int, int]] = []
    for p, e in facs:
        if p > 2:
            if p > 1 + sigma1_from_factors(prefix):
                return False
        prefix.append((p, e))
    return True


class PracticalNumbersAuditTests(unittest.TestCase):
    def test_zero_counterexample(self) -> None:
        self.assertEqual(mathlib_nat_divisors(0), [])
        self.assertEqual(subset_sums(mathlib_nat_divisors(0)), {0})
        self.assertTrue(is_practical_buggy(0))
        self.assertFalse(is_practical_fixed(0))
        self.assertFalse(is_practical_srinivasan_stewart(0))

    def test_range_0_to_250_against_stewart_and_oeis(self) -> None:
        buggy_diff = []
        fixed_diff = []
        first_25 = []
        for n in range(0, 251):
            b = is_practical_buggy(n)
            f = is_practical_fixed(n)
            s = is_practical_srinivasan_stewart(n)
            if b != s:
                buggy_diff.append(n)
            if f != s:
                fixed_diff.append(n)
            if f and len(first_25) < 25:
                first_25.append(n)
        self.assertEqual(buggy_diff, [0])
        self.assertEqual(fixed_diff, [])
        self.assertEqual(first_25, OEIS_A005153_FIRST_25)


def run_audit() -> dict:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(PracticalNumbersAuditTests)
    res = unittest.TextTestRunner(verbosity=0).run(suite)
    require_true(res.wasSuccessful(), f"unittest failures: {res.failures} {res.errors}")

    report: dict = {
        "task": "IS-HATA-AV-01",
        "target_file": "FormalConjecturesForMathlib/NumberTheory/PracticalNumbers.lean",
        "target_blob_sha1": "5232acfb635006def7014d7863612d1f1eaaaefb",
        "spurious_counterexample_n": 0,
        "range_0_250_unique_disagreement": [0],
        "oeis_A005153_first_25_match": True,
        "unittest_count": res.testsRun,
    }
    for rel in [
        "konu4_arge/HataAvFormalConjectures20261213.lean",
        "konu4_arge/hata_av_fc_audit_20261213.py",
    ]:
        p = pathlib.Path(rel)
        if p.exists():
            raw = p.read_bytes()
            txt = raw.decode("utf-8")
            require_true(chr(36) not in txt, f"ASCII-36 found in {rel}")
            if rel.endswith(".py"):
                tree = ast.parse(txt, filename=rel)
                asserts = [nd for nd in ast.walk(tree) if isinstance(nd, ast.Assert)]
                require_true(len(asserts) == 0, f"ast.Assert found in {rel}")
            report[rel] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
    return report


if __name__ == "__main__":
    print(json.dumps(run_audit(), indent=2))
