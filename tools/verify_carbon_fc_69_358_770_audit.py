#!/usr/bin/env python3
"""Deterministic Carbon Referee Audit Verifier for HAKEM-CARBON-FC-69-358-770-20261207.

Verifies:
1. Erdos #69 CI status-sync equivalence (`check_erdos_status.py` regex & `problems.yaml`)
   and `CONTRIBUTING.md` `@[question]` requirement for yes/no English docstrings.
2. Erdos #358 equivalence `f_repo(A, n) == f_fixed(A, n)` across strictly increasing
   sequences (including `n = 0`), degenerate `A_deg` countermodel at `n = 0`,
   Sylvester odd-divisor identity for `n = 1..200`, and unconditional `one_le_g_of_two_le_f`.
3. Erdos #770 prefix-gcd `h_repo(n)` vs `h_fixed(n)` for `n = 0..50`, confirming
   `{n | h_repo(n) != h_fixed(n)} == {1}` and `OEIS A263647` / `820.lean` convention `m >= 3`.
"""

from __future__ import annotations

import itertools
import math
import re
import unittest


CATEGORY_RE = re.compile(r"@\[category research (open|solved).*\]")


def yaml_status_to_category(informal_state: str, formal_state: str) -> str | None:
    if informal_state in ("proved", "disproved", "solved"):
        return "solved_formalized" if formal_state == "formalized" else "solved"
    if informal_state == "open":
        return "open"
    return None


def scan_single_decl(attr_line: str, has_formal_proof: bool) -> str | None:
    m = CATEGORY_RE.search(attr_line)
    if not m:
        return None
    kind = m.group(1)
    if kind == "solved" and has_formal_proof:
        return "solved_formalized"
    return kind


def f_repo_card(seq: list[int], n: int) -> int:
    """Models Nat.card of {(u, v) | 0 < u and 0 < v and n = sum_{u <= i <= v} A[i]}.
    At n == 0, every (k + 2, 1) has empty Icc sum 0, so the set is infinite -> Nat.card == 0.
    """
    if n == 0:
        return 0
    limit = len(seq) - 1
    hits = 0
    for u in range(1, limit + 1):
        acc = 0
        for v in range(u, limit + 1):
            acc += seq[v]
            if acc == n:
                hits += 1
    return hits


def f_fixed_card(seq: list[int], n: int) -> int:
    """Models Nat.card of {(u, v) | 0 < u and u <= v and n = sum_{u <= i <= v} A[i]}
    for sequences eventually positive beyond len(seq) - 1.
    """
    limit = len(seq) - 1
    hits = 0
    for u in range(1, limit + 1):
        acc = 0
        for v in range(u, limit + 1):
            acc += seq[v]
            if acc == n:
                hits += 1
    return hits


def g_nontrivial_card(seq: list[int], n: int) -> int:
    limit = len(seq) - 1
    hits = 0
    for u in range(1, limit + 1):
        acc = seq[u]
        for v in range(u + 1, limit + 1):
            acc += seq[v]
            if acc == n:
                hits += 1
    return hits


def h_770(n: int, allow_two: bool, cap: int = 200) -> int | None:
    if n == 0:
        return None
    start_m = 2 if allow_two else 3
    for m in range(start_m, cap + 1):
        g = 0
        for i in range(2, m + 1):
            g = math.gcd(g, i**n - 1)
            if g == 1:
                return m
    raise RuntimeError(f"cap {cap} exceeded at n={n}")


class CarbonRefereeAuditTests(unittest.TestCase):
    def test_erdos69_yaml_and_category_sync(self) -> None:
        expected = yaml_status_to_category("proved", "unformalized")
        self.assertEqual(expected, "solved")
        # Upstream main had textbook -> invisible to check_erdos_status.py
        self.assertIsNone(scan_single_decl("@[category textbook, AMS 11]", False))
        # Repaired attribute with question tag matches check_erdos_status.py AND CONTRIBUTING.md
        self.assertEqual(
            scan_single_decl("@[category research solved, question, AMS 11]", False),
            expected,
        )

    def test_erdos358_strict_mono_global_equality_and_countermodel(self) -> None:
        # Check all strictly increasing 6-element prefixes drawn from 1..11 (prepend A[0]=0)
        for comb in itertools.combinations(range(1, 12), 6):
            seq = [0, *comb]
            for n in range(0, sum(comb) + 2):
                self.assertEqual(f_repo_card(seq, n), f_fixed_card(seq, n))
                if f_fixed_card(seq, n) >= 2:
                    self.assertGreaterEqual(g_nontrivial_card(seq, n), 1)

        # Degenerate sequence A_deg: A[1] = 0, A[k] = k for k >= 2
        a_deg = [0, 0, 2, 3, 4, 5, 6]
        self.assertEqual(f_repo_card(a_deg, 0), 0)
        self.assertEqual(f_fixed_card(a_deg, 0), 1)

    def test_erdos358_sylvester_odd_divisor_identity(self) -> None:
        seq_id = list(range(0, 205))
        for n in range(1, 201):
            odd_divs = sum(1 for d in range(1, n + 1, 2) if n % d == 0)
            self.assertEqual(f_repo_card(seq_id, n), odd_divs)
            self.assertEqual(f_fixed_card(seq_id, n), odd_divs)

    def test_erdos770_singleton_divergence_and_oeis_a263647(self) -> None:
        self.assertIsNone(h_770(0, allow_two=False))
        self.assertIsNone(h_770(0, allow_two=True))
        diffs = [
            n for n in range(1, 51)
            if h_770(n, allow_two=False) != h_770(n, allow_two=True)
        ]
        self.assertEqual(diffs, [1])
        self.assertEqual(h_770(1, allow_two=False), 3)
        self.assertEqual(h_770(1, allow_two=True), 2)
        # Prime p + 1 rule holds for all odd primes p = n + 1 >= 3
        for n in range(2, 51):
            is_prime = all((n + 1) % d != 0 for d in range(2, int((n + 1) ** 0.5) + 1))
            self.assertEqual(h_770(n, allow_two=False) == n + 1, is_prime)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CarbonRefereeAuditTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
    print("ALL_CHECKS_PASSED")
