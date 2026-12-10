"""Tests for Mostar-Braess Diameter-5 Barrier theorem and exact MB_Immune(3..26) sequence."""

from pathlib import Path
import random

from tools.k10_mostar_immune_diam5_barrier import (
    count_mb_immune_exact,
    cycle_delta_mo,
)


EXPECTED_TOTAL_3_26 = [
    1, 2, 3, 4, 6, 9, 8, 10, 7, 10, 10, 13, 9, 13, 10, 14, 10, 15, 12, 15, 12, 16, 15, 17
]
EXPECTED_D4_5_26 = [
    1, 1, 3, 5, 5, 6, 4, 6, 7, 8, 6, 8, 7, 9, 7, 10, 9, 10, 9, 11, 12, 12
]


def test_exact_mb_immune_sequence_n3_to_n26() -> None:
    rows = [count_mb_immune_exact(n) for n in range(3, 27)]
    if [r["total"] for r in rows] != EXPECTED_TOTAL_3_26:
        raise AssertionError("MB_Immune(3..26) mismatch")
    if [r["d4"] for r in rows[2:]] != EXPECTED_D4_5_26:
        raise AssertionError("D4(5..26) mismatch")
    for r in rows:
        n = r["n"]
        expected_d5 = 1 if (n >= 14 and n % 2 == 0) else 0
        if r["d5"] != expected_d5:
            raise AssertionError(f"Unexpected d5 count at n={n}: {r['d5']}")


def test_head_s2_ge_2_closed_form_and_margin() -> None:
    rng = random.Random(20261209)
    for _ in range(500):
        s1 = rng.randint(1, 30)
        s2 = rng.randint(2, 30)
        t2 = rng.randint(1, s2 - 1)
        A = 1 + s1 + s2
        R = A + rng.randint(1, 50)
        d = cycle_delta_mo((1, s1, (s2 - t2) + R, t2))
        expected = R + s2 - s1 - 2 * t2 - 3
        if d != expected or d < R - A or d <= 0:
            raise AssertionError(f"Closed form mismatch: d={d}, expected={expected}")


def test_tail_strict_separation_on_random_tuples() -> None:
    rng = random.Random(20261209)
    for _ in range(500):
        s3 = rng.randint(1, 20)
        s4 = rng.randint(1, 20)
        s5 = rng.randint(1, 20)
        s6 = rng.randint(1, 20)
        R = s3 + s4 + s5 + s6
        A = R + rng.randint(0, 30)
        c24 = cycle_delta_mo((A, s3, s4 + s5 + s6))
        c25 = cycle_delta_mo((A, s3, s4, s5 + s6))
        c36 = cycle_delta_mo((A + s3, s4, s5, s6))
        if max(c24, c25, c36) <= 0:
            raise AssertionError(f"Counterexample to Tail Lemma: {(A, s3, s4, s5, s6)}")


def test_no_dollar_sign_in_new_artifacts() -> None:
    root = Path(__file__).resolve().parents[1]
    for rel in (
        "formal/Konu10MostarImmuneDiam5Barrier.lean",
        "tools/k10_mostar_immune_diam5_barrier.py",
        "tests/test_k10_mostar_immune_diam5_barrier.py",
    ):
        text = (root / rel).read_text(encoding="utf-8")
        if chr(36) in text:
            raise AssertionError(f"Dollar sign found in {rel}")
