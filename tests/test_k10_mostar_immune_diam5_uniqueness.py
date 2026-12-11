"""Tests for Mostar-Braess Diameter-5 Uniqueness (B_{p,q}) and exact MB_Immune(3..36)."""

from pathlib import Path
from tools.k10_mostar_immune_diam5_uniqueness import count_mb_immune_fast
from tools.k10_mostar_immune_diam5_barrier import count_mb_immune_exact, is_diam5_immune

EXPECTED_TOTAL_3_36 = [
    1, 2, 3, 4, 6, 9, 8, 10, 7, 10, 10, 13, 9, 13, 10, 14, 10, 15,
    12, 15, 12, 16, 15, 17, 14, 19, 17, 20, 17, 21, 20, 23, 20, 24,
]
EXPECTED_D4_5_36 = [
    1, 1, 3, 5, 5, 6, 4, 6, 7, 8, 6, 8, 7, 9, 7, 10,
    9, 10, 9, 11, 12, 12, 11, 14, 14, 15, 14, 16, 17, 18, 17, 19,
]


def test_exact_mb_immune_n3_to_n36() -> None:
    rows = [count_mb_immune_fast(n) for n in range(3, 37)]
    if [r["total"] for r in rows] != EXPECTED_TOTAL_3_36:
        raise AssertionError("MB_Immune(3..36) mismatch")
    if [r["d4"] for r in rows[2:]] != EXPECTED_D4_5_36:
        raise AssertionError("D4(5..36) mismatch")


def test_parity_with_explicit_diam5_scan_n3_to_n20() -> None:
    for n in range(3, 21):
        if count_mb_immune_fast(n) != count_mb_immune_exact(n):
            raise AssertionError(f"Fast vs explicit mismatch at n={n}")


def test_bpq_family_immune_up_to_q15() -> None:
    for q in range(3, 16):
        if not is_diam5_immune((q, q), (q, q), 4 * q + 2):
            raise AssertionError(f"B_{{{q},{q}}} failed")
        if not is_diam5_immune((q + 1, q), (q + 1, q), 4 * q + 4):
            raise AssertionError(f"B_{{{q+1},{q}}} failed")


def test_no_dollar_sign() -> None:
    root = Path(__file__).resolve().parents[1]
    for rel in (
        "formal/Konu10MostarDiam5Uniqueness.lean",
        "tools/k10_mostar_immune_diam5_uniqueness.py",
        "tests/test_k10_mostar_immune_diam5_uniqueness.py",
    ):
        if chr(36) in (root / rel).read_text(encoding="utf-8"):
            raise AssertionError(f"Dollar sign in {rel}")
