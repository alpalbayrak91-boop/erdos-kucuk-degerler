"""Independent audit suite for Erdos961SylvesterSchur.lean.

Checks:
1. Upstream statement fidelity and zero-sorry / zero-native_decide / zero-USD-symbol hygiene.
2. Exhaustive Sylvester-Schur verification for 1 <= k <= 50, k+1 <= m <= 500.
3. Hypothesis sharpness (m < k + 1 counterexamples) and exact Erdos 961 f(k) <= k checks.
4. Verification of prime-counting bounds, binomial inequalities, Kummer bound, and all 5 prime ladders.
"""

from __future__ import annotations

import ast
import math
import pathlib
import re

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN_FILE = REPO_ROOT / "formal" / "Erdos961SylvesterSchur.lean"


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def _largest_prime_factor(n: int) -> int:
    if n <= 1:
        return 1
    largest = 1
    x = n
    while x % 2 == 0:
        largest = 2
        x //= 2
    d = 3
    while d * d <= x:
        while x % d == 0:
            largest = d
            x //= d
        d += 2
    if x > 1:
        largest = x
    return largest


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-\/", "", src, flags=re.S)
    return "\n".join(line.split("--")[0] for line in no_block.splitlines())


def test_lean_hygiene_and_upstream_signature() -> None:
    src = LEAN_FILE.read_text(encoding="utf-8")
    assert chr(36) not in src, "Dollar sign must not appear in file"
    code = _strip_lean_comments(src)
    assert "sorry" not in code
    assert "admit" not in code
    assert "native_decide" not in code
    assert "#print axioms" not in code
    assert not re.search(r"^\s*axiom\b", code, flags=re.MULTILINE)
    assert not re.search(r"^\s*import\s+Mathlib\s*$", code, flags=re.MULTILINE)
    assert "namespace Erdos961" in code
    assert "noncomputable def Erdos961Prop (k n : ℕ) : Prop :=" in code
    assert "∀ m ≥ k + 1, ∃ i ∈ Set.Ico m (m + n), ¬ i ∈ Nat.smoothNumbers (k + 1)" in code
    assert "theorem erdos_961.sylvester_schur (k : ℕ) (hk : 0 < k) : Erdos961Prop k k" in code


def test_sylvester_schur_exhaustive_small_grid() -> None:
    for k in range(1, 51):
        for m in range(k + 1, 501):
            found = any(_largest_prime_factor(i) > k for i in range(m, m + k))
            assert found, f"Sylvester-Schur failed at k={k}, m={m}"


def test_hypothesis_sharpness_m_ge_k_plus_one() -> None:
    # For every k >= 1, m = 1 violates Erdos961Prop because [1, k+1) are all (k+1)-smooth.
    for k in range(1, 25):
        all_smooth = all(_largest_prime_factor(i) <= k for i in range(1, k + 1))
        assert all_smooth
    # For k = 3, m = 2 gives [2, 5) = {2, 3, 4}, all 4-smooth.
    assert all(_largest_prime_factor(i) <= 3 for i in range(2, 5))
    # For k = 5, m = 2 gives {2, 3, 4, 5, 6}, all 6-smooth.
    assert all(_largest_prime_factor(i) <= 5 for i in range(2, 7))


def test_prime_counting_bounds_used_in_proof() -> None:
    pi = 0
    for n in range(0, 5001):
        if _is_prime(n):
            pi += 1
        assert pi <= n // 3 + 2
        if n >= 33:
            assert pi <= n // 3
        if n >= 8:
            assert pi <= n // 2


def test_binomial_and_kummer_bounds() -> None:
    for k in range(2, 25):
        for n in range(2 * k, 4 * k + 10):
            c = math.comb(n, k)
            assert n ** k <= (k ** k) * c
            assert (n ** k) * math.comb(2 * k, k) <= ((2 * k) ** k) * c
            # Kummer prime power bound: p^(v_p(choose(n, k))) <= n
            x = c
            for p in range(2, n + 1):
                if _is_prime(p) and x % p == 0:
                    pw = 1
                    while x % p == 0:
                        pw *= p
                        x //= p
                    assert pw <= n


def test_five_prime_ladders_extracted_from_lean() -> None:
    src = LEAN_FILE.read_text(encoding="utf-8")
    specs = [
        ("ladder1", 500, 58100),
        ("ladder2", 100, 11200),
        ("ladder3", 30, 1000),
        ("ladder4", 20, 1000),
        ("ladder5", 14, 365),
    ]
    for name, step, bound in specs:
        m = re.search(rf"private def {name}\s*:\s*List ℕ\s*:=\s*(\[.*?\])", src, flags=re.S)
        assert m is not None, f"Missing {name}"
        vals = ast.literal_eval(m.group(1))
        assert len(vals) > 0
        assert vals[0] <= 2 * step
        assert vals[-1] >= bound
        for p in vals:
            assert _is_prime(p), f"{name} contains composite {p}"
        for a, b in zip(vals, vals[1:]):
            assert a < b <= a + step, f"{name} gap failure: {a} -> {b} (step {step})"


def test_pow_four_and_pow_six_thresholds() -> None:
    for u in range(16, 80):
        assert u ** 4 <= 2 ** u
    for u in range(30, 80):
        assert u ** 6 <= 2 ** u
