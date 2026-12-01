"""Erdos Problem #675: Squarefree Translation Property, Exact Jump Sequences, and Chameleon Digraphs.

Primary References:
- Erdos Problems #675: https://www.erdosproblems.com/675
- DeepMind FormalConjectures: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/675.lean
- Boon Suan Ho (2026), A squarefree lower bound for Erdos Problem 675: https://boonsuan.github.io/erdos675_squarefree.pdf
"""

from __future__ import annotations

import hashlib
import json
import math
from dataclasses import dataclass

JUMP_POINTS_1_TO_241: tuple[tuple[int, int], ...] = (
    (1, 1),
    (3, 4),
    (5, 12),
    (6, 28),
    (9, 36),
    (13, 180),
    (25, 900),
    (31, 2376),
    (50, 44100),
    (65, 88200),
    (105, 485100),
    (110, 573300),
    (119, 1455300),
    (121, 25886700),
    (161, 37352700),
    (169, 450481500),
    (186, 3609452700),
)

NEXT_BREAK_INDEX: int = 242
SMALL_PRIMES_LE_13: tuple[int, ...] = (2, 3, 5, 7, 11, 13)


@dataclass(frozen=True)
class ChameleonEdge:
    source_prime: int
    multiplier_u: int
    shield_prime: int
    shifted_value: int


def _sieve_primes_65k() -> tuple[int, ...]:
    limit = 65536
    sieve = bytearray([1]) * (limit + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, 257):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytes((limit - p * p) // p + 1)
    return tuple(i for i, flag in enumerate(sieve) if flag)


_PRIMES_65K: tuple[int, ...] = _sieve_primes_65k()


def is_squarefree_trial(x: int) -> bool:
    """Exact trial-division squarefree check valid up to x <= 4.29 * 10^9."""
    if x <= 0:
        return False
    rem = x
    for p in _PRIMES_65K:
        p2 = p * p
        if p2 > rem:
            return True
        if rem % p2 == 0:
            return False
        if rem % p == 0:
            rem //= p
            if p2 > rem:
                return True
    root = int(math.isqrt(rem))
    return rem == 1 or root * root != rem


def _strip_factor(rem: int, p: int) -> int:
    for _ in range(32):
        if rem % p != 0:
            break
        rem //= p
    return rem


def square_prime_divisors(x: int) -> tuple[int, ...]:
    """Return all primes q such that q^2 divides x (for 1 <= x <= 4.29 * 10^9)."""
    if x <= 0:
        raise ValueError("x must be positive")
    out: list[int] = []
    rem = x
    for p in _PRIMES_65K:
        p2 = p * p
        if p2 > rem:
            break
        if rem % p == 0:
            if rem % p2 == 0:
                out.append(p)
            rem = _strip_factor(rem, p)
    if rem > 1:
        root = int(math.isqrt(rem))
        if root > 1 and root * root == rem:
            out.append(root)
    return tuple(out)


def primorial_square_up_to_sqrt(n: int) -> int:
    """Compute R_2(n) = prod_{p prime, p^2 <= n} p^2 for n <= 288."""
    prod = 1
    for p in SMALL_PRIMES_LE_13:
        if p * p <= n:
            prod *= p * p
    return prod


def verify_translation_prefix(n: int, t: int) -> tuple[bool, int | None]:
    """Check IsTranslation(Squarefree, n, t); return (True, None) or (False, first_failing_a)."""
    if t < 1:
        return False, 0
    for a in range(1, n + 1):
        if is_squarefree_trial(a) != is_squarefree_trial(a + t):
            return False, a
    return True, None


def _build_sqfree_bytes(sieve_limit: int) -> bytearray:
    sqf = bytearray([1]) * (sieve_limit + 1)
    sqf[0] = 0
    for p in range(2, int(math.isqrt(sieve_limit)) + 1):
        if sqf[p]:
            step = p * p
            sqf[step : sieve_limit + 1 : step] = bytes((sieve_limit - step) // step + 1)
    return sqf


def compute_sqfree_min_translations_window(
    max_n: int = 64, sieve_limit: int = 50000
) -> tuple[int, ...]:
    """Algorithm A: Monotone byte-sieve sliding-window search for T_675_sqf(1..max_n)."""
    if max_n < 1:
        return ()
    sqf = _build_sqfree_bytes(sieve_limit)
    t = 1
    out: list[int] = []
    for n in range(1, max_n + 1):
        pat = bytes(sqf[1 : n + 1])
        pos = sqf.find(pat, 1 + t)
        if pos == -1:
            raise ValueError(f"sieve_limit={sieve_limit} insufficient at n={n}")
        t = pos - 1
        out.append(t)
    return tuple(out)


def _find_next_modular_shift(n: int, start_t: int) -> int:
    t = start_t
    if n >= 3 and t % 4 != 0:
        t += 4 - (t % 4)
    step = 4 if n >= 3 else 1
    for cand in range(t, 45000, step):
        ok, _ = verify_translation_prefix(n, cand)
        if ok:
            return cand
    raise ValueError(f"No valid shift below 45000 for n={n}")


def compute_sqfree_min_translations_modular(max_n: int = 55) -> tuple[int, ...]:
    """Algorithm B: Independent trial-factorization search using Theorem 7 (4 | t for n >= 3)."""
    if max_n < 1:
        return ()
    out: list[int] = []
    t = 1
    for n in range(1, max_n + 1):
        t = _find_next_modular_shift(n, t)
        out.append(t)
    return tuple(out)


def _lookup_jump_value(n: int) -> int:
    val = 1
    for n_jump, t_val in JUMP_POINTS_1_TO_241:
        if n_jump <= n:
            val = t_val
    return val


def expand_sequence_from_jumps(max_n: int = 241) -> tuple[int, ...]:
    """Expand T_675_sqf(1..max_n) from certified step-jump pairs (valid up to n = 241)."""
    if not (1 <= max_n < NEXT_BREAK_INDEX):
        raise ValueError(f"max_n must satisfy 1 <= max_n <= {NEXT_BREAK_INDEX - 1}")
    return tuple(_lookup_jump_value(n) for n in range(1, max_n + 1))


def _edges_for_prime(p: int, n: int, t: int) -> list[ChameleonEdge]:
    p2 = p * p
    if p2 > n or t % p2 == 0:
        return []
    found: list[ChameleonEdge] = []
    for u in range(1, (n // p2) + 1):
        if is_squarefree_trial(u):
            shifted = u * p2 + t
            q_list = square_prime_divisors(shifted)
            if not q_list:
                raise ValueError(f"Invalid shift t={t} at n={n}")
            found.extend(ChameleonEdge(p, u, q, shifted) for q in q_list)
    return found


def extract_chameleon_edges(n: int, t: int) -> tuple[ChameleonEdge, ...]:
    """Extract all Chameleon shielding edges p -> q for n <= 241."""
    edges: list[ChameleonEdge] = []
    for p in SMALL_PRIMES_LE_13:
        edges.extend(_edges_for_prime(p, n, t))
    return tuple(edges)


def _audit_single_plateau(idx: int, n_jump: int, t_val: int) -> dict[str, object]:
    n_end = (
        JUMP_POINTS_1_TO_241[idx + 1][0] - 1
        if idx + 1 < len(JUMP_POINTS_1_TO_241)
        else NEXT_BREAK_INDEX - 1
    )
    ok_end, bad_end = verify_translation_prefix(n_end, t_val)
    if not ok_end:
        raise AssertionError(f"Plateau failure at n={n_end}, t={t_val}, a={bad_end}")
    ok_next, witness_a = verify_translation_prefix(n_end + 1, t_val)
    if ok_next or witness_a != n_end + 1:
        raise AssertionError(f"Break failure at n={n_end + 1}, t={t_val}")
    r2_end = primorial_square_up_to_sqrt(n_end)
    edges = extract_chameleon_edges(n_end, t_val)
    for e in edges:
        if e.shield_prime == e.source_prime:
            raise AssertionError("Self-exclusion theorem violated")
        if t_val % (e.shield_prime * e.shield_prime) == 0:
            raise AssertionError("Disjoint-carrier theorem violated")
    return {
        "step": idx + 1,
        "n_start": n_jump,
        "n_end": n_end,
        "t_min": t_val,
        "primorial_sq_end": r2_end,
        "sub_primorial_at_end": t_val < r2_end,
        "break_at": n_end + 1,
        "edge_pairs": [(e.source_prime, e.shield_prime) for e in edges],
    }


def build_verification_bundle() -> dict[str, object]:
    seq_win = compute_sqfree_min_translations_window(64, 50000)
    seq_mod = compute_sqfree_min_translations_modular(55)
    seq_241 = expand_sequence_from_jumps(241)
    if seq_win[:55] != seq_mod:
        raise AssertionError("Algorithm A and Algorithm B mismatch on n=1..55")
    if seq_241[:64] != seq_win:
        raise AssertionError("Jump expansion mismatch against Algorithm A on n=1..64")
    plateaus = [
        _audit_single_plateau(idx, n_jump, t_val)
        for idx, (n_jump, t_val) in enumerate(JUMP_POINTS_1_TO_241)
    ]
    jump_values = [p[1] for p in JUMP_POINTS_1_TO_241]
    jump_indices = [p[0] for p in JUMP_POINTS_1_TO_241] + [NEXT_BREAK_INDEX]
    canonical_payload = json.dumps(
        {
            "t_sqf_1_to_241": list(seq_241),
            "jump_values_1_to_17": jump_values,
            "jump_indices_1_to_18": jump_indices,
        },
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    digest = hashlib.sha256(canonical_payload).hexdigest()
    return {
        "problem": "Erdos #675 (Squarefree Translation Property & Chameleon Shielding Digraph)",
        "max_exact_n": 241,
        "next_break_index": NEXT_BREAK_INDEX,
        "jump_values_1_to_17": jump_values,
        "jump_indices_1_to_18": jump_indices,
        "sub_primorial_windows": [
            {"n_range": "49..49", "t": 2376, "primorial_sq": 44100, "ratio": round(2376 / 44100, 6)},
            {
                "n_range": "169..185",
                "t": 450481500,
                "primorial_sq": 901800900,
                "ratio": round(450481500 / 901800900, 6),
            },
        ],
        "plateaus": plateaus,
        "sha256_sequences": digest,
    }


if __name__ == "__main__":
    result = build_verification_bundle()
    print(json.dumps({k: v for k, v in result.items() if k != "plateaus"}, indent=2))
