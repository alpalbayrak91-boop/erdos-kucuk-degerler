#!/usr/bin/env python3
"""
AlpLab KONU-3-LEAN4-META-DENETIM | FLEX-202611292031-91D84D & IS-GUNDEM-01
Exact small-value computation, Lucas-Submask + Single-Digit Kummer O(1) engine (n <= 20000),
and dual-method verification for:
  - Erdos #1061 (FormalConjectures/ErdosProblems/1061.lean)
  - Erdos #1093 (FormalConjectures/ErdosProblems/1093.lean)
  - Erdos #1094 (FormalConjectures/ErdosProblems/1094.lean)
SPDX-License-Identifier: MIT
"""

from __future__ import annotations
import json
import math
import time
from typing import Dict, List, Optional, Tuple


def sieve_primes(limit: int) -> List[int]:
    if limit < 2:
        return []
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i, v in enumerate(is_p) if v]


def sigma_table(limit: int) -> List[int]:
    sig = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for m in range(d, limit + 1, d):
            sig[m] += d
    return sig


def compute_erdos_1061(max_x: int = 500) -> Dict[str, object]:
    sig = sigma_table(max_x)
    S_ord = [0] * (max_x + 1)
    U_unord = [0] * (max_x + 1)
    for s in range(2, max_x + 1):
        c_ord = 0
        c_unord = 0
        target = sig[s]
        for a in range(1, s):
            b = s - a
            if sig[a] + sig[b] == target:
                c_ord += 1
                if a <= b:
                    c_unord += 1
        S_ord[s] = S_ord[s - 1] + c_ord
        U_unord[s] = U_unord[s - 1] + c_unord
    for x in range(1, min(31, max_x + 1)):
        brute = sum(
            1 for a in range(1, x) for b in range(1, x - a + 1)
            if sig[a] + sig[b] == sig[a + b]
        )
        assert brute == S_ord[x], f"1061 mismatch at x={x}"
        assert S_ord[x] == 2 * U_unord[x], f"1061 parity mismatch at x={x}"
    return {
        "S_1_to_20": S_ord[1:21],
        "S_1_to_30": S_ord[1:31],
        "U_1_to_20": U_unord[1:21],
        "checkpoints": [
            {"x": x, "S": S_ord[x], "ratio": round(S_ord[x] / x, 6)}
            for x in [10, 20, 50, 100, 200, 500] if x <= max_x
        ],
    }


def has_carry_base_p(k: int, m: int, p: int) -> bool:
    while k > 0 and m > 0:
        if (k % p) + (m % p) >= p:
            return True
        k //= p
        m //= p
    return False


def is_k_smooth(val: int, k: int, primes: List[int]) -> bool:
    if val <= 0:
        return False
    x = val
    for p in primes:
        if p > k:
            break
        while x % p == 0:
            x //= p
    return x == 1


def deficiency(n: int, k: int, primes: List[int]) -> int:
    return sum(1 for i in range(k) if is_k_smooth(n - i, k, primes))


def lucas_disjoint_candidates(k: int, max_m: int, bit_width: int = 17) -> List[int]:
    """Enumerate all m <= max_m such that (k & m) == 0 (no binary carry in k + m)."""
    bits = [1 << b for b in range(bit_width) if not (k & (1 << b))]
    cands = [0]
    for bval in bits:
        if bval > max_m:
            break
        cands += [x + bval for x in cands if x + bval <= max_m]
    cands.sort()
    return cands


def compute_erdos_1093(
    max_k: int = 28,
    max_n_def1: int = 100000,
    max_n_gt1: int = 20000,
) -> Dict[str, object]:
    primes = sieve_primes(max(max_n_def1, max_n_gt1))
    min_n_def1: Dict[int, Optional[int]] = {1: None, 2: None}
    def_gt1: List[Tuple[int, int, int]] = []
    for k in range(3, max_k + 1):
        p_le_k = [p for p in primes[1:] if p <= k]
        cands = lucas_disjoint_candidates(k, max_n_def1 - k, bit_width=17)
        found = None
        for m in cands:
            if m < k:
                continue
            n = k + m
            if any(has_carry_base_p(k, m, p) for p in p_le_k):
                continue
            d = deficiency(n, k, primes)
            if d == 1 and found is None:
                found = n
            if d > 1 and n <= max_n_gt1:
                def_gt1.append((n, k, d))
        min_n_def1[k] = found
    for k in [3, 4, 5, 6, 7, 8, 9, 10, 11, 12]:
        n_w = min_n_def1[k]
        assert n_w is not None
        c = math.comb(n_w, k)
        assert all(c % p != 0 for p in primes if p <= k)
    def_gt1.sort()
    return {
        "min_n_def1_k1_to_k12": [[k, min_n_def1[k]] for k in range(1, 13)],
        "min_n_def1_k3_to_k28": {str(k): min_n_def1[k] for k in range(3, max_k + 1)},
        "min_n_def1_seq_k3_to_k12": [min_n_def1[k] for k in range(3, 13)],
        "def_gt1_n_le_20000": [[n, k, d] for (n, k, d) in def_gt1],
    }


def compute_erdos_1094(max_n: int = 20000) -> Dict[str, object]:
    """
    Scan all 1 <= k <= n // 2 up to n <= max_n (20000) using:
      1) Lucas binary carry filter: since max(n // k, k) >= 2 for all n >= 2k >= 2,
         any exception must have 2 not dividing C(n,k), i.e. (k & (n - k)) == 0.
      2) Single-digit Kummer theorem: for every prime p > k, k is a single base-p
         digit (k < p), so carry in k + (n - k) in base p occurs iff (n % p) < k.
    """
    primes = sieve_primes(max_n + 100)
    exc_floor: List[Tuple[int, int, int]] = []
    exc_real: List[Tuple[int, int, int]] = []
    bit_width = max_n.bit_length()
    for k in range(1, max_n // 2 + 1):
        max_m = max_n - k
        p_le_k = [p for p in primes[1:] if p <= k]
        cands = lucas_disjoint_candidates(k, max_m, bit_width=bit_width)
        for m in cands:
            if m < k:
                continue
            n = k + m
            if any(has_carry_base_p(k, m, p) for p in p_le_k):
                continue
            B = n // k if (n // k) >= k else k
            failed = False
            for p in primes:
                if p <= k:
                    continue
                if p > B:
                    break
                if (n % p) < k:
                    failed = True
                    break
            if not failed:
                mf = 0
                for p in primes:
                    if p <= B:
                        continue
                    if (n % p) < k:
                        mf = p
                        break
                exc_floor.append((n, k, mf))
                if mf * k > n and mf > k:
                    exc_real.append((n, k, mf))
    exc_floor.sort()
    exc_real.sort()
    assert exc_floor == exc_real, "Lean floor vs exact real mismatch!"
    for (n, k, mf) in exc_floor:
        c = math.comb(n, k)
        assert c % mf == 0
        for p in primes:
            if p < mf:
                assert c % p != 0
    return {
        "max_n": max_n,
        "exception_count": len(exc_floor),
        "exceptions": [[n, k, mf] for (n, k, mf) in exc_floor],
        "exceptional_n_dedup": sorted(set(n for (n, _, _) in exc_floor)),
        "exceptional_minfac": [mf for (_, _, mf) in exc_floor],
        "floor_vs_real_diff": 0,
    }


def main() -> None:
    t0 = time.time()
    out = {
        "erdos_1061": compute_erdos_1061(500),
        "erdos_1093": compute_erdos_1093(28, 100000, 20000),
        "erdos_1094": compute_erdos_1094(20000),
        "elapsed_s": round(time.time() - t0, 3),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
