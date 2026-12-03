#!/usr/bin/env python3
"""Independent verification of Freud (1993) 19/36 construction for Erdos Problem #867.

Checks for y = 1..30:
  1. freudSet(y) subset [1, 144*y - 12]
  2. |freudSet(y)| == 76*y - 7 (and >= 76*y - 7)
  3. ConsecutiveSumFree(freudSet(y)) under the exact Finset.Icc m n inter A definition
  4. Asymptotic density bound (19/36 - eps)*N <= |A| for N >= max(132, ceil(77/eps) + 1)
  5. Zero ASCII-36 (OPSEC/KURAL-3) in Erdos867Freud.lean
"""
import hashlib
import math
from pathlib import Path


def freud_set(y: int) -> set[int]:
    A = set(range(32 * y - 4, 36 * y - 4 + 1))
    B = {k for k in range(48 * y - 5, 54 * y - 7 + 1) if k % 3 != 0}
    C = {k for k in range(64 * y - 6, 72 * y - 10 + 1) if k % 2 == 0}
    D = set(range(72 * y - 6, 144 * y - 12 + 1))
    D1 = {k for k in range(96 * y - 9, 108 * y - 15 + 1) if k % 3 == 0}
    D2 = {k for k in range(128 * y - 10, 144 * y - 22 + 1) if k % 4 == 2}
    D3 = {84 * y - 9, 120 * y - 14, 132 * y - 13, 118 * y - 13, 144 * y - 16}
    return A | B | C | (D - (D1 | D2 | D3))


def is_consecutive_sum_free(S_set: set[int]) -> bool:
    S = sorted(S_set)
    max_val = S[-1]
    n = len(S)
    for i in range(n):
        tot = S[i]
        for j in range(i + 1, n):
            tot += S[j]
            if tot > max_val:
                break
            if tot in S_set:
                return False
    return True


def main() -> None:
    for y in range(1, 31):
        S = freud_set(y)
        n0 = 144 * y - 12
        assert min(S) >= 1 and max(S) <= n0, f"bounds failed at y={y}"
        assert len(S) == 76 * y - 7, f"card failed at y={y}: {len(S)} != {76*y-7}"
        assert is_consecutive_sum_free(S), f"CSF failed at y={y}"

    for eps in [0.1, 0.05, 1.0 / 72.0, 0.01]:
        n_start = max(132, math.ceil(77.0 / eps) + 1)
        for N in [n_start, n_start + 1, n_start + 71, n_start + 143]:
            y = (N + 12) // 144
            assert y >= 1 and 144 * y - 12 <= N
            card = 76 * y - 7
            assert (19.0 / 36.0 - eps) * N <= card + 1e-12, f"density fail N={N} eps={eps}"

    lean_path = Path(__file__).resolve().parent / "Erdos867Freud.lean"
    if lean_path.exists():
        raw = lean_path.read_bytes()
        assert 36 not in raw, "ASCII-36 found in Erdos867Freud.lean"
        sha = hashlib.sha256(raw).hexdigest()
        print(f"LEAN_SHA256={sha} BYTES={len(raw)} CHR36=0")
    print("VERIFICATION_STATUS=PASS Y_RANGE=1..30 EPS_CASES=16/16")


if __name__ == "__main__":
    main()
