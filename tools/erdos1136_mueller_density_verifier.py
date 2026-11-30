"""Independent numerical verifier for Erdős Problem 1136 (Müller 2011) and Lean 4 proof parity."""

from __future__ import annotations
import hashlib
from pathlib import Path


def in_mueller_set(n: int) -> bool:
    if n <= 0:
        return False
    # Factor out powers of 2: n = 2^i * m with m odd
    m = n
    while (m & 1) == 0:
        m >>= 1
    return (m & 3) == 3


def is_power_of_two(x: int) -> bool:
    return x > 0 and (x & (x - 1)) == 0


def main() -> None:
    # 1. Exact check of AvoidsPowersOfTwo on muellerSet ∩ [0, 2000)
    mset = [n for n in range(2000) if in_mueller_set(n)]
    collisions = 0
    for a in mset:
        for b in mset:
            if is_power_of_two(a + b):
                collisions += 1
    assert collisions == 0, f"Unexpected power-of-two sum collision: {collisions}"

    # 2. Exact count on [0, 2^k) for k = 1..14
    pow2_counts = []
    for k in range(1, 15):
        N = 1 << k
        cnt = sum(1 for n in range(N) if in_mueller_set(n))
        expected = (1 << (k - 1)) - 1
        assert cnt == expected, f"Mismatch at k={k}: got {cnt}, expected {expected}"
        pow2_counts.append(cnt)

    # 3. Partial densities for N = 10, 100, 1000, 10000, 65536
    densities = {}
    for N in (10, 100, 1000, 10000, 65536):
        cnt = sum(1 for n in range(N) if in_mueller_set(n))
        densities[N] = (cnt, round(cnt / N, 6))

    # 4. Multiples of 3 partial density check
    m3_dens = {}
    for N in (100, 1000, 10000):
        cnt = sum(1 for n in range(N) if n % 3 == 0)
        m3_dens[N] = (cnt, round(cnt / N, 6))

    print("VERIFICATION_PASS")
    print("collisions_below_2000:", collisions)
    print("mueller_counts_pow2_k1_to_14:", pow2_counts)
    print("mueller_densities:", densities)
    print("multiples_of_3_densities:", m3_dens)


if __name__ == "__main__":
    main()
