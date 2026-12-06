#!/usr/bin/env python3
"""Independent NEON (COI=0, veira8897) blind verifier for OEIS-23357-449E5C-1 & -2.

Definitions:
  a(n) [offset 1]: Number of permutations pi of {1..n} such that
                   pi(i) XOR pi(i+1) is prime for all 1 <= i < n.
  c(n) [offset 3]: Number of undirected cyclic permutations (Hamiltonian cycles)
                   of {1..n} (n >= 3) such that adjacent bitwise XOR is prime.

Verification engines (written from scratch without reading producer code):
  1. Exhaustive permutation enumeration (n <= 9) for both a(n) and c(n).
  2. Held-Karp bitmask dynamic programming (n <= 15) for both a(n) and c(n).
  3. Structural Cayley-subgraph audit: vertex 9 degree-2 bottleneck in G_9,
     and involutive isomorphism a(2^k - 1) == b(2^k - 1) on {0..2^k-2}.
"""

from __future__ import annotations

import itertools
import json
from typing import Dict, List


CLAIMED_A: List[int] = [
    1, 2, 2, 4, 4, 40, 156, 224, 216, 2254, 6446, 22228, 38448, 441504
]
CLAIMED_C: List[int] = [
    0, 0, 0, 2, 6, 6, 3, 50, 125, 376, 492, 6234
]


def is_prime(num: int) -> bool:
    if num < 2:
        return False
    if num == 2:
        return True
    if num % 2 == 0:
        return False
    d = 3
    while d * d <= num:
        if num % d == 0:
            return False
        d += 2
    return True


def build_xor_prime_adj(n: int, start_val: int = 1) -> List[int]:
    """Return bitmask adjacency list on vertices 0..n-1 labeled start_val..start_val+n-1."""
    adj = [0] * n
    for i in range(n):
        vi = i + start_val
        mask = 0
        for j in range(n):
            if i != j and is_prime(vi ^ (j + start_val)):
                mask |= 1 << j
        adj[i] = mask
    return adj


def brute_force_paths(n: int, start_val: int = 1) -> int:
    if n == 1:
        return 1
    vals = range(start_val, start_val + n)
    total = 0
    for perm in itertools.permutations(vals):
        ok = True
        for i in range(n - 1):
            if not is_prime(perm[i] ^ perm[i + 1]):
                ok = False
                break
        if ok:
            total += 1
    return total


def brute_force_undirected_cycles(n: int, start_val: int = 1) -> int:
    if n < 3:
        return 0
    first = start_val
    rest = range(start_val + 1, start_val + n)
    directed = 0
    for tail in itertools.permutations(rest):
        if not is_prime(first ^ tail[0]):
            continue
        if not is_prime(tail[-1] ^ first):
            continue
        ok = True
        for i in range(n - 2):
            if not is_prime(tail[i] ^ tail[i + 1]):
                ok = False
                break
        if ok:
            directed += 1
    assert directed % 2 == 0
    return directed // 2


def held_karp_paths(n: int, start_val: int = 1) -> int:
    if n == 1:
        return 1
    adj = build_xor_prime_adj(n, start_val)
    full = (1 << n) - 1
    dp: List[Dict[int, int]] = [{} for _ in range(1 << n)]
    for i in range(n):
        dp[1 << i][i] = 1
    for mask in range(1, full):
        cur = dp[mask]
        if not cur:
            continue
        rem = full ^ mask
        for u, ways in cur.items():
            nxt = adj[u] & rem
            while nxt:
                lsb = nxt & -nxt
                v = lsb.bit_length() - 1
                nd = dp[mask | lsb]
                nd[v] = nd.get(v, 0) + ways
                nxt ^= lsb
    return sum(dp[full].values())


def held_karp_undirected_cycles(n: int, start_val: int = 1) -> int:
    if n < 3:
        return 0
    adj = build_xor_prime_adj(n, start_val)
    m = n - 1
    full = (1 << m) - 1
    dp: List[Dict[int, int]] = [{} for _ in range(1 << m)]
    for v in range(1, n):
        if adj[0] & (1 << v):
            dp[1 << (v - 1)][v - 1] = 1
    for mask in range(1, full):
        cur = dp[mask]
        if not cur:
            continue
        rem = full ^ mask
        for ui, ways in cur.items():
            nxt = (adj[ui + 1] >> 1) & rem
            while nxt:
                lsb = nxt & -nxt
                vi = lsb.bit_length() - 1
                nd = dp[mask | lsb]
                nd[vi] = nd.get(vi, 0) + ways
                nxt ^= lsb
    directed = 0
    for ui, ways in dp[full].items():
        if adj[ui + 1] & 1:
            directed += ways
    assert directed % 2 == 0
    return directed // 2


def main() -> None:
    bf_a = [brute_force_paths(n) for n in range(1, 9)]
    bf_c = [brute_force_undirected_cycles(n) for n in range(3, 10)]
    hk_a = [held_karp_paths(n) for n in range(1, 16)]
    hk_c = [held_karp_undirected_cycles(n) for n in range(3, 16)]

    assert bf_a == hk_a[:8], f"BF vs HK mismatch for a(n): {bf_a} != {hk_a[:8]}"
    assert bf_c == hk_c[:7], f"BF vs HK mismatch for c(n): {bf_c} != {hk_c[:7]}"
    assert hk_a[:14] == CLAIMED_A, f"Claimed a(1..14) mismatch: {hk_a[:14]}"
    assert hk_c[:12] == CLAIMED_C, f"Claimed c(3..14) mismatch: {hk_c[:12]}"

    # Degree-2 bottleneck at n=9
    adj9 = build_xor_prime_adj(9, 1)
    deg9_v9 = [j + 1 for j in range(9) if (adj9[8] >> j) & 1]
    assert deg9_v9 == [2, 4], f"Unexpected neighbors of 9 in G_9: {deg9_v9}"

    # Cayley complement symmetry at n=7 (2^3 - 1)
    b7 = held_karp_paths(7, start_val=0)
    assert b7 == hk_a[6] == 156

    summary = {
        "status": "VERIFIED_OK",
        "a_1_to_15": hk_a,
        "c_3_to_15": hk_c,
        "matches_claimed_a_1_14": True,
        "matches_claimed_c_3_14": True,
        "vertex_9_neighbors_in_G9": deg9_v9,
        "cayley_complement_n7_equal": b7 == hk_a[6],
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
