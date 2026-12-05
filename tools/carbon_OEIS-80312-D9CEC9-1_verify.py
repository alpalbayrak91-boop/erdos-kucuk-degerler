#!/usr/bin/env python3
"""Independent blind-referee (CARBON) verifier for OEIS-80312-D9CEC9-1.

Computes a(n): maximum cardinality of a subset S of Z_n that is simultaneously
  (1) sum-free: for all x, y in S, (x + y) mod n not in S; and
  (2) nonzero square-difference-free: for all x, y in S, (x - y) mod n is not
      a nonzero quadratic residue modulo n.

Verification strategy:
  - Exact exhaustive enumeration over all subsets for n = 1..18.
  - Exact bitmask branch-and-bound with explicit witness certification for n = 1..60.
  - Cross-check between exhaustive enumeration and branch-and-bound on n = 1..18.
"""
import hashlib
import pathlib
import time


def nonzero_squares_mod(n: int) -> set[int]:
    return {(k * k) % n for k in range(n)} - {0}


def verify_witness(n: int, subset: list[int]) -> bool:
    nz_sq = nonzero_squares_mod(n)
    s_set = set(subset)
    if len(s_set) != len(subset):
        return False
    if 0 in s_set:
        return False
    for x in subset:
        if not (1 <= x < n):
            return False
        for y in subset:
            if (x + y) % n in s_set:
                return False
            if (x - y) % n in nz_sq:
                return False
    return True


def exact_exhaustive(n: int) -> int:
    nz_sq = nonzero_squares_mod(n)
    best = 0
    for mask in range(0, 1 << n, 2):  # bit 0 always 0 (0+0=0 forbids 0)
        if mask.bit_count() <= best:
            continue
        elems = [i for i in range(1, n) if (mask >> i) & 1]
        valid = True
        for x in elems:
            for y in elems:
                if (mask >> ((x + y) % n)) & 1 or ((x - y) % n) in nz_sq:
                    valid = False
                    break
            if not valid:
                break
        if valid:
            best = len(elems)
    return best


def exact_branch_and_bound(n: int) -> tuple[int, list[int]]:
    if n <= 1:
        return 0, []
    nz_sq = nonzero_squares_mod(n)
    all_mask = ((1 << n) - 1) ^ 1  # bits 1..n-1

    # Static pairwise compatibility mask: forbids x-y in nz_sq, y-x in nz_sq, 2x=y, 2y=x
    compat = [0] * n
    for x in range(1, n):
        forb = 1 << x
        for sq in nz_sq:
            forb |= 1 << ((x + sq) % n)
            forb |= 1 << ((x - sq) % n)
        forb |= 1 << ((2 * x) % n)
        for y in range(1, n):
            if (2 * y) % n == x:
                forb |= 1 << y
        compat[x] = all_mask & ~forb

    best_sz = 0
    best_subset: list[int] = []

    def search(chosen: list[int], candidates: int, depth: int) -> None:
        nonlocal best_sz, best_subset
        if depth > best_sz:
            best_sz = depth
            best_subset = list(chosen)
        if depth + candidates.bit_count() <= best_sz:
            return
        rem = candidates
        while rem:
            if depth + rem.bit_count() <= best_sz:
                return
            lowbit = rem & -rem
            v = lowbit.bit_length() - 1
            rem ^= lowbit
            nxt = rem & compat[v]
            if depth + 1 + nxt.bit_count() <= best_sz:
                continue
            sum_forb = 0
            for u in chosen:
                sum_forb |= 1 << ((u + v) % n)
                sum_forb |= 1 << ((u - v) % n)
                sum_forb |= 1 << ((v - u) % n)
            nxt &= ~sum_forb
            chosen.append(v)
            search(chosen, nxt, depth + 1)
            chosen.pop()

    search([], all_mask, 0)
    assert verify_witness(n, best_subset), f"Witness check failed at n={n}"
    return best_sz, best_subset


def main() -> None:
    claimed = [
        0, 1, 1, 2, 2, 1, 1, 3, 3, 2,
        1, 3, 3, 1, 2, 6, 3, 3, 1, 4,
        3, 1, 1, 4, 10, 3, 3, 4, 4, 2,
    ]
    t0 = time.perf_counter()
    for n in range(1, 19):
        bf = exact_exhaustive(n)
        bb, _ = exact_branch_and_bound(n)
        assert bf == bb, f"Exhaustive vs B&B mismatch at n={n}: {bf} != {bb}"
    t_bf = time.perf_counter() - t0

    t1 = time.perf_counter()
    computed = []
    witnesses = {}
    for n in range(1, 61):
        sz, w = exact_branch_and_bound(n)
        computed.append(sz)
        if n in (1, 4, 8, 9, 16, 25, 32, 36, 49, 50, 60):
            witnesses[n] = w
    t_bb = time.perf_counter() - t1

    match_30 = computed[:30] == claimed
    sha256 = hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()
    print(f"kod_sha256={sha256}")
    print(f"exhaustive_check_n1_18=PASS ({t_bf:.3f}s)")
    print(f"bb_compute_n1_60=PASS ({t_bb:.3f}s)")
    print(f"match_claimed_30={match_30}")
    print(f"terms_1_30={computed[:30]}")
    print(f"terms_31_60={computed[30:]}")
    for k, v in witnesses.items():
        print(f"witness[{k}] (len={len(v)}): {v}")


if __name__ == "__main__":
    main()
