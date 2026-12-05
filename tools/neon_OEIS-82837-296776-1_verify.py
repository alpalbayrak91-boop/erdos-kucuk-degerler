#!/usr/bin/env python3
"""Independent Neon blind-referee verification for OEIS-82837-296776-1.

Sequence: S(k) = sum_{x = a(k)}^{a(k+1)-1} (solutionCount(x) - x) for k >= 0,
where a(0) = 0 and a(1), a(2), ... is Rosen's sequence (Erdos Problem 954, OEIS A390642),
and solutionCount(x) = |{(i, j) : 0 <= i <= j, j >= 1, a(i) + a(j) <= x}|.

Written from scratch without reading the producer's code.
"""

import hashlib
import json
import time

A390642_PUBLISHED_55 = [
    1, 3, 5, 9, 13, 17, 24, 31, 38, 45, 53, 61, 75, 87, 97, 112, 124, 139,
    147, 175, 182, 205, 219, 242, 265, 277, 309, 313, 349, 378, 386, 430,
    445, 478, 480, 546, 548, 603, 615, 669, 677, 718, 769, 776, 836, 840,
    905, 907, 1000, 1007, 1066, 1072, 1074, 1202, 1204,
]

CLAIMED_TERMS = [
    0, 0, 0, 1, 1, 1, 5, 2, 1, 1, 5, 9, 26, 14, 9, 18, 10, 16, 9, 64,
    5, 53, 20, 57, 35, 14, 74, 1, 138, 80, 6,
]


def build_rosen_histogram(num_pos_terms: int) -> list[int]:
    """Method A: incremental pair-sum frequency map for 0 <= i <= j, j >= 1."""
    a = [0, 1]
    freq: dict[int, int] = {1: 1, 2: 1}
    while len(a) <= num_pos_terms:
        n = 0
        cum = 0
        while True:
            cum += freq.get(n, 0)
            if cum < n:
                break
            n += 1
        for prev in a:
            s = prev + n
            freq[s] = freq.get(s, 0) + 1
        freq[n + n] = freq.get(n + n, 0) + 1
        a.append(n)
    return a


def build_rosen_oeis_direct(num_pos_terms: int) -> list[int]:
    """Method B: direct 1-indexed OEIS A390642 definition."""
    seq = [1]
    for n in range(2, num_pos_terms + 1):
        sums = sorted(seq[i] + seq[j] for j in range(n - 1) for i in range(j + 1))
        k = 0
        pos = 0
        total = len(sums)
        while True:
            while pos < total and sums[pos] <= k:
                pos += 1
            if pos < k - n + 1:
                break
            k += 1
        seq.append(k)
    return [0] + seq


def compute_interval_excess(a: list[int], max_k: int) -> list[int]:
    """Compute S(k) = sum_{x=a[k]}^{a[k+1]-1} (solutionCount(x) - x) for k=0..max_k."""
    max_x = a[max_k + 1] - 1
    delta = [0] * (max_x + 1)
    for j in range(1, len(a)):
        if a[j] > max_x:
            break
        for i in range(0, j + 1):
            s = a[i] + a[j]
            if s <= max_x:
                delta[s] += 1

    sol = [0] * (max_x + 1)
    acc = 0
    for x in range(max_x + 1):
        acc += delta[x]
        sol[x] = acc
        if sol[x] < x:
            raise AssertionError(f"Rosen invariant violated at x={x}: {sol[x]} < {x}")

    return [sum(sol[x] - x for x in range(a[k], a[k + 1])) for k in range(max_k + 1)]


def main() -> None:
    t0 = time.perf_counter()
    a_hist = build_rosen_histogram(55)
    a_oeis = build_rosen_oeis_direct(55)
    assert a_hist == a_oeis, "Rosen construction methods disagree"
    assert a_hist[1:] == A390642_PUBLISHED_55, "Mismatch with OEIS A390642"

    s_all = compute_interval_excess(a_hist, 54)
    s_31 = s_all[:31]
    assert s_31 == CLAIMED_TERMS, f"Claimed terms mismatch: {s_31}"

    terms_sha256 = hashlib.sha256(
        json.dumps(s_31, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    elapsed = time.perf_counter() - t0

    print(
        json.dumps(
            {
                "aday_id": "OEIS-82837-296776-1",
                "a390642_55_verified": True,
                "methods_agree": True,
                "claimed_31_exact_match": True,
                "dogrulanan_terimler": s_31,
                "dogrulanan_terimler_sha256": terms_sha256,
                "bonus_terms_k31_to_k54": s_all[31:55],
                "elapsed_sec": round(elapsed, 4),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
