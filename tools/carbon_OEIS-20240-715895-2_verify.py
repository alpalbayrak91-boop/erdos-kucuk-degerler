#!/usr/bin/env python3
"""
Independent Carbon Blind Referee Verification Script
Candidate: OEIS-20240-715895-2
Package:   OEIS-KOR-HAKEM-CARBON-20240-715895
Account:   hortazork (COI=0; producer code was never read)

Definition (offset 0):
  a(n) = Number of bases (size-n subsets with a system of distinct
  representatives) in the transversal matroid of all nonempty
  subintervals [a, d] of {1, ..., n}.

Three independent verification layers:
  1. Exhaustive brute-force Hall's interval condition (n = 0..5).
  2. Exhaustive brute-force Kuhn/DFS bipartite matching (n = 0..5).
  3. Earliest-Deadline-First (EDF) Catalan-ballot dynamic programming
     (n = 0..13), verifying all 12 claimed terms (n = 0..11) and
     extending with two new terms a(12) and a(13).
"""

import hashlib
import json
import sys
import time
from itertools import combinations


CLAIMED_TERMS = [
    1,
    1,
    3,
    18,
    171,
    2262,
    38575,
    806760,
    19991562,
    572509234,
    18595355384,
    675135880692,
]
EXPECTED_TERMS_SHA256 = (
    "5d8830e37cf803d19bab41c5f198b25f3e774bbcaf05d1778e34546f909310ad"
)


def all_subintervals(n: int):
    return [(a, d) for a in range(1, n + 1) for d in range(a, n + 1)]


def satisfies_hall_intervals(subset, n: int) -> bool:
    """
    For intervals on {1..n}, Hall's Marriage Theorem reduces to checking
    only contiguous intervals [i, j]: the number of chosen intervals
    contained in [i, j] must be at most j - i + 1.
    """
    for i in range(1, n + 1):
        for j in range(i, n + 1):
            cnt = sum(1 for a, d in subset if i <= a and d <= j)
            if cnt > j - i + 1:
                return False
    return True


def count_bruteforce_hall(n: int) -> int:
    if n == 0:
        return 1
    intervals = all_subintervals(n)
    return sum(
        1 for comb in combinations(intervals, n) if satisfies_hall_intervals(comb, n)
    )


def has_perfect_matching_kuhn(subset, n: int) -> bool:
    """Standard augmenting-path bipartite matching between subset and {1..n}."""
    match_pt = {}

    def dfs(idx, seen):
        a, d = subset[idx]
        for x in range(a, d + 1):
            if x in seen:
                continue
            seen.add(x)
            if x not in match_pt or dfs(match_pt[x], seen):
                match_pt[x] = idx
                return True
        return False

    for idx in range(len(subset)):
        if not dfs(idx, set()):
            return False
    return True


def count_bruteforce_kuhn(n: int) -> int:
    if n == 0:
        return 1
    intervals = all_subintervals(n)
    return sum(
        1 for comb in combinations(intervals, n) if has_perfect_matching_kuhn(comb, n)
    )


def count_bases_edf_dp(n: int) -> int:
    """
    Earliest-Deadline-First (EDF) dynamic programming.
    Scans left endpoints x = 1..n. State is the tuple of multiplicities
    (c_x, c_{x+1}, ..., c_n) of active unmatched intervals by right endpoint.
    Before popping the earliest deadline for x, the Hall invariant requires:
      sum_{r=0..j} c[r] <= j + 1 for all j = 0..(n-x), and total sum >= 1.
    Popping the smallest index with positive count preserves the invariant
    and guarantees c[0] == 0 before shifting to x + 1.
    """
    if n == 0:
        return 1
    dp = {(0,) * n: 1}
    for x in range(1, n + 1):
        m = n - x + 1
        for i in range(m):
            new_dp = {}
            for state, ways in dp.items():
                new_dp[state] = new_dp.get(state, 0) + ways
                prefix = sum(state[:i])
                ok = True
                for j in range(i, m):
                    prefix += state[j]
                    if prefix + 1 > j + 1:
                        ok = False
                        break
                if ok:
                    nxt = state[:i] + (state[i] + 1,) + state[i + 1 :]
                    new_dp[nxt] = new_dp.get(nxt, 0) + ways
            dp = new_dp

        next_dp = {}
        for state, ways in dp.items():
            min_idx = -1
            for idx, val in enumerate(state):
                if val > 0:
                    min_idx = idx
                    break
            if min_idx == -1:
                continue
            lst = list(state)
            lst[min_idx] -= 1
            if lst[0] != 0:
                raise RuntimeError("EDF invariant violated")
            nxt = tuple(lst[1:])
            next_dp[nxt] = next_dp.get(nxt, 0) + ways
        dp = next_dp
    return dp.get((), 0)


def main() -> int:
    t0 = time.time()

    # Layer 1 & 2: Brute-force cross-checks for n = 0..5
    hall_terms = [count_bruteforce_hall(n) for n in range(6)]
    kuhn_terms = [count_bruteforce_kuhn(n) for n in range(6)]
    assert hall_terms == CLAIMED_TERMS[:6], f"Hall mismatch: {hall_terms}"
    assert kuhn_terms == CLAIMED_TERMS[:6], f"Kuhn mismatch: {kuhn_terms}"

    # Layer 3: EDF DP for n = 0..13 (verifies all 12 claimed + 2 new terms)
    dp_terms = [count_bases_edf_dp(n) for n in range(14)]
    assert dp_terms[: len(CLAIMED_TERMS)] == CLAIMED_TERMS, (
        f"EDF DP mismatch: {dp_terms[:len(CLAIMED_TERMS)]}"
    )

    canonical_json = json.dumps(dp_terms[: len(CLAIMED_TERMS)], separators=(",", ":"))
    terms_sha256 = hashlib.sha256(canonical_json.encode("utf-8")).hexdigest()
    assert terms_sha256 == EXPECTED_TERMS_SHA256, (
        f"SHA256 mismatch: {terms_sha256} != {EXPECTED_TERMS_SHA256}"
    )

    result = {
        "aday_id": "OEIS-20240-715895-2",
        "offset": 0,
        "layer1_hall_n0_5": hall_terms,
        "layer2_kuhn_n0_5": kuhn_terms,
        "layer3_edf_dp_n0_11": dp_terms[:12],
        "new_terms_n12_13": {"12": dp_terms[12], "13": dp_terms[13]},
        "all_12_claimed_match": True,
        "dogrulanan_terimler_sha256": terms_sha256,
        "elapsed_sec": round(time.time() - t0, 3),
    }
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
