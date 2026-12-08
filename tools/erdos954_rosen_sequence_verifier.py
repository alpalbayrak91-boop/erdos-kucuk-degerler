"""Exact verifier and excess-growth analyzer for Erdos Problem #954 (Rosen's sequence).

Matches the formal definition in google-deepmind/formal-conjectures:
  FormalConjectures/ErdosProblems/954.lean
  a_0 = 0, a_1 = 1,
  a_{k+1} = min { n : #{(i, j) : 0 <= i <= j <= k, 1 <= j, a_i + a_j <= n} < n }.
"""

from __future__ import annotations

import bisect
import json
import math
from typing import Dict, List, Tuple


def pair_count_bruteforce(seq: List[int], m: int, n: int) -> int:
    """Direct O(m^2) implementation matching Lean's `Erdos954.pairCount`."""
    cnt = 0
    for i in range(m + 1):
        for j in range(max(1, i), m + 1):
            if seq[i] + seq[j] <= n:
                cnt += 1
    return cnt


def rosen_sequence(num_terms: int) -> List[int]:
    """Compute a_0, ..., a_{num_terms-1} exactly using maintained sorted pair sums."""
    if num_terms <= 0:
        return []
    if num_terms == 1:
        return [0]
    seq = [0, 1]
    # Maintain sorted list of a_i + a_j for 0 <= i <= j <= k, j >= 1
    # Initially k = 1: pairs (0,1)->1 and (1,1)->2
    pair_sums: List[int] = [1, 2]
    for k in range(1, num_terms - 1):
        # By Erdos954.rosen_lt_succ, a_{k+1} > a_k.
        n = seq[-1] + 1
        while True:
            c = bisect.bisect_right(pair_sums, n)
            if c < n:
                break
            # Next candidate cannot be smaller than c + 1 because count is non-decreasing
            n = max(n + 1, c)
            if bisect.bisect_right(pair_sums, n) < n:
                break
            n += 1
        # Safety check: verify n is indeed the minimal integer with count < n
        assert bisect.bisect_right(pair_sums, n) < n
        assert bisect.bisect_right(pair_sums, n - 1) >= n - 1
        seq.append(n)
        # Insert new pairs (i, k+1) for 0 <= i <= k+1
        new_sums = [seq[i] + n for i in range(len(seq))]
        pair_sums.extend(new_sums)
        pair_sums.sort()
    return seq


def analyze_excess(num_terms: int = 260) -> Dict[str, object]:
    """Compute Rosen's sequence and exact solutionCount(x) - x for x <= a_{num_terms-1} - 1."""
    seq = rosen_sequence(num_terms)
    x_max = seq[-1] - 1
    # Build histogram of all pair sums a_i + a_j <= x_max with 0 <= i <= j, j >= 1
    hist = [0] * (x_max + 1)
    for j in range(1, len(seq)):
        aj = seq[j]
        if aj > x_max:
            break
        for i in range(j + 1):
            s = seq[i] + aj
            if s <= x_max:
                hist[s] += 1
            else:
                break
    running = 0
    min_excess = 10**9
    max_excess = -1
    max_excess_x = 0
    record_x: List[int] = []
    record_val: List[int] = []
    checkpoints = {}
    target_cps = {10, 50, 100, 500, 1000, 5000, 10000, 20000, x_max}
    for x in range(0, x_max + 1):
        running += hist[x]
        ex = running - x
        if ex < min_excess:
            min_excess = ex
        if ex > max_excess:
            max_excess = ex
            max_excess_x = x
            record_x.append(x)
            record_val.append(ex)
        if x in target_cps:
            alpha = math.log(max_excess) / math.log(x) if x > 1 and max_excess > 0 else 0.0
            checkpoints[str(x)] = {
                "solution_count": running,
                "excess": ex,
                "max_excess_up_to_x": max_excess,
                "max_excess_at_x": max_excess_x,
                "effective_exponent": round(alpha, 6),
            }
    return {
        "num_terms": num_terms,
        "first_20_terms": seq[:20],
        "last_term": seq[-1],
        "x_max": x_max,
        "min_excess": min_excess,
        "max_excess": max_excess,
        "max_excess_x": max_excess_x,
        "record_x_first_15": record_x[:15],
        "record_val_first_15": record_val[:15],
        "checkpoints": checkpoints,
    }


if __name__ == "__main__":
    report = analyze_excess(260)
    print(json.dumps(report, indent=2))
