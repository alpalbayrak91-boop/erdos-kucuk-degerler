# SPDX-License-Identifier: MIT
"""Exact exhaustive verifier for Erdos Problem #43 (Disjoint-Difference Sidon Pairs).

Computes for each N in 1..max_n:
  - f(N): maximum cardinality of a Sidon subset of {1..N}
  - C(f(N), 2): maximum positive-difference count of a single Sidon subset
  - M(N): maximum C(|A|, 2) + C(|B|, 2) over Sidon subsets A, B of {1..N} with (A-A) cap (B-B) = {0}
  - M_eq(N): same maximum restricted to |A| = |B|
  - Exact witnesses and assertion checks against trivial bound N - 1.
"""

from __future__ import annotations

import argparse
import json
import sys
from typing import Dict, List, Tuple


def pos_diffs(seq: List[int]) -> List[int]:
    return [seq[j] - seq[i] for i in range(len(seq)) for j in range(i + 1, len(seq))]


def is_sidon_in_range(seq: List[int], n: int) -> bool:
    if any(seq[i] >= seq[i + 1] for i in range(len(seq) - 1)):
        return False
    if any(x < 1 or x > n for x in seq):
        return False
    diffs = pos_diffs(seq)
    return len(diffs) == len(set(diffs))


def all_sidon_sets(n: int) -> List[Tuple[Tuple[int, ...], int]]:
    results: List[Tuple[Tuple[int, ...], int]] = []

    def backtrack(start: int, cur: List[int], used_mask: int) -> None:
        results.append((tuple(cur), used_mask))
        for x in range(start, n + 1):
            new_mask = 0
            ok = True
            for a in cur:
                bit = 1 << (x - a)
                if (used_mask & bit) or (new_mask & bit):
                    ok = False
                    break
                new_mask |= bit
            if ok:
                cur.append(x)
                backtrack(x + 1, cur, used_mask | new_mask)
                cur.pop()

    backtrack(1, [], 0)
    return results


def scan_n(n: int) -> Dict[str, object]:
    sidons = all_sidon_sets(n)
    f_n = max(len(s) for s, _ in sidons)
    c2_fn = f_n * (f_n - 1) // 2
    best_by_mask: Dict[int, Tuple[int, Tuple[int, ...]]] = {}
    for s, mask in sidons:
        c2 = len(s) * (len(s) - 1) // 2
        prev = best_by_mask.get(mask)
        if prev is None or c2 > prev[0]:
            best_by_mask[mask] = (c2, s)
    items = list(best_by_mask.items())
    best_sum = -1
    best_pair: Tuple[List[int], List[int]] = ([], [])
    best_eq_sum = -1
    best_eq_pair: Tuple[List[int], List[int]] = ([], [])
    for i, (m1, (c1, s1)) in enumerate(items):
        for j in range(i, len(items)):
            m2, (c2, s2) = items[j]
            if (m1 & m2) == 0:
                tot = c1 + c2
                if tot > best_sum:
                    best_sum = tot
                    best_pair = (list(s1), list(s2))
                if len(s1) == len(s2) and tot > best_eq_sum:
                    best_eq_sum = tot
                    best_eq_pair = (list(s1), list(s2))

    # Independent self-checks
    a_w, b_w = best_pair
    assert is_sidon_in_range(a_w, n) and is_sidon_in_range(b_w, n)
    assert set(pos_diffs(a_w)).isdisjoint(set(pos_diffs(b_w)))
    assert len(pos_diffs(a_w)) + len(pos_diffs(b_w)) == best_sum
    assert best_sum <= n - 1

    a_eq, b_eq = best_eq_pair
    assert len(a_eq) == len(b_eq)
    assert is_sidon_in_range(a_eq, n) and is_sidon_in_range(b_eq, n)
    assert set(pos_diffs(a_eq)).isdisjoint(set(pos_diffs(b_eq)))
    assert len(pos_diffs(a_eq)) + len(pos_diffs(b_eq)) == best_eq_sum
    assert best_eq_sum <= best_sum

    return {
        "N": n,
        "f_N": f_n,
        "choose2_fN": c2_fn,
        "max_pair_sum": best_sum,
        "excess": best_sum - c2_fn,
        "witness_pair": [a_w, b_w],
        "max_equal_size_sum": best_eq_sum,
        "equal_size_excess": best_eq_sum - c2_fn,
        "equal_size_witness": [a_eq, b_eq],
        "trivial_cap": n - 1,
    }


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Erdos #43 exact small-N Sidon pair verifier")
    parser.add_argument("--max-n", type=int, default=14, help="Maximum N (default: 14)")
    args = parser.parse_args(argv)
    rows = [scan_n(n) for n in range(1, args.max_n + 1)]
    print(json.dumps(rows, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
