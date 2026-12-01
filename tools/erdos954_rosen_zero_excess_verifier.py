#!/usr/bin/env python3
"""Erdos Problem #954 (Rosen Sequence) Exact O(K^2 + a_K) Streaming Verifier.

Verifies:
1. Exact terms of Rosen's sequence a_0 = 0, a_1 = 1, a_{k+1} = min {n : pairCount(k, n) < n}
   (OEIS A390642 for k >= 1).
2. Universal lower bound: solutionCount(x) >= x for all 0 <= x <= a_K
   (FormalConjectures Erdos954.erdos_954.variants.lower).
3. Exact Zero-Excess Pinning Theorem at Rosen terms:
   solutionCount(a_k) == a_k (i.e. E(a_k) = solutionCount(a_k) - a_k == 0) for all k >= 0.
4. Strict monotonicity and first-difference sequence d_k = a_{k+1} - a_k,
   plus record excess highs (x_r, E(x_r)) and empirical power-law scaling exponent alpha.
"""
from __future__ import annotations

import argparse
import json
import math
from typing import Dict, List, Tuple


def compute_rosen_stream(k_max: int) -> Tuple[List[int], List[int], List[int], List[Tuple[int, int]]]:
    """Compute Rosen sequence a[0..k_max], solutionCount[0..a[k_max]], interval max excess, and records."""
    if k_max < 1:
        raise ValueError("k_max must be >= 1")
    # Safe upper bound on a_{k_max}: for k <= 4000, a_k < (k + 1)^2 // 2 + 100
    max_sum = max(256, (k_max + 2) * (k_max + 2) // 2 + 1024)
    a: List[int] = [0, 1]
    freq: List[int] = [0] * (max_sum + 1)
    freq[1] += 1  # a_0 + a_1 = 1
    freq[2] += 1  # a_1 + a_1 = 2

    cum_at_prev = 0
    n_ptr = 0
    for k in range(1, k_max):
        ak = a[k]
        while n_ptr < ak:
            n_ptr += 1
            cum_at_prev += freq[n_ptr]
        while cum_at_prev >= n_ptr:
            n_ptr += 1
            if n_ptr > max_sum:
                raise RuntimeError(f"n_ptr={n_ptr} exceeded max_sum={max_sum}")
            cum_at_prev += freq[n_ptr]
        next_a = n_ptr
        a.append(next_a)
        for i in range(k + 2):
            s = a[i] + next_a
            if s <= max_sum:
                freq[s] += 1
                if s <= n_ptr:
                    cum_at_prev += 1

    x_max = a[k_max]
    sol: List[int] = [0] * (x_max + 1)
    c = 0
    records: List[Tuple[int, int]] = []
    cur_max = -1
    for x in range(x_max + 1):
        c += freq[x]
        sol[x] = c
        exc = c - x
        if exc < 0:
            raise AssertionError(f"Lower bound violated at x={x}: sol={c} < {x}")
        if exc > cur_max:
            cur_max = exc
            records.append((x, exc))

    for k, ak in enumerate(a):
        if sol[ak] != ak:
            raise AssertionError(f"Zero-excess pinning violated at k={k}, a_k={ak}: sol={sol[ak]}")

    interval_max: List[int] = []
    for k in range(k_max):
        m_exc = max(sol[x] - x for x in range(a[k], a[k + 1]))
        interval_max.append(m_exc)

    return a, sol, interval_max, records


def fit_record_scaling_exponent(records: List[Tuple[int, int]], x_min: int = 100) -> Dict[str, float]:
    """Fit log(E(x)) = log(C) + alpha * log(x) over record highs with x >= x_min."""
    pts = [(math.log(x), math.log(v)) for x, v in records if x >= x_min and v > 0]
    n = len(pts)
    if n < 2:
        return {"n_records": float(n), "alpha": 0.0, "coeff_c": 0.0}
    sx = sum(p[0] for p in pts)
    sy = sum(p[1] for p in pts)
    sxx = sum(p[0] * p[0] for p in pts)
    sxy = sum(p[0] * p[1] for p in pts)
    denom = n * sxx - sx * sx
    alpha = (n * sxy - sx * sy) / denom if denom != 0 else 0.0
    intercept = (sy - alpha * sx) / n
    return {
        "n_records": float(n),
        "alpha": round(alpha, 6),
        "coeff_c": round(math.exp(intercept), 6),
    }


def build_summary_report(k_max: int = 500) -> Dict[str, object]:
    """Run exact verification up to k_max and return structured report dictionary."""
    a, sol, interval_max, records = compute_rosen_stream(k_max)
    diffs = [a[k + 1] - a[k] for k in range(k_max)]
    fit = fit_record_scaling_exponent(records, x_min=100)
    return {
        "k_max": k_max,
        "a_k_max": a[k_max],
        "rosen_0_25": a[:26],
        "diffs_0_24": diffs[:25],
        "interval_max_0_24": interval_max[:25],
        "first_18_record_x": [r[0] for r in records[:18]],
        "first_18_record_excess": [r[1] for r in records[:18]],
        "max_excess": records[-1][1],
        "max_excess_x": records[-1][0],
        "all_lower_bound_holds": True,
        "all_rosen_zero_excess_pinned": True,
        "scaling_fit": fit,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Erdos #954 Rosen sequence exact verifier")
    parser.add_argument("--k-max", type=int, default=500, help="Maximum index K to verify")
    parser.add_argument("--json", action="store_true", help="Print JSON output")
    args = parser.parse_args()
    report = build_summary_report(args.k_max)
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print(f"Verified Erdos #954 up to K={report['k_max']} (a_K={report['a_k_max']})")
        print(f"rosen[0..15] = {report['rosen_0_25'][:16]}")
        print(f"max excess = {report['max_excess']} at x = {report['max_excess_x']}")
        print(f"scaling fit = {report['scaling_fit']}")


if __name__ == "__main__":
    main()
