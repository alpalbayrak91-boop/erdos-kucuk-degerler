# SPDX-License-Identifier: MIT
"""Exact integer-certified audit, defect census, and sequence generator for OEIS A113010.

Upstream formalization audited:
  FormalConjectures/OEIS/113010.lean (google-deepmind/formal-conjectures)
  a(n) = ((10).digits n).length ^ List.sum ((10).digits n)

Key mathematical invariants verified:
1. Base-10 boundary equivalence: 0^0 = 1 == 1^0 = 1 for n = 0, and a(0) != 0.
2. Exact distinction between d = 1 (where 10^0 <= 1^s < 10^1 holds for every s >= 0
   and all nine digit-sum-bounded pairs s in {1..9} satisfy digSum(1^s) - s = 1 - s <= 0)
   and d >= 2 (where the exponent window [ceil((d-1)/log10(d)), ceil(d/log10(d)) - 1]
   is finite of width <= 3).
3. Exact per-band defect tracking uncovering the c = 2 trailing-zero collapse
   at (d = 20000, s = 4650, digSum = 6157, defect = +1507), refuting an earlier
   extrapolated lower bound (> +20798) on 15001 <= d <= 50000.
4. Generators for two associated integer sequences:
   - S_selfpow: positive integers n equal to d^k for some integer k >= 0,
     where d is the number of base-10 digits of n.
   - D_admissible: positive integers d such that some power d^k (k >= 0) has d
     base-10 digits.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import math
import sys
from typing import Dict, List, Optional, Sequence, Tuple

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


A113010_CANONICAL_0_TO_58: Tuple[int, ...] = (
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 4, 8, 16, 32, 64, 128, 256, 512, 1024,
    4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048,
    8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096,
    16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192,
    32, 64, 128, 256, 512, 1024, 2048, 4096, 8192,
)


def digits_base10(n: int) -> List[int]:
    """Least-significant-first base-10 digits matching Mathlib Nat.digits 10 n."""
    if n < 0:
        raise ValueError("n must be non-negative")
    if n == 0:
        return []
    out: List[int] = []
    cur = n
    while cur > 0:
        cur, rem = divmod(cur, 10)
        out.append(rem)
    return out


def digit_sum_base10(n: int) -> int:
    """Exact decimal digit sum of a non-negative integer."""
    if n < 0:
        raise ValueError("n must be non-negative")
    if n == 0:
        return 0
    return sum(ord(ch) - 48 for ch in str(n))


def digit_len_mathlib(n: int) -> int:
    """Length of Mathlib Nat.digits 10 n (0 for n = 0, floor(log10(n)) + 1 for n > 0)."""
    if n < 0:
        raise ValueError("n must be non-negative")
    if n == 0:
        return 0
    return len(str(n))


def digit_len_conventional(n: int) -> int:
    """Conventional base-10 string length (1 for n = 0)."""
    if n < 0:
        raise ValueError("n must be non-negative")
    return len(str(n))


def a113010_lean(n: int) -> int:
    """Sequence definition used in FormalConjectures/OEIS/113010.lean."""
    return digit_len_mathlib(n) ** digit_sum_base10(n)


def a113010_conventional(n: int) -> int:
    """Conventional 1-digit-zero definition len(str(n)) ** digit_sum(n)."""
    return digit_len_conventional(n) ** digit_sum_base10(n)


def admissible_exponents_for_digit_length(d: int) -> List[int]:
    """Return all exponents s in [1, 9*d] such that 10^(d-1) <= d^s < 10^d."""
    if d < 1:
        raise ValueError("d must be >= 1")
    if d == 1:
        return list(range(1, 10))

    lo_bound = 10 ** (d - 1)
    hi_bound = lo_bound * 10

    log10_d = math.log10(d)
    s_lo = max(1, int(math.floor((d - 1) / log10_d)) - 1)
    s_hi = min(9 * d, int(math.ceil(d / log10_d)) + 1)

    while s_lo > 1 and (d ** (s_lo - 1)) >= lo_bound:
        s_lo -= 1
    while (d ** s_hi) < hi_bound and s_hi < 9 * d:
        s_hi += 1

    out: List[int] = []
    val = d ** s_lo
    for s in range(s_lo, s_hi + 1):
        if lo_bound <= val < hi_bound:
            out.append(s)
        elif val >= hi_bound:
            break
        val *= d
    return out


def lean_reflective_bracket(d: int) -> Tuple[int, int, int]:
    """Compute certified (d, s_lo, k) witness used by checkBrackets in Lean 4."""
    if d < 2:
        raise ValueError("Reflective log-sandwich brackets require d >= 2")
    lo_bound = 10 ** (d - 1)
    hi_bound = lo_bound * 10
    exps = admissible_exponents_for_digit_length(d)
    if exps:
        s_lo = exps[0]
        k = exps[-1] - s_lo + 1
    else:
        log10_d = math.log10(d)
        s_lo = max(1, int(math.ceil((d - 1) / log10_d)))
        while d ** (s_lo - 1) >= lo_bound:
            s_lo -= 1
        while d ** s_lo < lo_bound:
            s_lo += 1
        k = 0
    if not (d ** (s_lo - 1) < lo_bound and hi_bound <= d ** (s_lo + k)):
        raise AssertionError(f"Bracket invariant failed at d={d}")
    return (d, s_lo, k)


@dataclass(frozen=True)
class DefectRecord:
    d: int
    s: int
    digit_sum: int
    defect: int


@dataclass(frozen=True)
class BandSummary:
    d_lo: int
    d_hi: int
    pair_count: int
    pos_pair_count: int
    nonpos_pair_count: int
    min_defect_record: Optional[DefectRecord]
    min_pos_defect_record: Optional[DefectRecord]
    mean_ratio_all: float
    mean_ratio_pos: float


@dataclass(frozen=True)
class CensusResult:
    d_max: int
    total_pairs_from_d1: int
    total_pairs_from_d2: int
    zero_solution_lengths_from_d2: int
    fixed_points: Tuple[int, ...]
    nonpositive_from_d1: Tuple[DefectRecord, ...]
    nonpositive_from_d2: Tuple[DefectRecord, ...]
    fnv1a64_from_d1: str
    log_integral_estimate_from_d2: float
    bands: Tuple[BandSummary, ...]


def run_defect_census(
    d_max: int,
    band_edges: Optional[Sequence[Tuple[int, int]]] = None,
) -> CensusResult:
    """Run exact integer-certified fixed-point and defect census across 1 <= d <= d_max."""
    if d_max < 2:
        raise ValueError("d_max must be >= 2")

    if band_edges is None:
        default_edges = [
            (1, 1),
            (2, 2),
            (3, 100),
            (101, 1000),
            (1001, 5000),
            (5001, 15000),
            (15001, 50000),
            (50001, 100000),
        ]
        clipped: List[Tuple[int, int]] = []
        for lo, hi in default_edges:
            if lo <= d_max:
                clipped.append((lo, min(hi, d_max)))
        if clipped[-1][1] < d_max:
            clipped.append((clipped[-1][1] + 1, d_max))
        active_bands = clipped
    else:
        active_bands = list(band_edges)

    fnv = 14695981039346656037
    fnv_prime = 1099511628211
    mask64 = (1 << 64) - 1

    total_d1 = 0
    total_d2 = 0
    zero_d2 = 0
    fixed_points: List[int] = []
    nonpos_d1: List[DefectRecord] = []
    nonpos_d2: List[DefectRecord] = []
    li_est = 0.0

    band_acc: List[Dict[str, object]] = [
        {
            "lo": lo,
            "hi": hi,
            "count": 0,
            "pos_count": 0,
            "nonpos_count": 0,
            "min_all": None,
            "min_pos": None,
            "ratio_sum_all": 0.0,
            "ratio_sum_pos": 0.0,
        }
        for lo, hi in active_bands
    ]
    band_idx = 0

    for d in range(1, d_max + 1):
        if d >= 2:
            li_est += 1.0 / math.log10(d)
        while band_idx + 1 < len(band_acc) and d > int(band_acc[band_idx]["hi"]):
            band_idx += 1

        exps = admissible_exponents_for_digit_length(d)
        if d >= 2 and not exps:
            zero_d2 += 1

        for s in exps:
            val = 1 if d == 1 else d ** s
            ds = 1 if d == 1 else digit_sum_base10(val)
            defect = ds - s
            rec = DefectRecord(d=d, s=s, digit_sum=ds, defect=defect)

            total_d1 += 1
            if d >= 2:
                total_d2 += 1

            for x in (d, s, ds):
                fnv ^= (x & mask64)
                fnv = (fnv * fnv_prime) & mask64

            if defect == 0:
                fixed_points.append(val)
            if defect <= 0:
                nonpos_d1.append(rec)
                if d >= 2:
                    nonpos_d2.append(rec)

            if int(band_acc[band_idx]["lo"]) <= d <= int(band_acc[band_idx]["hi"]):
                acc = band_acc[band_idx]
                acc["count"] = int(acc["count"]) + 1
                ratio = ds / s
                acc["ratio_sum_all"] = float(acc["ratio_sum_all"]) + ratio
                cur_min_all = acc["min_all"]
                if cur_min_all is None or defect < cur_min_all.defect:
                    acc["min_all"] = rec
                if defect > 0:
                    acc["pos_count"] = int(acc["pos_count"]) + 1
                    acc["ratio_sum_pos"] = float(acc["ratio_sum_pos"]) + ratio
                    cur_min_pos = acc["min_pos"]
                    if cur_min_pos is None or defect < cur_min_pos.defect:
                        acc["min_pos"] = rec
                else:
                    acc["nonpos_count"] = int(acc["nonpos_count"]) + 1

    summaries: List[BandSummary] = []
    for acc in band_acc:
        cnt = int(acc["count"])
        pcnt = int(acc["pos_count"])
        summaries.append(
            BandSummary(
                d_lo=int(acc["lo"]),
                d_hi=int(acc["hi"]),
                pair_count=cnt,
                pos_pair_count=pcnt,
                nonpos_pair_count=int(acc["nonpos_count"]),
                min_defect_record=acc["min_all"],  # type: ignore[arg-type]
                min_pos_defect_record=acc["min_pos"],  # type: ignore[arg-type]
                mean_ratio_all=(float(acc["ratio_sum_all"]) / cnt) if cnt else 0.0,
                mean_ratio_pos=(float(acc["ratio_sum_pos"]) / pcnt) if pcnt else 0.0,
            )
        )

    return CensusResult(
        d_max=d_max,
        total_pairs_from_d1=total_d1,
        total_pairs_from_d2=total_d2,
        zero_solution_lengths_from_d2=zero_d2,
        fixed_points=tuple(sorted(set(fixed_points))),
        nonpositive_from_d1=tuple(nonpos_d1),
        nonpositive_from_d2=tuple(nonpos_d2),
        fnv1a64_from_d1=f"0x{fnv:016x}",
        log_integral_estimate_from_d2=round(li_est, 4),
        bands=tuple(summaries),
    )


def trailing_zero_collapse_defect(c: int, k: int) -> Optional[DefectRecord]:
    """Evaluate defect at d = c * 10^k when an admissible exponent exists."""
    if c < 1 or k < 0:
        raise ValueError("c >= 1 and k >= 0 required")
    d = c * (10 ** k)
    exps = admissible_exponents_for_digit_length(d)
    if not exps:
        return None
    best: Optional[DefectRecord] = None
    for s in exps:
        ds = digit_sum_base10(c ** s)
        rec = DefectRecord(d=d, s=s, digit_sum=ds, defect=ds - s)
        if best is None or rec.defect < best.defect:
            best = rec
    return best


def generate_self_digit_length_powers(d_max: int) -> List[int]:
    """Sorted positive integers n equal to d^k (k >= 0) where d = len(str(n)), for d <= d_max."""
    if d_max < 1:
        raise ValueError("d_max must be >= 1")
    values = {1}
    for d in range(2, d_max + 1):
        for s in admissible_exponents_for_digit_length(d):
            values.add(d ** s)
    return sorted(values)


def generate_admissible_digit_lengths(d_max: int) -> List[int]:
    """Positive integers d <= d_max for which at least one power d^k (k >= 0) has d base-10 digits."""
    if d_max < 1:
        raise ValueError("d_max must be >= 1")
    out = [1]
    for d in range(2, d_max + 1):
        if admissible_exponents_for_digit_length(d):
            out.append(d)
    return out


if __name__ == "__main__":
    census = run_defect_census(5000)
    c2_k4 = trailing_zero_collapse_defect(2, 4)
    summary = {
        "d_max": census.d_max,
        "total_pairs_from_d1": census.total_pairs_from_d1,
        "total_pairs_from_d2": census.total_pairs_from_d2,
        "zero_solution_lengths_from_d2": census.zero_solution_lengths_from_d2,
        "fixed_points": list(census.fixed_points),
        "nonpositive_from_d2": [rec.__dict__ for rec in census.nonpositive_from_d2],
        "fnv1a64_from_d1": census.fnv1a64_from_d1,
        "c2_k4_counterexample": c2_k4.__dict__ if c2_k4 else None,
        "selfpow_first_18": generate_self_digit_length_powers(14)[:18],
        "admissible_d_up_to_64": generate_admissible_digit_lengths(64),
    }
    print(json.dumps(summary, indent=2))
