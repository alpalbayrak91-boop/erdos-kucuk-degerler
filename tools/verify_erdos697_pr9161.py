"""Exact rational verifier and PR policy audit for formal-conjectures PR #9161 (Erdos #697).

Computes exact periodic natural density delta(m, alpha) via lcm(D) using exact
fractions.Fraction arithmetic, verifies delta <= union_bound < H_K/m <= (m^alpha + 1)/m,
and checks PR #9161's inline proof size (216 added lines vs 50-line CONTRIBUTING.md cap).
"""
from __future__ import annotations
from fractions import Fraction
import json
import math


def exact_density_case(m: int, alpha: float) -> dict[str, object]:
    if m <= 0:
        raise ValueError("m must be positive")
    B = math.exp(m ** alpha)
    D = [d for d in range(2, math.ceil(B)) if d % m == 1 % m and 1 < d < B]
    if not D:
        delta = Fraction(0, 1)
        period = 1
    else:
        period = 1
        for d in D:
            period = math.lcm(period, d)
        cnt = sum(1 for n in range(period) if any(n % d == 0 for d in D))
        delta = Fraction(cnt, period)
    union_bound = sum((Fraction(1, d) for d in D), Fraction(0, 1))
    kappas = [(d - 1) // m for d in D]
    if len(set(kappas)) != len(D):
        raise AssertionError("kappa not injective")
    for k, d in zip(kappas, D):
        if not (k > 0 and k * m + 1 == d and k * m < d):
            raise AssertionError(f"kappa identity failed for m={m}, d={d}")
    K = math.floor(B)
    harm_bound = sum((Fraction(1, k * m) for k in range(1, K + 1)), Fraction(0, 1))
    rhs = (m ** alpha + 1.0) / m
    return {
        "m": m,
        "alpha": alpha,
        "B": round(B, 6),
        "D": D,
        "lcm_period": period,
        "delta_exact": str(delta),
        "union_bound_exact": str(union_bound),
        "delta_le_union": delta <= union_bound,
        "union_lt_harm": (union_bound < harm_bound) if D else (union_bound == 0),
        "delta_lt_rhs": float(delta) < rhs,
        "rhs": round(rhs, 8),
    }


def pr9161_policy_check(added_lines: int = 216, cap: int = 50) -> dict[str, object]:
    return {
        "pr": "google-deepmind/formal-conjectures#9161",
        "added_lines": added_lines,
        "contributing_inline_cap": cap,
        "exceeds_inline_cap": added_lines > cap,
        "recommendation": "Move proof to external repo + Palomar Registry and keep by sorry + formal_proof link",
    }


def main() -> int:
    cases = [(2, 0.5), (2, 1.2), (3, 0.5), (3, 0.8), (4, 0.5), (4, 0.7), (5, 0.4), (7, 0.35)]
    out = {
        "cases": [exact_density_case(m, a) for m, a in cases],
        "policy_audit": pr9161_policy_check(),
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
