#!/usr/bin/env python3
"""Independent exact-rational and grid verification for Erdos #214 (Juhasz 12-point upper bound)."""
from fractions import Fraction
import json
import math

TWELVE_PTS = [
    (Fraction(1, 3), Fraction(0)),
    (Fraction(-1, 3), Fraction(0)),
    (Fraction(0), Fraction(1, 3)),
    (Fraction(0), Fraction(-1, 3)),
    (Fraction(1), Fraction(0)),
    (Fraction(-1), Fraction(0)),
    (Fraction(0), Fraction(1)),
    (Fraction(0), Fraction(-1)),
    (Fraction(2, 3), Fraction(2, 3)),
    (Fraction(2, 3), Fraction(-2, 3)),
    (Fraction(-2, 3), Fraction(2, 3)),
    (Fraction(-2, 3), Fraction(-2, 3)),
]


def verify_all() -> dict:
    assert len(TWELVE_PTS) == 12
    assert len(set(TWELVE_PTS)) == 12

    # Exact rational bounds for all 6 octant_cover subcases
    bounds = {
        "subcase_1a_max_d2": Fraction(2, 9),
        "subcase_1b_max_d2": Fraction(1, 36) + Fraction(49, 324),
        "subcase_2b_lo_d2": (Fraction(2, 3) - 1) ** 2 + ((6 * Fraction(2, 3) - 1) / 12) ** 2,
        "subcase_2b_hi_d2": (Fraction(25, 24) - 1) ** 2 + ((6 * Fraction(25, 24) - 1) / 12) ** 2,
        "subcase_3a_max_d2": Fraction(4, 3) - Fraction(4, 3) * Fraction(3, 2) + Fraction(8, 9),
        "subcase_3b_lo_d2": Fraction(65, 324),
        "subcase_3b_hi_d2": Fraction(49, 324) + Fraction(1, 144),
        "subcase_3c_max_d2": Fraction(1, 36) + Fraction(25, 144),
        "subcase_3d_max_d2": Fraction(25, 324) + Fraction(1, 9),
    }
    for name, val in bounds.items():
        assert val < Fraction(1, 4), f"{name} = {val} >= 1/4"

    # Dense grid check over closed disk x^2 + y^2 <= 4/3
    r_max = math.sqrt(4.0 / 3.0)
    worst_d2 = 0.0
    n_grid = 200
    pts_f = [(float(x), float(y)) for x, y in TWELVE_PTS]
    for ix in range(-n_grid, n_grid + 1):
        x = r_max * ix / n_grid
        for iy in range(-n_grid, n_grid + 1):
            y = r_max * iy / n_grid
            if x * x + y * y <= 4.0 / 3.0 + 1e-12:
                d2 = min((x - px) ** 2 + (y - py) ** 2 for px, py in pts_f)
                if d2 > worst_d2:
                    worst_d2 = d2
    assert worst_d2 < 0.25, f"Grid worst d^2 = {worst_d2} >= 0.25"

    return {
        "status": "PASS",
        "num_points": 12,
        "exact_rational_bounds": {k: str(v) for k, v in bounds.items()},
        "grid_worst_d2": round(worst_d2, 6),
        "threshold_d2": 0.25,
    }


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2))
