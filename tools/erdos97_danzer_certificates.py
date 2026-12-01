#!/usr/bin/env python3
"""Exact algebraic and high-precision certificates for Erdos Problem #97
(Danzer's 9-gon, FormalConjectures/ErdosProblems/97.lean:
 `Erdos97.erdos_97.variants.three_equidistant`).

Verifies:
1. Pairwise distinctness of all 9 vertices in Q(sqrt(3)) x Q.
2. Exact linear separating functionals f_{a,b}(r*sqrt(3), s) = 3*a*r + b*s
   with small integer coefficients (a, b) certifying ConvexIndep S.
3. Exact 3-equidistant neighbor triples for every vertex with squared
   distances 12, 259428/10927, and 379164/18529.
4. Independent 50-digit Decimal Euclidean + CCW turn cross-check.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import json
import sys


DANZER_VERTICES = {
    "A1": (Fraction(-1, 1), Fraction(-1, 1)),
    "A2": (Fraction(1, 1), Fraction(-1, 1)),
    "A3": (Fraction(0, 1), Fraction(2, 1)),
    "B1": (Fraction(-8991, 10927), Fraction(-26503, 10927)),
    "B2": (Fraction(17747, 10927), Fraction(-235, 10927)),
    "B3": (Fraction(-8756, 10927), Fraction(26738, 10927)),
    "C1": (Fraction(-10753, 18529), Fraction(-44665, 18529)),
    "C2": (Fraction(27709, 18529), Fraction(6203, 18529)),
    "C3": (Fraction(-16956, 18529), Fraction(38462, 18529)),
}

CCW_ORDER = ["A1", "B1", "C1", "A2", "B2", "C2", "A3", "B3", "C3"]

# Small integer separating functionals (alpha, beta) for (alpha*sqrt(3), beta)
SEPARATING_FUNCTIONALS = {
    "A1": (-1, 0),
    "A2": (1, -2),
    "A3": (1, 3),
    "B1": (-1, -1),
    "B2": (1, -1),
    "B3": (0, 1),
    "C1": (1, -4),
    "C2": (1, 2),
    "C3": (-3, 1),
}

EQUIDISTANT_TRIPLES = {
    "A1": (Fraction(12, 1), ("A2", "A3", "B3")),
    "A2": (Fraction(12, 1), ("A1", "A3", "B1")),
    "A3": (Fraction(12, 1), ("A1", "A2", "B2")),
    "B1": (Fraction(259428, 10927), ("B2", "B3", "C2")),
    "B2": (Fraction(259428, 10927), ("B1", "B3", "C3")),
    "B3": (Fraction(259428, 10927), ("B1", "B2", "C1")),
    "C1": (Fraction(379164, 18529), ("A3", "C2", "C3")),
    "C2": (Fraction(379164, 18529), ("A1", "C1", "C3")),
    "C3": (Fraction(379164, 18529), ("A2", "C1", "C2")),
}


def dist_sq_exact(p, q):
    """Exact squared Euclidean distance for (r*sqrt(3), s) points."""
    return 3 * (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def eval_sep_exact(alpha, beta, p):
    """Exact value of (alpha*sqrt(3), beta) . (r*sqrt(3), s) = 3*alpha*r + beta*s."""
    return 3 * alpha * p[0] + beta * p[1]


def verify_exact_certificates():
    """Method 1: Exact rational Q(sqrt(3)) arithmetic."""
    names = list(DANZER_VERTICES.keys())
    all_distinct = len(set(DANZER_VERTICES.values())) == 9

    sep_margins = {}
    for name in names:
        alpha, beta = SEPARATING_FUNCTIONALS[name]
        val_self = eval_sep_exact(alpha, beta, DANZER_VERTICES[name])
        margins = [
            val_self - eval_sep_exact(alpha, beta, DANZER_VERTICES[other])
            for other in names
            if other != name
        ]
        min_margin = min(margins)
        if min_margin <= 0:
            raise AssertionError(f"Separating functional failed at {name}: min_margin={min_margin}")
        sep_margins[name] = str(min_margin)

    eq_ok = True
    for name, (d2, triple) in EQUIDISTANT_TRIPLES.items():
        if len(set(triple)) != 3 or name in triple:
            eq_ok = False
        for nb in triple:
            if dist_sq_exact(DANZER_VERTICES[name], DANZER_VERTICES[nb]) != d2:
                eq_ok = False

    return {
        "vertex_count": len(names),
        "all_distinct": all_distinct,
        "all_separating_strictly_positive": len(sep_margins) == 9,
        "separating_min_margins": sep_margins,
        "all_equidistant_triples_exact": eq_ok,
    }


def verify_decimal_independent():
    """Method 2: Independent 50-digit Decimal Euclidean geometry and CCW turns."""
    getcontext().prec = 50
    s3 = Decimal(3).sqrt()
    pts = {
        k: (Decimal(v[0].numerator) / Decimal(v[0].denominator) * s3,
            Decimal(v[1].numerator) / Decimal(v[1].denominator))
        for k, v in DANZER_VERTICES.items()
    }
    turns = []
    for i in range(9):
        a = pts[CCW_ORDER[i]]
        b = pts[CCW_ORDER[(i + 1) % 9]]
        c = pts[CCW_ORDER[(i + 2) % 9]]
        cross = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
        turns.append(cross)

    max_dist_err = Decimal(0)
    for name, (d2, triple) in EQUIDISTANT_TRIPLES.items():
        target = (Decimal(d2.numerator) / Decimal(d2.denominator)).sqrt()
        p = pts[name]
        for nb in triple:
            q = pts[nb]
            dist = ((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2).sqrt()
            err = abs(dist - target)
            if err > max_dist_err:
                max_dist_err = err

    return {
        "ccw_strictly_positive_count": sum(1 for t in turns if t > 0),
        "min_ccw_cross": f"{min(turns):.12f}",
        "max_euclidean_dist_err": f"{max_dist_err:.3e}",
        "dist_err_lt_1e45": max_dist_err < Decimal("1e-45"),
    }


def main():
    report = {
        "problem": "Erdos #97 (erdos_97.variants.three_equidistant)",
        "method1_exact": verify_exact_certificates(),
        "method2_decimal50": verify_decimal_independent(),
    }
    if "--json" in sys.argv:
        print(json.dumps(report, indent=2))
    else:
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
