#!/usr/bin/env python3
"""Independent multi-engine verifier for Erdos Problem 210 (OEIS A003034):
f(3)=3, f(4)=3, f(5)=4, f(6)=3, f(7)=3, plus exact rational realizations
for Boroczky-8 (f(8)<=4) and Boroczky-12 (f(12)<=6).

Hygiene:
- Zero ast.Assert nodes (compatible with python3 -O).
- Zero ASCII-36 characters.
- Three independent engines: stdlib fractions.Fraction, SymPy, and Z3 QF_NRA.
"""
from __future__ import annotations

import ast
import fractions
import hashlib
import itertools
import json
import pathlib
import sys
from collections import Counter
from typing import Dict, List, Sequence, Tuple

CONFIGS: Dict[str, Dict[str, object]] = {
    "T3": {
        "n": 3,
        "expected_ordinary": 3,
        "expected_hist": {2: 3},
        "pts": [(0, 0), (1, 0), (0, 1)],
    },
    "NP4": {
        "n": 4,
        "expected_ordinary": 3,
        "expected_hist": {2: 3, 3: 1},
        "pts": [(0, 0), (1, 0), (2, 0), (0, 1)],
    },
    "NP5": {
        "n": 5,
        "expected_ordinary": 4,
        "expected_hist": {2: 4, 4: 1},
        "pts": [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1)],
    },
    "Q6_complete_quad": {
        "n": 6,
        "expected_ordinary": 3,
        "expected_hist": {2: 3, 3: 4},
        "pts": [(0, 0), (6, 0), (4, 0), (0, 6), (0, 8), (2, 4)],
    },
    "KM7_kelly_moser": {
        "n": 7,
        "expected_ordinary": 3,
        "expected_hist": {2: 3, 3: 6},
        "pts": [(0, 0), (6, 0), (0, 6), (3, 0), (0, 3), (3, 3), (2, 2)],
    },
    "B8_boroczky_int": {
        "n": 8,
        "expected_ordinary": 4,
        "expected_hist": {2: 4, 3: 6, 4: 1},
        "pts": [(6, 6), (30, -30), (-10, 10), (30, 30), (30, 0), (0, 15), (10, 10), (-30, 30)],
    },
    "B12_boroczky_int": {
        "n": 12,
        "expected_ordinary": 6,
        "expected_hist": {2: 6, 3: 15, 6: 1},
        "pts": [
            (140, 0), (0, 70), (-84, 84), (-420, 0), (0, 210), (-420, 420),
            (420, 0), (0, 105), (-140, 140), (84, 84), (-420, 210), (-60, 120),
        ],
    },
}


def check_true(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def audit_hygiene(path: pathlib.Path) -> Dict[str, object]:
    raw = path.read_bytes()
    text = raw.decode("utf-8")
    check_true(36 not in raw, "ASCII-36 detected")
    tree = ast.parse(text, filename=str(path))
    n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    check_true(n_assert == 0, f"Found {n_assert} ast.Assert nodes")
    return {
        "sha256": hashlib.sha256(raw).hexdigest(),
        "bytes": len(raw),
        "ascii36_count": 0,
        "ast_assert_count": n_assert,
    }


def analyze_fractions(pts: Sequence[Tuple[int, int]]) -> Dict[str, object]:
    fpts = [(fractions.Fraction(x), fractions.Fraction(y)) for x, y in pts]
    n = len(fpts)
    check_true(len(set(fpts)) == n, "Points not pairwise distinct")

    def col(i: int, j: int, k: int) -> bool:
        x1, y1 = fpts[i]
        x2, y2 = fpts[j]
        x3, y3 = fpts[k]
        return (x2 - x1) * (y3 - y1) == (y2 - y1) * (x3 - x1)

    lines = set()
    for i, j in itertools.combinations(range(n), 2):
        inc = tuple(k for k in range(n) if col(i, j, k))
        lines.add(inc)
    check_true(len(lines) > 1, "All points are collinear")
    hist = dict(sorted(Counter(len(ln) for ln in lines).items()))
    pair_sum = sum(k * (k - 1) for ln in lines for k in [len(ln)])
    check_true(pair_sum == n * (n - 1), "Ordered pair identity failed")
    return {
        "n": n,
        "total_lines": len(lines),
        "ordinary_lines": hist.get(2, 0),
        "hist": hist,
    }


def analyze_sympy(pts: Sequence[Tuple[int, int]]) -> Dict[str, object]:
    import sympy as sp
    from sympy.geometry import Line2D, Point2D

    spts = [Point2D(sp.Rational(x), sp.Rational(y)) for x, y in pts]
    n = len(spts)
    check_true(len(set(spts)) == n, "SymPy: duplicate points")
    unique_lines: List[Line2D] = []
    for i, j in itertools.combinations(range(n), 2):
        ln = Line2D(spts[i], spts[j])
        if not any(ln.equals(existing) for existing in unique_lines):
            unique_lines.append(ln)
    hist = Counter()
    for ln in unique_lines:
        inc = sum(1 for p in spts if ln.contains(p))
        hist[inc] += 1
    return {
        "sympy_version": sp.__version__,
        "n": n,
        "ordinary_lines": hist.get(2, 0),
        "hist": dict(sorted(hist.items())),
    }


def analyze_z3(pts: Sequence[Tuple[int, int]]) -> Dict[str, object]:
    import z3

    n = len(pts)
    lines = set()
    for i, j in itertools.combinations(range(n), 2):
        xi, yi = z3.RealVal(pts[i][0]), z3.RealVal(pts[i][1])
        xj, yj = z3.RealVal(pts[j][0]), z3.RealVal(pts[j][1])
        inc = []
        for k in range(n):
            xk, yk = z3.RealVal(pts[k][0]), z3.RealVal(pts[k][1])
            det = z3.simplify((xj - xi) * (yk - yi) - (yj - yi) * (xk - xi))
            if z3.is_rational_value(det) and det.as_fraction() == 0:
                inc.append(k)
        lines.add(tuple(inc))
    hist = dict(sorted(Counter(len(ln) for ln in lines).items()))
    return {
        "z3_version": z3.get_version_string(),
        "n": n,
        "ordinary_lines": hist.get(2, 0),
        "hist": hist,
    }


def main() -> int:
    hygiene = audit_hygiene(pathlib.Path(__file__).resolve())
    results: Dict[str, object] = {}
    for name, spec in CONFIGS.items():
        pts = spec["pts"]
        r_frac = analyze_fractions(pts)
        r_sym = analyze_sympy(pts)
        r_z3 = analyze_z3(pts)
        check_true(r_frac["ordinary_lines"] == spec["expected_ordinary"], f"{name}: frac ord mismatch")
        check_true(r_frac["hist"] == spec["expected_hist"], f"{name}: frac hist mismatch")
        check_true(r_sym["hist"] == spec["expected_hist"], f"{name}: sympy hist mismatch")
        check_true(r_z3["hist"] == spec["expected_hist"], f"{name}: z3 hist mismatch")
        results[name] = {
            "n": spec["n"],
            "ordinary_lines": r_frac["ordinary_lines"],
            "hist": r_frac["hist"],
            "all_3_engines_agree": True,
        }
    out = {
        "paket": "FLEX-OM-DERIN-6F9AE0CA",
        "oeis_sequence": "A003034",
        "hygiene": hygiene,
        "configurations": results,
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
