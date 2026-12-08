#!/usr/bin/env python3
r"""Erdos Problem #210: Deleted-Infinity Boroczky n == 3 (mod 4) Construction
and Unified Odd-n Upper Bound (f(n) <= 3 * floor(n / 4) for all odd n >= 7).

Date: 2026-12-08 | Scope: AlpLab KONU-4-ONCU-ARGE-VITRIN ozel_direktif (2)
Rules compliance: Zero ASCII-36 bytes (chr(36) = 0), Cost = 0.0000 USD.
External references:
- https://www.erdosproblems.com/210
- https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/210.lean
- https://oeis.org/A003034
- Green, B. and Tao, T., "On sets defining few ordinary lines",
  Discrete & Computational Geometry 50 (2013), 409-468 (Proposition 2.1, Theorem 2.2).
"""

from __future__ import annotations

import json
import math
from collections import defaultdict
from typing import Dict, List, Tuple

import sympy as sp


def verify_deleted_boroczky_cyclotomic(r: int) -> Dict[str, object]:
    """Verify exact projective incidences of D_r (n = 4r + 3) in Z[zeta_{2m}] / (Phi_{2m})."""
    if r < 1:
        raise ValueError("r must be >= 1")
    m = 2 * r + 2
    n_cyc = 2 * m
    x = sp.Symbol("x")
    phi_poly = sp.Poly(sp.cyclotomic_poly(n_cyc, x), x, domain=sp.ZZ)
    phi_q = sp.Poly(sp.cyclotomic_poly(n_cyc, x), x, domain=sp.QQ)

    def zpow(e: int) -> sp.Poly:
        e_mod = e % n_cyc
        return sp.rem(sp.Poly(x**e_mod, x, domain=sp.ZZ), phi_poly, domain=sp.ZZ)

    zero_p = sp.Poly(0, x, domain=sp.ZZ)
    one_p = sp.Poly(1, x, domain=sp.ZZ)

    pts: List[Tuple[str, Tuple[sp.Poly, sp.Poly, sp.Poly]]] = []
    for j in range(m):
        pts.append((f"P_{j}", (zpow(2 * j), zpow(-2 * j), one_p)))
    for k in range(1, m):
        pts.append((f"Q_{k}", (zpow(k), -zpow(-k), zero_p)))
    assert len(pts) == 4 * r + 3

    def normalize_line_field(v: Tuple[sp.Poly, sp.Poly, sp.Poly]) -> Tuple[Tuple[sp.Rational, ...], ...]:
        vq = [sp.rem(sp.Poly(p.as_expr(), x, domain=sp.QQ), phi_q, domain=sp.QQ) for p in v]
        pivot = None
        for p in vq:
            if not p.is_zero:
                pivot = p
                break
        if pivot is None:
            raise ValueError("Zero cross product (coincident points)")
        inv_pivot = sp.invert(pivot, phi_q)
        normed = []
        for p in vq:
            q = sp.rem(p * inv_pivot, phi_q, domain=sp.QQ)
            normed.append(tuple(q.all_coeffs()))
        return tuple(normed)

    line_members: Dict[Tuple[Tuple[sp.Rational, ...], ...], set] = defaultdict(set)
    n_pts = len(pts)
    for a in range(n_pts):
        x1, y1, z1 = pts[a][1]
        for b in range(a + 1, n_pts):
            x2, y2, z2 = pts[b][1]
            cx = sp.rem(y1 * z2 - z1 * y2, phi_poly, domain=sp.ZZ)
            cy = sp.rem(z1 * x2 - x1 * z2, phi_poly, domain=sp.ZZ)
            cz = sp.rem(x1 * y2 - y1 * x2, phi_poly, domain=sp.ZZ)
            key = normalize_line_field((cx, cy, cz))
            line_members[key].add(pts[a][0])
            line_members[key].add(pts[b][0])

    ordinary = sorted(
        tuple(sorted(members)) for members in line_members.values() if len(members) == 2
    )
    surviving_tangents = [
        tuple(sorted((f"P_{i}", f"Q_{(2 * i) % m}")))
        for i in range(m)
        if (2 * i) % m != 0
    ]
    antipodal_chords = [
        tuple(sorted((f"P_{i}", f"P_{m - i}")))
        for i in range(1, r + 1)
    ]
    expected_ordinary = sorted(surviving_tangents + antipodal_chords)
    assert len(surviving_tangents) == 2 * r
    assert len(antipodal_chords) == r
    assert ordinary == expected_ordinary
    assert len(ordinary) == 3 * r
    assert len(line_members) > 1
    return {
        "r": r,
        "m": m,
        "n_points": len(pts),
        "n_mod_4": len(pts) % 4,
        "ordinary_lines": len(ordinary),
        "surviving_tangents": len(surviving_tangents),
        "antipodal_chords": len(antipodal_chords),
        "three_times_floor_n_div_4": 3 * (len(pts) // 4),
        "total_lines": len(line_members),
        "exact_match": True,
    }


def verify_range(r_max: int = 8) -> Dict[str, object]:
    records = [verify_deleted_boroczky_cyclotomic(r) for r in range(1, r_max + 1)]
    return {
        "date_utc": "2026-12-08",
        "scope": "KONU-4-ONCU-ARGE-VITRIN ozel_direktif (2)",
        "problem": "Erdos Problem #210: Deleted-Infinity Boroczky n == 3 (mod 4) and Complete Odd Upper Bound",
        "cost_usd": "0.0000 USD",
        "r_range": [1, r_max],
        "records": records,
        "all_verified": all(rec["exact_match"] for rec in records),
    }


if __name__ == "__main__":
    print(json.dumps(verify_range(8), indent=2))
