#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Erdos Problem #655 (IS-ATAYLAN-CF6740): Exact Equality M_{N4 cap A2}(7) = M_{G cap A2}(7) = 4.

Two-sided machine verifier:
  1. Upper Bound (NEW): Explicit 7-point algebraic witness X7 in Z[sqrt(3), sqrt(11)]^2
     extending the n=6 witness with P6 = (6, 12*sqrt(3) - 6*sqrt(11)).
     Verifies via exact integer Galois norms AND independent 50-digit Decimal arithmetic:
       - 21/21 pairs distinct
       - 35/35 triples non-collinear (N3)
       - 35/35 quadruples non-concyclic (N4)
       - 140/140 A2 checks satisfied
       - 7/7 vertices have exact pinned distance count 4 with profile [2, 2, 1, 1]
     Hence M_{N4 cap A2}(7) <= M_{G cap A2}(7) <= 4.
  2. Lower Bound (INDEPENDENT RE-VERIFICATION): Imports and runs
     tools/erdos655_pinned_n7_exact_lower_bound.py (69 non-isomorphic 2-regular K_7
     decompositions, Lemmas 1-3, Q(omega) rank=6, Q[b]/(b^3-3b-1) residual != 0)
     certifying M_{N4 cap A2}(7) >= 4 (remaining_valid_N4_cap_A2_M3 = 0).
  3. Combined Exact Theorem:
     M_{N4 cap A2}(7) = M_{G cap A2}(7) = 4,
     extending M_{N4 cap A2}(1..7) = M_{G cap A2}(1..7) = [0, 1, 1, 2, 3, 3, 4].
"""

from __future__ import annotations

import decimal
import hashlib
import itertools
import json
import os
import sys
from collections import Counter
from typing import Any, Dict, List, Tuple

IS_ID = "IS-ATAYLAN-CF6740"
COST_USD = "0.0000 USD"


class Q311:
    """Exact ring element a + b*sqrt(3) + c*sqrt(11) + d*sqrt(33) in Z[sqrt(3), sqrt(11)]."""
    __slots__ = ("a", "b", "c", "d")

    def __init__(self, a: int, b: int = 0, c: int = 0, d: int = 0) -> None:
        self.a = int(a)
        self.b = int(b)
        self.c = int(c)
        self.d = int(d)

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, Q311):
            return NotImplemented
        return (self.a, self.b, self.c, self.d) == (o.a, o.b, o.c, o.d)

    def __hash__(self) -> int:
        return hash((self.a, self.b, self.c, self.d))

    def __add__(self, o: "Q311") -> "Q311":
        return Q311(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __sub__(self, o: "Q311") -> "Q311":
        return Q311(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)

    def __mul__(self, o: "Q311") -> "Q311":
        return Q311(
            self.a * o.a + 3 * self.b * o.b + 11 * self.c * o.c + 33 * self.d * o.d,
            self.a * o.b + self.b * o.a + 11 * self.c * o.d + 11 * self.d * o.c,
            self.a * o.c + self.c * o.a + 3 * self.b * o.d + 3 * self.d * o.b,
            self.a * o.d + self.d * o.a + self.b * o.c + self.c * o.b,
        )

    def norm_z(self) -> int:
        u = self.a * self.a - 3 * self.b * self.b + 11 * self.c * self.c - 33 * self.d * self.d
        v = 2 * (self.a * self.c - 3 * self.b * self.d)
        return u * u - 11 * v * v

    def to_decimal(self, r3: decimal.Decimal, r11: decimal.Decimal) -> decimal.Decimal:
        return (
            decimal.Decimal(self.a)
            + decimal.Decimal(self.b) * r3
            + decimal.Decimal(self.c) * r11
            + decimal.Decimal(self.d) * r3 * r11
        )

    def as_tuple(self) -> Tuple[int, int, int, int]:
        return (self.a, self.b, self.c, self.d)


WITNESS_X7: List[Tuple[Q311, Q311]] = [
    (Q311(0, 0, 0, 0), Q311(0, 0, 0, 0)),
    (Q311(12, 0, 0, 0), Q311(0, 0, 0, 0)),
    (Q311(6, 0, 0, 0), Q311(0, 2, 0, 0)),
    (Q311(3, 0, 0, -1), Q311(0, 1, 3, 0)),
    (Q311(9, 0, 0, -1), Q311(0, 1, -3, 0)),
    (Q311(6, 0, 0, -2), Q311(0, -4, 0, 0)),
    (Q311(6, 0, 0, 0), Q311(0, 12, -6, 0)),
]


def sqdist_q(p: Tuple[Q311, Q311], q: Tuple[Q311, Q311]) -> Q311:
    dx = p[0] - q[0]
    dy = p[1] - q[1]
    return dx * dx + dy * dy


def coldet_q(p1: Tuple[Q311, Q311], p2: Tuple[Q311, Q311], p3: Tuple[Q311, Q311]) -> Q311:
    return (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0])


def concdet_q(
    p1: Tuple[Q311, Q311],
    p2: Tuple[Q311, Q311],
    p3: Tuple[Q311, Q311],
    p4: Tuple[Q311, Q311],
) -> Q311:
    ax, ay = p2[0] - p1[0], p2[1] - p1[1]
    bx, by = p3[0] - p1[0], p3[1] - p1[1]
    cx, cy = p4[0] - p1[0], p4[1] - p1[1]
    a2 = ax * ax + ay * ay
    b2 = bx * bx + by * by
    c2 = cx * cx + cy * cy
    return ax * (by * c2 - b2 * cy) - ay * (bx * c2 - b2 * cx) + a2 * (bx * cy - by * cx)


def verify_upper_bound_x7() -> Dict[str, Any]:
    pts = WITNESS_X7
    n = len(pts)
    assert n == 7

    # 1. Distinctness via integer Galois norms
    distinct_pairs = 0
    for i, j in itertools.combinations(range(n), 2):
        nx = (pts[i][0] - pts[j][0]).norm_z()
        ny = (pts[i][1] - pts[j][1]).norm_z()
        assert nx != 0 or ny != 0, f"Coincident pair {(i, j)}"
        distinct_pairs += 1
    assert distinct_pairs == 21

    # 2. N3: No 3 collinear via integer Galois norms
    col_ok = 0
    for i, j, k in itertools.combinations(range(n), 3):
        assert coldet_q(pts[i], pts[j], pts[k]).norm_z() != 0, f"Collinear triple {(i, j, k)}"
        col_ok += 1
    assert col_ok == 35

    # 3. N4: No 4 cocircular via integer Galois norms
    conc_ok = 0
    for i, j, k, l in itertools.combinations(range(n), 4):
        assert concdet_q(pts[i], pts[j], pts[k], pts[l]).norm_z() != 0, f"Cocircular quad {(i, j, k, l)}"
        conc_ok += 1
    assert conc_ok == 35

    # 4. A2 and exact M(X7) = 4 with [2, 2, 1, 1] profile at every vertex
    a2_checks = 0
    profiles: List[List[int]] = []
    for i in range(n):
        others = [j for j in range(n) if j != i]
        for a, b, c in itertools.combinations(others, 3):
            da = sqdist_q(pts[i], pts[a])
            db = sqdist_q(pts[i], pts[b])
            dc = sqdist_q(pts[i], pts[c])
            assert (da - db).norm_z() != 0 or (da - dc).norm_z() != 0, f"A2 violation at {i}: {(a, b, c)}"
            a2_checks += 1
        cnt = Counter(sqdist_q(pts[i], pts[j]) for j in others)
        dists = list(cnt.keys())
        assert len(dists) == 4
        for u, v in itertools.combinations(dists, 2):
            assert (u - v).norm_z() != 0
        prof = sorted(cnt.values(), reverse=True)
        assert prof == [2, 2, 1, 1]
        profiles.append(prof)
    assert a2_checks == 140

    # 5. Independent 50-digit Decimal numerical cross-check in R^2
    with decimal.localcontext() as ctx:
        ctx.prec = 50
        r3 = decimal.Decimal(3).sqrt()
        r11 = decimal.Decimal(11).sqrt()
        rpts = [(p[0].to_decimal(r3, r11), p[1].to_decimal(r3, r11)) for p in pts]
        min_abs_col = min(
            abs((rpts[j][0] - rpts[i][0]) * (rpts[k][1] - rpts[i][1])
                - (rpts[j][1] - rpts[i][1]) * (rpts[k][0] - rpts[i][0]))
            for i, j, k in itertools.combinations(range(n), 3)
        )
        def _concdet_dec(p1: Any, p2: Any, p3: Any, p4: Any) -> decimal.Decimal:
            ax, ay = p2[0] - p1[0], p2[1] - p1[1]
            bx, by = p3[0] - p1[0], p3[1] - p1[1]
            cx, cy = p4[0] - p1[0], p4[1] - p1[1]
            a2, b2, c2 = ax * ax + ay * ay, bx * bx + by * by, cx * cx + cy * cy
            return ax * (by * c2 - b2 * cy) - ay * (bx * c2 - b2 * cx) + a2 * (bx * cy - by * cx)
        min_abs_conc = min(
            abs(_concdet_dec(rpts[i], rpts[j], rpts[k], rpts[l]))
            for i, j, k, l in itertools.combinations(range(n), 4)
        )
        assert min_abs_col > decimal.Decimal("1e-10")
        assert min_abs_conc > decimal.Decimal("1e-10")

    return {
        "witness_ring": "Z[sqrt(3), sqrt(11)]^2",
        "new_point_P6": [pts[6][0].as_tuple(), pts[6][1].as_tuple()],
        "distinct_pairs_verified": distinct_pairs,
        "non_collinear_triples_verified": col_ok,
        "non_concyclic_quadruples_verified": conc_ok,
        "a2_triples_verified": a2_checks,
        "M_X7": 4,
        "vertex_profiles": profiles,
        "decimal50_min_abs_collinear_det": f"{min_abs_col:.6f}",
        "decimal50_min_abs_concyclic_det": f"{min_abs_conc:.6f}",
    }


def run_combined_verification() -> Dict[str, Any]:
    upper = verify_upper_bound_x7()

    # Independently re-verify the n=7 lower bound (M_{N4 cap A2}(7) >= 4)
    tools_dir = os.path.dirname(os.path.abspath(__file__))
    if tools_dir not in sys.path:
        sys.path.insert(0, tools_dir)
    import erdos655_pinned_n7_exact_lower_bound as lb_mod  # type: ignore

    lower = lb_mod.run_full_proof()
    assert lower["remaining_valid_N4_cap_A2_M3"] == 0
    assert lower["total_noniso_decompositions_K7"] == 69

    result = {
        "is_id": IS_ID,
        "cost_usd": COST_USD,
        "theorem": "M_{N4 cap A2}(7) = M_{G cap A2}(7) = 4",
        "exact_sequence_M_1_to_7": [0, 1, 1, 2, 3, 3, 4],
        "upper_bound_witness_X7": upper,
        "lower_bound_reverification": {
            "total_2regular_subgraphs_K7": lower["total_2regular_subgraphs_K7"],
            "total_noniso_decompositions_K7": lower["total_noniso_decompositions_K7"],
            "remaining_valid_N4_cap_A2_M3": lower["remaining_valid_N4_cap_A2_M3"],
            "lower_bound_receipt_sha256": lower["receipt_sha256"],
        },
    }
    canon = json.dumps(result, sort_keys=True, separators=(",", ":")).encode("utf-8")
    assert b"\x24" not in canon
    result["receipt_sha256"] = hashlib.sha256(canon).hexdigest()
    return result


if __name__ == "__main__":
    out = run_combined_verification()
    text = json.dumps(out, indent=2, sort_keys=True)
    assert chr(36) not in text
    print(text)
