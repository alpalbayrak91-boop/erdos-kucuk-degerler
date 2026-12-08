#!/usr/bin/env python3
"""Exact cyclotomic and rational verifier for Erdos Problem 210 n == 1 (mod 4).

Verifies the centered Boroczky construction (Green-Tao 2013, Proposition 2.1(iv))
matching `Erdos210BoroczkyMod4Eq1Mathlib.lean` and upstream
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/210.lean`):

For every integer `k >= 1` (`m = 2 * k`, `n = 4 * k + 1`):
- Points in `R^2` via the exact projective chart `projPt(2k, x, y, z)` into `Q(zeta_{8k})^2`:
  - `O_pt(2k) = projPt(2k, 0, 0, 1)` (center `O`)
  - `P(2k, i) = projPt(2k, cos(2*pi*i/(2k)), sin(2*pi*i/(2k)), 1)` for `0 <= i < 2k`
  - `Q(2k, l) = projPt(2k, -sin(pi*l/(2k)), cos(pi*l/(2k)), 0)` for `0 <= l < 2k`
- All arithmetic is performed in the exact cyclotomic ring `Z[zeta_{8k}] = Z[X]/(Phi_{8k}(X))`
  (zero floating-point operations).
- Results verified exactly for `k = 1..12` (`n = 5..49`):
  - `|S_k| = 4 * k + 1`, non-collinear, pair conservation `sum C(|L|, 2) == C(4*k + 1, 2)`.
  - At `k = 1` (`n = 5`): `|ordinaryLines(S_1)| = 4 <= 4` (sharp: `f(5) = 4`, OEIS A003034).
  - For all `k >= 2` (`n = 9..49`): `|ordinaryLines(S_k)| = 3 * k <= 3 * k` (`f(4k + 1) <= 3k`),
    decomposed into `2 * k` polygon tangent lines `{P_i, Q_{(2i) mod 2k}}` and
    `k` opposite-parity center rays `{O, Q_l}` (`l % 2 != k % 2`).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from typing import Dict, FrozenSet, List, Sequence, Tuple


Poly = Tuple[int, ...]


def _poly_trim(coeffs: Sequence[int]) -> Poly:
    lst = list(coeffs)
    while len(lst) > 1 and lst[-1] == 0:
        lst.pop()
    return tuple(lst) if lst else (0,)


def _poly_add(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    out = [0] * n
    for idx, val in enumerate(a):
        out[idx] += val
    for idx, val in enumerate(b):
        out[idx] += val
    return _poly_trim(out)


def _poly_sub(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    out = [0] * n
    for idx, val in enumerate(a):
        out[idx] += val
    for idx, val in enumerate(b):
        out[idx] -= val
    return _poly_trim(out)


def _poly_mul(a: Poly, b: Poly) -> Poly:
    if a == (0,) or b == (0,):
        return (0,)
    out = [0] * (len(a) + len(b) - 1)
    for i, av in enumerate(a):
        if av == 0:
            continue
        for j, bv in enumerate(b):
            out[i + j] += av * bv
    return _poly_trim(out)


def _poly_divmod_monic(num: Poly, den: Poly) -> Tuple[Poly, Poly]:
    """Exact integer division `num = q * den + r` where `den` is monic in `Z[X]`."""
    if den[-1] != 1:
        raise ValueError("Denominator polynomial must be monic.")
    deg_d = len(den) - 1
    rem = list(num)
    if len(rem) - 1 < deg_d:
        return (0,), _poly_trim(rem)
    quot = [0] * (len(rem) - deg_d)
    for pos in range(len(rem) - 1, deg_d - 1, -1):
        coeff = rem[pos]
        quot[pos - deg_d] = coeff
        if coeff != 0:
            shift = pos - deg_d
            for j in range(deg_d + 1):
                rem[shift + j] -= coeff * den[j]
    return _poly_trim(quot), _poly_trim(rem)


_CYCLO_CACHE: Dict[int, Poly] = {}


def cyclotomic_poly(n: int) -> Poly:
    """Returns the exact monic `n`-th cyclotomic polynomial `Phi_n(X)` in `Z[X]`."""
    if n < 1:
        raise ValueError("n must be >= 1")
    if n in _CYCLO_CACHE:
        return _CYCLO_CACHE[n]
    cur: Poly = tuple([-1] + [0] * (n - 1) + [1])
    for d in range(1, n):
        if n % d == 0:
            phi_d = cyclotomic_poly(d)
            cur, rem = _poly_divmod_monic(cur, phi_d)
            if rem != (0,):
                raise RuntimeError(f"Non-zero remainder building Phi_{n}")
    _CYCLO_CACHE[n] = cur
    return cur


class CyclotomicRing:
    """Exact integral domain `Z[zeta_{8k}] = Z[X] / (Phi_{8k}(X))`."""

    def __init__(self, k: int) -> None:
        if k < 1:
            raise ValueError("k must be >= 1")
        self.k = k
        self.order = 8 * k
        self.mod_poly = cyclotomic_poly(self.order)
        self.degree = len(self.mod_poly) - 1
        self._zeta_pows: List[Poly] = []
        cur: Poly = (1,)
        x_poly: Poly = (0, 1)
        for _ in range(self.order):
            self._zeta_pows.append(cur)
            _, cur = _poly_divmod_monic(_poly_mul(cur, x_poly), self.mod_poly)

    def zero(self) -> Poly:
        return (0,)

    def const(self, c: int) -> Poly:
        return (c,)

    def mod(self, a: Poly) -> Poly:
        _, rem = _poly_divmod_monic(a, self.mod_poly)
        return rem

    def add(self, a: Poly, b: Poly) -> Poly:
        return _poly_add(a, b)

    def sub(self, a: Poly, b: Poly) -> Poly:
        return _poly_sub(a, b)

    def neg(self, a: Poly) -> Poly:
        return _poly_sub((0,), a)

    def mul(self, a: Poly, b: Poly) -> Poly:
        _, rem = _poly_divmod_monic(_poly_mul(a, b), self.mod_poly)
        return rem

    def lincomb2_is_zero(self, a1: Poly, b1: Poly, a2: Poly, b2: Poly) -> bool:
        raw = _poly_sub(_poly_mul(a1, b1), _poly_mul(a2, b2))
        return self.mod(raw) == (0,)

    def dot3_is_zero(
        self, a: Poly, b: Poly, c: Poly, x: Poly, y: Poly, d: Poly
    ) -> bool:
        raw = _poly_add(_poly_add(_poly_mul(a, x), _poly_mul(b, y)), _poly_mul(c, d))
        return self.mod(raw) == (0,)

    def zeta_pow(self, exp: int) -> Poly:
        return self._zeta_pows[exp % self.order]

    def two_cos_step(self, step: int) -> Poly:
        """Exact `2 * cos(step * pi / (4 * k))` in `Z[zeta_{8k}]`."""
        return self.add(self.zeta_pow(step), self.zeta_pow(-step))

    def two_sin_step(self, step: int) -> Poly:
        """Exact `2 * sin(step * pi / (4 * k)) = -i * (zeta^step - zeta^{-step})`."""
        minus_i = self.zeta_pow(6 * self.k)
        return self.mul(minus_i, self.sub(self.zeta_pow(step), self.zeta_pow(-step)))


@dataclass(frozen=True)
class ExactAffineChartPoint:
    """Exact affine point `(X / D, Y / D)` in `Q(zeta_{8k})^2 subset R^2` with `D != 0`."""

    label: str
    kind: str
    index: int
    x_num: Poly
    y_num: Poly
    z_num: Poly
    denom: Poly


@dataclass(frozen=True)
class CenteredBoroczkyReport:
    k: int
    n: int
    point_count: int
    non_collinear: bool
    ordinary_line_count: int
    upper_bound: int
    satisfies_upper_bound: bool
    tangent_ordinary_count: int
    center_ray_ordinary_count: int
    extra_infinity_ordinary_count: int
    total_distinct_lines: int
    pair_sum_check: bool
    line_size_histogram: Dict[int, int]


def build_centered_boroczky_points(k: int) -> Tuple[CyclotomicRing, List[ExactAffineChartPoint]]:
    """Constructs the exact `4k + 1` affine points `boroczkyCenterSet k` in `Q(zeta_{8k})^2`."""
    ring = CyclotomicRing(k)
    m = 2 * k
    two_cos_beta = ring.two_cos_step(1)
    two_sin_beta = ring.two_sin_step(1)

    def make_pt(
        label: str, kind: str, idx: int, two_x: Poly, two_y: Poly, two_z: Poly
    ) -> ExactAffineChartPoint:
        d_part1 = ring.mul(two_cos_beta, two_x)
        d_part2 = ring.mul(two_sin_beta, two_y)
        d_part3 = ring.mul(ring.const(4), two_z)
        denom4 = ring.add(ring.add(d_part1, d_part2), d_part3)
        if denom4 == (0,):
            raise RuntimeError(f"Zero projective denominator at {label} (k={k})")
        x4 = ring.mul(ring.const(2), two_x)
        y4 = ring.mul(ring.const(2), two_y)
        z4 = ring.mul(ring.const(2), two_z)
        return ExactAffineChartPoint(
            label=label,
            kind=kind,
            index=idx,
            x_num=x4,
            y_num=y4,
            z_num=z4,
            denom=denom4,
        )

    pts: List[ExactAffineChartPoint] = []
    pts.append(make_pt("O", "O", 0, ring.const(0), ring.const(0), ring.const(2)))
    for i in range(m):
        step = 4 * i
        pts.append(
            make_pt(
                f"P_{i}",
                "P",
                i,
                ring.two_cos_step(step),
                ring.two_sin_step(step),
                ring.const(2),
            )
        )
    for l in range(m):
        step = 2 * l
        pts.append(
            make_pt(
                f"Q_{l}",
                "Q",
                l,
                ring.neg(ring.two_sin_step(step)),
                ring.two_cos_step(step),
                ring.const(0),
            )
        )
    return ring, pts


def affine_points_equal(
    ring: CyclotomicRing, a: ExactAffineChartPoint, b: ExactAffineChartPoint
) -> bool:
    """Exact equality `(a.x/a.d, a.y/a.d) == (b.x/b.d, b.y/b.d)` in `Q(zeta_{8k})^2`."""
    if not ring.lincomb2_is_zero(a.x_num, b.denom, b.x_num, a.denom):
        return False
    return ring.lincomb2_is_zero(a.y_num, b.denom, b.y_num, a.denom)


def affine_line_coeffs(
    ring: CyclotomicRing, a: ExactAffineChartPoint, b: ExactAffineChartPoint
) -> Tuple[Poly, Poly, Poly]:
    """Exact homogeneous dual-line coefficients `(A, B, C)` in `Z[zeta_{8k}]^3`
    such that `c = (x/d, y/d)` lies on `line(a, b)` iff `A*x + B*y + C*d == 0`."""
    coeff_a = ring.mod(_poly_sub(_poly_mul(a.y_num, b.denom), _poly_mul(b.y_num, a.denom)))
    coeff_b = ring.mod(_poly_sub(_poly_mul(b.x_num, a.denom), _poly_mul(a.x_num, b.denom)))
    coeff_c = ring.mod(_poly_sub(_poly_mul(a.x_num, b.y_num), _poly_mul(b.x_num, a.y_num)))
    return coeff_a, coeff_b, coeff_c


def affine_collinear3(
    ring: CyclotomicRing,
    a: ExactAffineChartPoint,
    b: ExactAffineChartPoint,
    c: ExactAffineChartPoint,
) -> bool:
    """Exact 2D affine collinearity of `(x_t / d_t, y_t / d_t)` via `3x3` determinant."""
    ca, cb, cc = affine_line_coeffs(ring, a, b)
    return ring.dot3_is_zero(ca, cb, cc, c.x_num, c.y_num, c.denom)


def verify_centered_boroczky(k: int) -> CenteredBoroczkyReport:
    """Computes exact point count, distinct lines, ordinary lines, and bound check for `k`."""
    ring, pts = build_centered_boroczky_points(k)
    n_expected = 4 * k + 1
    m = 2 * k

    for idx1 in range(len(pts)):
        for idx2 in range(idx1 + 1, len(pts)):
            if affine_points_equal(ring, pts[idx1], pts[idx2]):
                raise AssertionError(
                    f"Duplicate affine points at k={k}: {pts[idx1].label} == {pts[idx2].label}"
                )

    distinct_lines: set[FrozenSet[int]] = set()
    covered_pairs: set[Tuple[int, int]] = set()
    num_pts = len(pts)

    for i in range(num_pts):
        pi = pts[i]
        for j in range(i + 1, num_pts):
            if (i, j) in covered_pairs:
                continue
            ca, cb, cc = affine_line_coeffs(ring, pi, pts[j])
            members = [i, j]
            for r in range(num_pts):
                if r == i or r == j:
                    continue
                pr = pts[r]
                if ring.dot3_is_zero(ca, cb, cc, pr.x_num, pr.y_num, pr.denom):
                    members.append(r)
            line_set = frozenset(members)
            distinct_lines.add(line_set)
            sorted_m = sorted(members)
            for u_idx in range(len(sorted_m)):
                for v_idx in range(u_idx + 1, len(sorted_m)):
                    covered_pairs.add((sorted_m[u_idx], sorted_m[v_idx]))

    hist: Dict[int, int] = {}
    pair_sum = 0
    ordinary_lines: List[FrozenSet[int]] = []
    for line in distinct_lines:
        sz = len(line)
        hist[sz] = hist.get(sz, 0) + 1
        pair_sum += sz * (sz - 1) // 2
        if sz == 2:
            ordinary_lines.append(line)

    total_pairs = num_pts * (num_pts - 1) // 2
    pair_ok = pair_sum == total_pairs
    non_collinear = max(hist.keys()) < num_pts

    expected_tangents: set[FrozenSet[str]] = {
        frozenset({f"P_{i}", f"Q_{(2 * i) % m}"}) for i in range(m)
    }
    expected_center_rays: set[FrozenSet[str]] = {
        frozenset({"O", f"Q_{l}"}) for l in range(m) if (l % 2) != (k % 2)
    }
    expected_extra_k1: set[FrozenSet[str]] = (
        {frozenset({"Q_0", "Q_1"})} if k == 1 else set()
    )

    actual_ordinary_labels: set[FrozenSet[str]] = {
        frozenset(pts[idx].label for idx in line) for line in ordinary_lines
    }

    tangent_hits = len(actual_ordinary_labels & expected_tangents)
    ray_hits = len(actual_ordinary_labels & expected_center_rays)
    extra_hits = len(actual_ordinary_labels & expected_extra_k1)

    expected_union = expected_tangents | expected_center_rays | expected_extra_k1
    if actual_ordinary_labels != expected_union:
        diff1 = actual_ordinary_labels - expected_union
        diff2 = expected_union - actual_ordinary_labels
        raise AssertionError(
            f"Ordinary line mismatch at k={k}: unexpected={diff1}, missing={diff2}"
        )

    upper_bound = 4 if k == 1 else 3 * k
    ord_count = len(ordinary_lines)

    return CenteredBoroczkyReport(
        k=k,
        n=n_expected,
        point_count=num_pts,
        non_collinear=non_collinear,
        ordinary_line_count=ord_count,
        upper_bound=upper_bound,
        satisfies_upper_bound=(
            num_pts == n_expected
            and non_collinear
            and pair_ok
            and ord_count <= upper_bound
            and ord_count == upper_bound
        ),
        tangent_ordinary_count=tangent_hits,
        center_ray_ordinary_count=ray_hits,
        extra_infinity_ordinary_count=extra_hits,
        total_distinct_lines=len(distinct_lines),
        pair_sum_check=pair_ok,
        line_size_histogram=dict(sorted(hist.items())),
    )


def rational_q2_witness(k: int) -> List[Tuple[Fraction, Fraction]]:
    """Explicit rational `Q^2` realizations for `k = 1` (`n = 5`, 4 ordinary lines)
    and `k = 2` (`n = 9`, 6 ordinary lines) via projective map `x + 2*y + 5*z != 0`."""
    if k == 1:
        homog = [(0, 0, 1), (1, 0, 1), (-1, 0, 1), (0, 1, 0), (-1, 0, 0)]
    elif k == 2:
        homog = [
            (0, 0, 1),
            (1, 0, 1),
            (0, 1, 1),
            (-1, 0, 1),
            (0, -1, 1),
            (0, 1, 0),
            (-1, 1, 0),
            (-1, 0, 0),
            (-1, -1, 0),
        ]
    else:
        raise ValueError("Pure rational Q^2 polygon realization only exists for k in {1, 2}")
    out: List[Tuple[Fraction, Fraction]] = []
    for x, y, z in homog:
        d = x + 2 * y + 5 * z
        if d == 0:
            raise RuntimeError("Zero denominator in rational_q2_witness")
        out.append((Fraction(x, d), Fraction(y, d)))
    return out


def count_ordinary_lines_q2(pts: Sequence[Tuple[Fraction, Fraction]]) -> int:
    """Exact ordinary-line counter on `Q^2` points using `fractions.Fraction`."""
    n = len(pts)
    if len(set(pts)) != n:
        raise ValueError("Duplicate Q^2 points")
    lines: set[FrozenSet[int]] = set()
    for i in range(n):
        x1, y1 = pts[i]
        for j in range(i + 1, n):
            x2, y2 = pts[j]
            members = [i, j]
            for r in range(n):
                if r == i or r == j:
                    continue
                x3, y3 = pts[r]
                if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) == 0:
                    members.append(r)
            lines.add(frozenset(members))
    if any(len(line) == n for line in lines):
        raise ValueError("Collinear Q^2 set")
    return sum(1 for line in lines if len(line) == 2)


def verify_range(k_min: int = 1, k_max: int = 12) -> List[CenteredBoroczkyReport]:
    return [verify_centered_boroczky(k) for k in range(k_min, k_max + 1)]


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Exact cyclotomic verifier for Erdos 210 centered Boroczky n == 1 (mod 4)."
    )
    parser.add_argument("--k-min", type=int, default=1)
    parser.add_argument("--k-max", type=int, default=12)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    reports = verify_range(args.k_min, args.k_max)
    q2_5 = count_ordinary_lines_q2(rational_q2_witness(1))
    q2_9 = count_ordinary_lines_q2(rational_q2_witness(2))
    if q2_5 != 4 or q2_9 != 6:
        raise AssertionError(f"Q^2 witness mismatch: q2_5={q2_5}, q2_9={q2_9}")

    if args.json:
        payload = {
            "k_range": [args.k_min, args.k_max],
            "all_passed": all(r.satisfies_upper_bound for r in reports),
            "q2_witness_ordinary_lines": {"n_5": q2_5, "n_9": q2_9},
            "results": [r.__dict__ for r in reports],
        }
        print(json.dumps(payload, indent=2))
    else:
        print("Erdos #210 Centered Boroczky n == 1 (mod 4) Exact Cyclotomic Verification")
        print(f"Rational Q^2 witnesses: n=5 -> {q2_5} ordinary lines, n=9 -> {q2_9} ordinary lines")
        for r in reports:
            status = "PASS" if r.satisfies_upper_bound else "FAIL"
            print(
                f"  k={r.k:2d} | n={r.n:2d} | pts={r.point_count:2d} | "
                f"ordinary={r.ordinary_line_count:2d} <= {r.upper_bound:2d} "
                f"(tangents={r.tangent_ordinary_count:2d}, rays={r.center_ray_ordinary_count:2d}, "
                f"inf={r.extra_infinity_ordinary_count}) | "
                f"lines={r.total_distinct_lines:3d} | hist={r.line_size_histogram} | {status}"
            )
    return 0 if all(r.satisfies_upper_bound for r in reports) else 1


if __name__ == "__main__":
    raise SystemExit(main())
