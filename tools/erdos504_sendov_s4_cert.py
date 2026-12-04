#!/usr/bin/env python3
"""
Exact rational and integer counterexample certificate for Erdos Problem 504
(Sendov 1995, s = 4 gap; google-deepmind/formal-conjectures issue #8742).

Configuration:
  P0 = (-1, 0), P1 = (1, 0), P2 = (0, 1/2), P3 = (0, 51/100)
Integer-scaled (x100):
  Q0 = (-100, 0), Q1 = (100, 0), Q2 = (0, 50), Q3 = (0, 51)

Verifies:
  1. Exact integer dot products and squared norms for all 12 canonical triples
     (x, z, y) with x < y and all 24 ordered distinct triples.
  2. Strict rational cosine bound cos(angle) > -2/3 > cos(11*pi/15), i.e.,
     dot >= 0 or 9 * dot^2 < 4 * n1 * n2.
  3. Sharp non-strict bound cos(angle) >= -3/5 (attained at (P0, P2, P1)).
  4. Weight sum refutation: 2^2 + 2^2 + 2^0 + 2^0 = 10 > 9 = 2^3 + 2^0.
"""

from fractions import Fraction
import math


def verify() -> dict:
    p_rat = [
        (Fraction(-1, 1), Fraction(0, 1)),
        (Fraction(1, 1), Fraction(0, 1)),
        (Fraction(0, 1), Fraction(1, 2)),
        (Fraction(0, 1), Fraction(51, 100)),
    ]
    p_int = [(-100, 0), (100, 0), (0, 50), (0, 51)]

    for i in range(4):
        assert p_rat[i][0] * 100 == p_int[i][0]
        assert p_rat[i][1] * 100 == p_int[i][1]

    cos_target = math.cos(11 * math.pi / 15)
    assert -2 / 3 > cos_target
    assert -3 / 5 > -2 / 3 > cos_target

    triples = []
    max_angle_rad = -1.0
    max_triple = None

    for z in range(4):
        for x in range(4):
            if x == z:
                continue
            for y in range(x + 1, 4):
                if y == z:
                    continue
                ux, uy = p_int[x][0] - p_int[z][0], p_int[x][1] - p_int[z][1]
                vx, vy = p_int[y][0] - p_int[z][0], p_int[y][1] - p_int[z][1]
                dot = ux * vx + uy * vy
                n1 = ux * ux + uy * uy
                n2 = vx * vx + vy * vy
                assert n1 > 0 and n2 > 0

                # Rational cross-check
                rux, ruy = p_rat[x][0] - p_rat[z][0], p_rat[x][1] - p_rat[z][1]
                rvx, rvy = p_rat[y][0] - p_rat[z][0], p_rat[y][1] - p_rat[z][1]
                assert (rux * rvx + ruy * rvy) * 10000 == dot
                assert (rux * rux + ruy * ruy) * 10000 == n1
                assert (rvx * rvx + rvy * rvy) * 10000 == n2

                cos_val = dot / math.sqrt(n1 * n2)
                angle_rad = math.acos(max(-1.0, min(1.0, cos_val)))
                if angle_rad > max_angle_rad:
                    max_angle_rad = angle_rad
                    max_triple = (x, z, y)

                ok_strict = (dot >= 0) or (9 * dot * dot < 4 * n1 * n2)
                ok_sharp = (dot >= 0) or (25 * dot * dot <= 9 * n1 * n2)
                assert ok_strict, f"Failed -2/3 bound on {(x, z, y)}"
                assert ok_sharp, f"Failed -3/5 bound on {(x, z, y)}"

                triples.append({
                    "triple": (x, z, y),
                    "dot": dot,
                    "n1": n1,
                    "n2": n2,
                    "cos": cos_val,
                    "angle_deg": math.degrees(angle_rad),
                    "strict_neg_two_thirds": ok_strict,
                    "le_neg_three_fifths": ok_sharp,
                })

    assert len(triples) == 12

    # All 24 ordered distinct triples
    ordered_count = 0
    for z in range(4):
        for x in range(4):
            for y in range(4):
                if x != z and y != z and x != y:
                    ordered_count += 1
                    ux, uy = p_int[x][0] - p_int[z][0], p_int[x][1] - p_int[z][1]
                    vx, vy = p_int[y][0] - p_int[z][0], p_int[y][1] - p_int[z][1]
                    dot = ux * vx + uy * vy
                    n1 = ux * ux + uy * uy
                    n2 = vx * vx + vy * vy
                    assert (dot >= 0) or (9 * dot * dot < 4 * n1 * n2)
                    assert (dot >= 0) or (25 * dot * dot <= 9 * n1 * n2)
    assert ordered_count == 24

    weight_lhs = 2**2 + 2**2 + 2**0 + 2**0
    weight_rhs = 2**3 + 2**0
    assert weight_lhs == 10 and weight_rhs == 9 and weight_lhs > weight_rhs

    return {
        "triples": triples,
        "max_triple": max_triple,
        "max_angle_rad": max_angle_rad,
        "max_angle_deg": math.degrees(max_angle_rad),
        "target_angle_rad": 11 * math.pi / 15,
        "cos_target": cos_target,
        "weight_lhs": weight_lhs,
        "weight_rhs": weight_rhs,
    }


if __name__ == "__main__":
    res = verify()
    for t in res["triples"]:
        x, z, y = t["triple"]
        print(
            f"(P{x}, P{z}, P{y}): dot={t['dot']:7d}, n1={t['n1']:5d}, "
            f"n2={t['n2']:5d}, cos={t['cos']:+.10f}, deg={t['angle_deg']:8.4f}"
        )
    print(
        f"Max angle: {res['max_triple']} = {res['max_angle_deg']:.6f} deg "
        f"({res['max_angle_rad']:.12f} rad) < 132.0 deg ({res['target_angle_rad']:.12f} rad)"
    )
    print(f"Weight sum: {res['weight_lhs']} > {res['weight_rhs']} (OK)")
