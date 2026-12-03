#!/usr/bin/env python3
"""Exact rational and Z[sqrt(3)] bimodal cyclic distance profile verifier for Danzer's 9-gon (Erdos #97 / BLG-F9630EBE / BLG-E9519942).

Independent referee hardening (SAAT-keremp309-202612022250):
- Fixes plateau-blind sign_changes counting by filtering zero differences before counting sign flips.
- Adds exact rational verification of strict convexity (CCW order), C3 120-degree rotational symmetry,
  and 3-equidistant shells for all 9 vertices.
"""

from fractions import Fraction
import json

DANZER = {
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
CCW = ["A1", "B1", "C1", "A2", "B2", "C2", "A3", "B3", "C3"]


def dist_sq(p, q):
    """Exact squared Euclidean distance for points (sqrt(3)*r, s)."""
    return 3 * (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def cross_div_sqrt3(p, q, r):
    """Signed 2D cross product divided by sqrt(3) > 0 for (sqrt(3)*r, s) coordinates."""
    return (q[0] - p[0]) * (r[1] - q[1]) - (q[1] - p[1]) * (r[0] - q[0])


def rot120(p):
    """Exact 120-degree CCW rotation in (sqrt(3)*r, s) coordinates."""
    r, s = p
    return (Fraction(-1, 2) * (r + s), Fraction(3, 2) * r - Fraction(1, 2) * s)


def count_sign_changes_plateau_safe(seq):
    """Count sign changes after collapsing zero-difference plateaus."""
    diffs = [
        1 if seq[k + 1] > seq[k] else (-1 if seq[k + 1] < seq[k] else 0)
        for k in range(len(seq) - 1)
    ]
    nonzero = [d for d in diffs if d != 0]
    return sum(1 for k in range(len(nonzero) - 1) if nonzero[k] * nonzero[k + 1] < 0)


def verify_c3_rotational_symmetry():
    """Verify that each orbit (A, B, C) is closed under exact 120-degree CCW rotation."""
    out = {}
    for grp in ("A", "B", "C"):
        p1, p2, p3 = DANZER[f"{grp}1"], DANZER[f"{grp}2"], DANZER[f"{grp}3"]
        out[grp] = (rot120(p1) == p2) and (rot120(p2) == p3) and (rot120(p3) == p1)
    return {"all_orbits_c3_invariant": all(out.values()), "orbits": out}


def verify_strict_convexity_ccw():
    """Verify all 9 consecutive triples in CCW order have strictly positive orientation."""
    triples = []
    for i in range(9):
        u, v, w = CCW[i], CCW[(i + 1) % 9], CCW[(i + 2) % 9]
        val = cross_div_sqrt3(DANZER[u], DANZER[v], DANZER[w])
        triples.append({"triple": f"{u}->{v}->{w}", "cross_div_sqrt3": str(val), "positive": val > 0})
    return {"all_strict_convex_ccw": all(t["positive"] for t in triples), "triples": triples}


def verify_three_equidistant_shells():
    """Verify every vertex has an equidistant shell of multiplicity exactly 3."""
    shells = {}
    for idx, u in enumerate(CCW):
        counts = {}
        for k in range(1, 9):
            v = CCW[(idx + k) % 9]
            d2 = dist_sq(DANZER[u], DANZER[v])
            counts.setdefault(d2, []).append((k, v))
        eq3 = {str(d2): verts for d2, verts in counts.items() if len(verts) == 3}
        max_mult = max(len(verts) for verts in counts.values())
        shells[u] = {"max_multiplicity": max_mult, "shells_of_3": eq3}
    return {"all_have_3_equidistant": all(s["max_multiplicity"] == 3 and len(s["shells_of_3"]) == 1 for s in shells.values()), "vertices": shells}


def analyze_cyclic_modality():
    results = {}
    for idx, u in enumerate(CCW):
        seq = [dist_sq(DANZER[u], DANZER[CCW[(idx + k) % 9]]) for k in range(1, 9)]
        diffs = [1 if seq[k + 1] > seq[k] else (-1 if seq[k + 1] < seq[k] else 0) for k in range(7)]
        raw_adjacent_sign_changes = sum(1 for k in range(6) if diffs[k] * diffs[k + 1] < 0)
        sign_changes = count_sign_changes_plateau_safe(seq)
        results[u] = {
            "sign_changes": sign_changes,
            "raw_adjacent_sign_changes": raw_adjacent_sign_changes,
            "is_unimodal": sign_changes <= 1,
            "k4_d2": str(seq[3]),
            "k5_d2": str(seq[4]),
            "k6_d2": str(seq[5]),
            "interior_valley_at_k5": (seq[4] < seq[3] and seq[4] < seq[5]),
        }
    return results


if __name__ == "__main__":
    payload = {
        "c3_symmetry": verify_c3_rotational_symmetry(),
        "strict_convexity_ccw": verify_strict_convexity_ccw(),
        "three_equidistant_shells": verify_three_equidistant_shells(),
        "cyclic_modality": analyze_cyclic_modality(),
    }
    print(json.dumps(payload, indent=2))
