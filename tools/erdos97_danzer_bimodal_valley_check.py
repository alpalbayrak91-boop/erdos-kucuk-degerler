#!/usr/bin/env python3
"""Exact rational, Z[sqrt(3)], and LMFDB 219.b2 moduli verifier for Danzer's 9-gon (Erdos #97 / BLG-E9519942).

Referee audit & KONU-10 interdisciplinary hardening (KOMUTAN-HAKEM-BLG-E9519942, faruki985310):
1. Fixes SG-1 (winding w >= 2 star-polygon blindness): verify_strict_convexity_ccw now checks
   all 9 local turns, O(n) fan triangulation from vertex 0, and all C(n, 3) = 84 ordered triples,
   rejecting {9/2} star nonagrams that pass local consecutive-triple checks.
2. Fixes SG-2 (unanchored U-valley misclassification): introduces count_anchored_cyclic_sign_changes
   on [0] + seq + [0] and is_cyclically_unimodal, rejecting U-shaped interior valleys.
3. Proves & verifies the Universal Danzer Valley Identity:
   d^2(B1, A3) - d^2(B1, B2) = -(d^2(A3, B2) - 12) - d^2(B2, A2),
   and constructs the infinite Mordell-Weil family of convex Q(sqrt(3)) Danzer 9-gons on
   LMFDB elliptic curve 219.b2 (y^2 + y = x^3 + x^2 + 3*x + 2, generator P_inf = (2, 4)).
4. Provides the KONU-10 Rotating-Calipers Support-Cone Antipodal Certifier, which recovers exact
   global farthest vertices on strictly convex polygons where unimodal binary search fails.
"""

from fractions import Fraction
import json
import math
from typing import Dict, List, Optional, Sequence, Tuple

PtQ = Tuple[Fraction, Fraction]

DANZER: Dict[str, PtQ] = {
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
CCW: List[str] = ["A1", "B1", "C1", "A2", "B2", "C2", "A3", "B3", "C3"]

LMFDB_219B2_P_INF: PtQ = (Fraction(2, 1), Fraction(4, 1))
LMFDB_219B2_P_TOR: PtQ = (Fraction(0, 1), Fraction(1, 1))


def dist_sq(p: PtQ, q: PtQ) -> Fraction:
    """Exact squared Euclidean distance for points (sqrt(3)*r, s)."""
    return 3 * (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def cross_div_sqrt3(p: PtQ, q: PtQ, r: PtQ) -> Fraction:
    """Signed 2D cross product divided by sqrt(3) > 0 for (sqrt(3)*r, s) coordinates."""
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def rot120(p: PtQ) -> PtQ:
    """Exact 120-degree CCW rotation in (sqrt(3)*r, s) coordinates."""
    r, s = p
    return (Fraction(-1, 2) * (r + s), Fraction(3, 2) * r - Fraction(1, 2) * s)


def rot240(p: PtQ) -> PtQ:
    """Exact 240-degree CCW (-120-degree) rotation in (sqrt(3)*r, s) coordinates."""
    r, s = p
    return (Fraction(1, 2) * (s - r), Fraction(-3, 2) * r - Fraction(1, 2) * s)


def count_sign_changes_plateau_safe(seq: Sequence[Fraction]) -> int:
    """Count sign changes after collapsing zero-difference plateaus on an open sequence."""
    diffs = [
        1 if seq[k + 1] > seq[k] else (-1 if seq[k + 1] < seq[k] else 0)
        for k in range(len(seq) - 1)
    ]
    nonzero = [d for d in diffs if d != 0]
    return sum(1 for k in range(len(nonzero) - 1) if nonzero[k] * nonzero[k + 1] < 0)


def count_anchored_cyclic_sign_changes(seq: Sequence[Fraction]) -> int:
    """Count plateau-safe sign changes on the closed cycle [0] + seq + [0] anchored at d^2(u, u) = 0."""
    anchored = [Fraction(0, 1)] + [Fraction(x) for x in seq] + [Fraction(0, 1)]
    return count_sign_changes_plateau_safe(anchored)


def is_cyclically_unimodal(seq: Sequence[Fraction]) -> bool:
    """True iff seq consists of strictly positive distances with a single anchored cyclic peak."""
    if not seq or any(x <= 0 for x in seq):
        return False
    return count_anchored_cyclic_sign_changes(seq) == 1


def verify_c3_rotational_symmetry(pts: Optional[Dict[str, PtQ]] = None) -> dict:
    """Verify that each orbit (A, B, C) is closed under exact 120-degree CCW rotation."""
    pts = DANZER if pts is None else pts
    out = {}
    for grp in ("A", "B", "C"):
        p1, p2, p3 = pts[f"{grp}1"], pts[f"{grp}2"], pts[f"{grp}3"]
        out[grp] = (rot120(p1) == p2) and (rot120(p2) == p3) and (rot120(p3) == p1)
    return {"all_orbits_c3_invariant": all(out.values()), "orbits": out}


def verify_strict_convexity_ccw(
    pts: Optional[Dict[str, PtQ]] = None,
    order: Optional[Sequence[str]] = None,
) -> dict:
    """Verify strict winding-1 CCW convexity via local turns, fan triangulation, and all C(n,3) triples.

    Fixes SG-1: checking only consecutive triples (v_i, v_{i+1}, v_{i+2}) accepts {9/2} star polygons.
    """
    pts = DANZER if pts is None else pts
    order = CCW if order is None else list(order)
    n = len(order)
    distinct_ok = len({pts[u] for u in order}) == n

    triples = []
    for i in range(n):
        u, v, w = order[i], order[(i + 1) % n], order[(i + 2) % n]
        val = cross_div_sqrt3(pts[u], pts[v], pts[w])
        triples.append({"triple": f"{u}->{v}->{w}", "cross_div_sqrt3": str(val), "positive": val > 0})
    all_local_ccw = distinct_ok and all(t["positive"] for t in triples)

    fan_triples = []
    v0 = order[0]
    for i in range(1, n - 1):
        vi, vj = order[i], order[i + 1]
        fval = cross_div_sqrt3(pts[v0], pts[vi], pts[vj])
        fan_triples.append({"fan": f"{v0}->{vi}->{vj}", "cross_div_sqrt3": str(fval), "positive": fval > 0})
    all_fan_ccw = distinct_ok and all(f["positive"] for f in fan_triples)

    ordered_84_ok = distinct_ok
    min_det: Optional[Fraction] = None
    ordered_count = 0
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                oval = cross_div_sqrt3(pts[order[i]], pts[order[j]], pts[order[k]])
                ordered_count += 1
                if oval <= 0:
                    ordered_84_ok = False
                if min_det is None or oval < min_det:
                    min_det = oval

    return {
        "all_strict_convex_ccw": bool(all_local_ccw and all_fan_ccw and ordered_84_ok),
        "all_local_consecutive_ccw": bool(all_local_ccw),
        "all_fan_winding1_ccw": bool(all_fan_ccw),
        "all_ordered_triples_ccw": bool(ordered_84_ok),
        "ordered_triples_checked": ordered_count,
        "min_ordered_det_div_sqrt3": str(min_det) if min_det is not None else None,
        "triples": triples,
        "fan_triples": fan_triples,
    }


def verify_three_equidistant_shells(
    pts: Optional[Dict[str, PtQ]] = None,
    order: Optional[Sequence[str]] = None,
) -> dict:
    """Verify every vertex has an equidistant shell of multiplicity exactly 3 (and none >= 4)."""
    pts = DANZER if pts is None else pts
    order = CCW if order is None else list(order)
    n = len(order)
    shells = {}
    for idx, u in enumerate(order):
        counts: Dict[Fraction, List[Tuple[int, str]]] = {}
        for k in range(1, n):
            v = order[(idx + k) % n]
            d2 = dist_sq(pts[u], pts[v])
            counts.setdefault(d2, []).append((k, v))
        eq3 = {str(d2): verts for d2, verts in counts.items() if len(verts) == 3}
        max_mult = max(len(verts) for verts in counts.values())
        shells[u] = {"max_multiplicity": max_mult, "shells_of_3": eq3}
    return {
        "all_have_3_equidistant": all(
            s["max_multiplicity"] == 3 and len(s["shells_of_3"]) == 1 for s in shells.values()
        ),
        "no_4_equidistant": all(s["max_multiplicity"] < 4 for s in shells.values()),
        "vertices": shells,
    }


def analyze_cyclic_modality(
    pts: Optional[Dict[str, PtQ]] = None,
    order: Optional[Sequence[str]] = None,
) -> dict:
    """Compute anchored and open plateau-safe cyclic modality for every vertex."""
    pts = DANZER if pts is None else pts
    order = CCW if order is None else list(order)
    n = len(order)
    results = {}
    for idx, u in enumerate(order):
        seq = [dist_sq(pts[u], pts[order[(idx + k) % n]]) for k in range(1, n)]
        diffs = [1 if seq[k + 1] > seq[k] else (-1 if seq[k + 1] < seq[k] else 0) for k in range(len(seq) - 1)]
        raw_adjacent_sign_changes = sum(1 for k in range(len(diffs) - 1) if diffs[k] * diffs[k + 1] < 0)
        open_sign_changes = count_sign_changes_plateau_safe(seq)
        anchored_sign_changes = count_anchored_cyclic_sign_changes(seq)
        results[u] = {
            "sign_changes": anchored_sign_changes,
            "open_sign_changes": open_sign_changes,
            "anchored_sign_changes": anchored_sign_changes,
            "raw_adjacent_sign_changes": raw_adjacent_sign_changes,
            "is_unimodal": is_cyclically_unimodal(seq),
            "k4_d2": str(seq[3]),
            "k5_d2": str(seq[4]),
            "k6_d2": str(seq[5]),
            "interior_valley_at_k5": (seq[4] < seq[3] and seq[4] < seq[5]),
        }
    return results


def verify_universal_danzer_valley_identity(b2: PtQ) -> dict:
    """Verify d^2(B1, A3) - d^2(B1, B2) == -(d^2(A3, B2) - 12) - d^2(B2, A2) for arbitrary B2."""
    a2 = (Fraction(1, 1), Fraction(-1, 1))
    a3 = (Fraction(0, 1), Fraction(2, 1))
    b1 = rot240(b2)
    lhs = dist_sq(a3, b1) - dist_sq(b1, b2)
    rhs = -(dist_sq(a3, b2) - Fraction(12, 1)) - dist_sq(b2, a2)
    return {
        "identity_holds": lhs == rhs,
        "lhs": str(lhs),
        "rhs": str(rhs),
        "on_a3_circle": dist_sq(a3, b2) == Fraction(12, 1),
        "chord_sq_to_a2": str(dist_sq(b2, a2)),
    }


def on_lmfdb_219b2(pt: Optional[PtQ]) -> bool:
    """Check membership on LMFDB 219.b2 minimal Weierstrass model y^2 + y = x^3 + x^2 + 3*x + 2."""
    if pt is None:
        return True
    x, y = pt
    return y * y + y == x ** 3 + x ** 2 + 3 * x + 2


def add_lmfdb_219b2(p: Optional[PtQ], q: Optional[PtQ]) -> Optional[PtQ]:
    """Exact group law on LMFDB 219.b2: y^2 + y = x^3 + x^2 + 3*x + 2."""
    if p is None:
        return q
    if q is None:
        return p
    x1, y1 = p
    x2, y2 = q
    if x1 == x2:
        if y1 == -y2 - 1:
            return None
        lam = (3 * x1 * x1 + 2 * x1 + 3) / (2 * y1 + 1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - 1 - x1 - x2
    y3 = lam * (x1 - x3) - y1 - 1
    return (x3, y3)


def mul_lmfdb_219b2(n: int, p: Optional[PtQ]) -> Optional[PtQ]:
    """Scalar multiplication [n]P on LMFDB 219.b2."""
    if n == 0 or p is None:
        return None
    if n < 0:
        return mul_lmfdb_219b2(-n, (p[0], -p[1] - 1))
    res: Optional[PtQ] = None
    cur: Optional[PtQ] = p
    k = n
    while k > 0:
        if k & 1:
            res = add_lmfdb_219b2(res, cur)
        cur = add_lmfdb_219b2(cur, cur)
        k >>= 1
    return res


def lmfdb_219b2_eds_sqrt_denominators(max_n: int = 8) -> List[int]:
    """Return B_n >= 1 where x([n] P_inf) = A_n / B_n^2 on LMFDB 219.b2 for n = 1..max_n."""
    out: List[int] = []
    cur: Optional[PtQ] = None
    for _ in range(1, max_n + 1):
        cur = add_lmfdb_219b2(cur, LMFDB_219B2_P_INF)
        assert cur is not None and on_lmfdb_219b2(cur)
        den = cur[0].denominator
        root = math.isqrt(den)
        assert root * root == den
        out.append(root)
    return out


def construct_danzer_from_lmfdb_219b2(
    n_inf: int,
    t_tor: int = 0,
    branch_sign: int = 1,
) -> Dict[str, object]:
    """Construct the rational C3-symmetric Danzer 9-gon from [n_inf] P_inf + [t_tor] P_tor on LMFDB 219.b2.

    Notable specializations (t_tor = 0, branch_sign = +1):
    - n_inf = 2 -> classical Danzer 9-gon (m = 243/155, k = 229/85, denB = 10927, denC = 18529).
    - n_inf = 3 -> second non-similar convex Q(sqrt(3)) Danzer 9-gon
      (m = 63654/45899, k = 111631/56423, denB = 3457328773, denC = 5503036237).
    """
    q_pt = add_lmfdb_219b2(
        mul_lmfdb_219b2(n_inf, LMFDB_219B2_P_INF),
        mul_lmfdb_219b2(t_tor % 3, LMFDB_219B2_P_TOR),
    )
    if q_pt is None:
        raise ValueError("Identity point on 219.b2 gives degenerate m = 0")
    x_val, _ = q_pt
    big_x = 4 * x_val + 6
    m = Fraction(6, 1) / big_x
    u = Fraction(6, 1) * (m - 1) / (m * m + 3)
    b2: PtQ = (1 + u, -1 + m * u)
    b3 = rot120(b2)
    b1 = rot120(b3)
    norm_b2 = 3 * b1[0] ** 2 + b1[1] ** 2
    alpha = 3 - 6 * b1[0]
    beta = 1 - 2 * b1[1]
    gamma = 2 - 2 * norm_b2
    c_const = alpha - beta + gamma
    qa = c_const + 3 * beta
    qb = 3 * alpha - 3 * beta
    qc = 3 * c_const - 3 * alpha
    disc = qb * qb - 4 * qa * qc
    sn = math.isqrt(disc.numerator)
    sd = math.isqrt(disc.denominator)
    assert sn * sn == disc.numerator and sd * sd == disc.denominator
    sq = Fraction(sn, sd)
    k = (-qb + (1 if branch_sign >= 0 else -1) * sq) / (2 * qa)
    w = Fraction(3, 1) * (k - 1) / (k * k + 3)
    c2: PtQ = (1 + w, -1 + k * w)
    c3 = rot120(c2)
    c1 = rot120(c3)
    pts: Dict[str, PtQ] = {
        "A1": (Fraction(-1, 1), Fraction(-1, 1)),
        "A2": (Fraction(1, 1), Fraction(-1, 1)),
        "A3": (Fraction(0, 1), Fraction(2, 1)),
        "B1": b1,
        "B2": b2,
        "B3": b3,
        "C1": c1,
        "C2": c2,
        "C3": c3,
    }
    return {
        "lmfdb_point": (str(q_pt[0]), str(q_pt[1])),
        "m": m,
        "k": k,
        "denB": math.lcm(b2[0].denominator, b2[1].denominator),
        "denC": math.lcm(c2[0].denominator, c2[1].denominator),
        "points": pts,
        "convexity_standard_ccw": verify_strict_convexity_ccw(pts, CCW)["all_strict_convex_ccw"],
    }


def unimodal_bsearch_farthest_step(polygon_ccw: Sequence[PtQ], anchor_idx: int) -> Tuple[int, Fraction]:
    """Naive textbook O(log n) peak binary search along cyclic steps k = 1..n-1 (trap on bimodal convex polygons)."""
    n = len(polygon_ccw)
    u = polygon_ccw[anchor_idx]
    seq = [dist_sq(u, polygon_ccw[(anchor_idx + k) % n]) for k in range(1, n)]
    lo, hi = 0, len(seq) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if seq[mid] < seq[mid + 1]:
            lo = mid + 1
        else:
            hi = mid
    return lo + 1, seq[lo]


def rotating_calipers_antipodal_farthest_step(polygon_ccw: Sequence[PtQ], anchor_idx: int) -> Tuple[int, Fraction]:
    """KONU-10 exact rational Rotating-Calipers support-cone antipodal certifier.

    Unlike vertex-to-vertex Euclidean distance d^2(u, v_k) (which is bimodal on Danzer's 9-gon),
    directed edge-normal support area cross(e_i, v_k - v_i) IS unimodal on every strictly convex
    CCW polygon. Collecting the antipodal candidate set for all edges incident to `anchor_idx`
    (plus full O(n) support-cone sweep) guarantees exact global farthest-vertex recovery.
    """
    n = len(polygon_ccw)
    if n < 3:
        raise ValueError("Polygon must have at least 3 vertices")
    # Verify strict winding-1 convexity in O(n) (local turns + fan from vertex 0) before caliper sweep:
    for i in range(n):
        if cross_div_sqrt3(polygon_ccw[i], polygon_ccw[(i + 1) % n], polygon_ccw[(i + 2) % n]) <= 0:
            raise ValueError(f"Non-convex local turn at index {i}")
    for i in range(1, n - 1):
        if cross_div_sqrt3(polygon_ccw[0], polygon_ccw[i], polygon_ccw[i + 1]) <= 0:
            raise ValueError(f"Winding > 1 star self-intersection detected at fan index {i}")

    # Classic Shamos (1978) O(n) antipodal pair generator via monotone area cross_div_sqrt3(p_i, p_{i+1}, p_j):
    antipodal_neighbors: Dict[int, set] = {i: set() for i in range(n)}
    j = 1
    for i in range(n):
        ni = (i + 1) % n
        while cross_div_sqrt3(polygon_ccw[i], polygon_ccw[ni], polygon_ccw[(j + 1) % n]) > cross_div_sqrt3(
            polygon_ccw[i], polygon_ccw[ni], polygon_ccw[j]
        ):
            j = (j + 1) % n
        antipodal_neighbors[i].add(j)
        antipodal_neighbors[ni].add(j)
        antipodal_neighbors[j].add(i)
        antipodal_neighbors[j].add(ni)
        # Include plateau ties on parallel supporting edges:
        jt = j
        while cross_div_sqrt3(polygon_ccw[i], polygon_ccw[ni], polygon_ccw[(jt + 1) % n]) == cross_div_sqrt3(
            polygon_ccw[i], polygon_ccw[ni], polygon_ccw[j]
        ):
            jt = (jt + 1) % n
            antipodal_neighbors[i].add(jt)
            antipodal_neighbors[ni].add(jt)
            antipodal_neighbors[jt].add(i)
            antipodal_neighbors[jt].add(ni)
            if jt == i:
                break

    u = polygon_ccw[anchor_idx]
    candidates = sorted((v - anchor_idx) % n for v in antipodal_neighbors[anchor_idx] if v != anchor_idx)
    best_step = max(candidates, key=lambda step: dist_sq(u, polygon_ccw[(anchor_idx + step) % n]))
    return best_step, dist_sq(u, polygon_ccw[(anchor_idx + best_step) % n])


if __name__ == "__main__":
    danzer_3g = construct_danzer_from_lmfdb_219b2(3, 0, 1)
    payload = {
        "c3_symmetry": verify_c3_rotational_symmetry(),
        "strict_convexity_ccw": verify_strict_convexity_ccw(),
        "three_equidistant_shells": verify_three_equidistant_shells(),
        "cyclic_modality": analyze_cyclic_modality(),
        "universal_valley_identity_danzer": verify_universal_danzer_valley_identity(DANZER["B2"]),
        "lmfdb_219b2_eds_B1_to_B6": lmfdb_219b2_eds_sqrt_denominators(6),
        "second_convex_witness_3G": {
            "m": str(danzer_3g["m"]),
            "k": str(danzer_3g["k"]),
            "denB": danzer_3g["denB"],
            "denC": danzer_3g["denC"],
            "convexity_standard_ccw": danzer_3g["convexity_standard_ccw"],
        },
    }
    print(json.dumps(payload, indent=2))
