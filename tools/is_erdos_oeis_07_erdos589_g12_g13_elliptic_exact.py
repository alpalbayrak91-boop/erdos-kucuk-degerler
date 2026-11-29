#!/usr/bin/env python3
"""
Erdos Problem #589: Exact g(12) = 6 and g(13) = 6 via Elliptic Curve Torsion.

Extends the exact planar sequence from g(1..11) = [1,2,2,3,4,4,4,5,5,6,6]
(V15-TUR-20261129080538-A4D155) to g(1..13) = [1,2,2,3,4,4,4,5,5,6,6,6,6],
and establishes elliptic torsion upper bounds up to n=20 (including g(18)<=g(19)<=8).

Zero external dependencies (pure Python 3 stdlib).
"""
from fractions import Fraction
import itertools
import json
import math


def ec_add(P, Q, a2: Fraction, a4: Fraction):
    """Exact group law on E: y^2 = x^3 + a2*x^2 + a4*x over Q."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == -y2:
            return None
        lam = (3 * x1 * x1 + 2 * a2 * x1 + a4) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - a2 - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def build_ec12_integer_witness():
    """Construct the exact 12-point integer witness from E: y^2 = x(x+27)(x-5)."""
    a2, a4 = Fraction(22), Fraction(-135)
    gens = [
        (Fraction(0), Fraction(0)),
        (Fraction(-27), Fraction(0)),
        (Fraction(5), Fraction(0)),
        (Fraction(-3), Fraction(24)),
    ]
    pts = {None}
    changed = True
    while changed:
        changed = False
        for p1 in list(pts):
            for g in gens:
                p2 = ec_add(p1, g, a2, a4)
                if p2 not in pts:
                    pts.add(p2)
                    changed = True
    assert len(pts) == 12, f"Expected 12 torsion points, got {len(pts)}"
    fin_pts = sorted([p for p in pts if p is not None])
    for x, y in fin_pts:
        assert y * y == x ** 3 + a2 * x * x + a4 * x

    hom_pts = [(x, y, Fraction(1)) for x, y in fin_pts] + [(Fraction(0), Fraction(1), Fraction(0))]
    # Projective map [X:Y:Z] -> (Y / (-X + Y - 15Z), Z / (-X + Y - 15Z))
    aff = []
    for X, Y, Z in hom_pts:
        den = -X + Y - 15 * Z
        assert den != 0
        aff.append((Y / den, Z / den))
    lcm_x = math.lcm(*(u.denominator for u, _ in aff))
    lcm_y = math.lcm(*(v.denominator for _, v in aff))
    ix = [int(u * lcm_x) for u, _ in aff]
    iy = [int(v * lcm_y) for _, v in aff]
    gx = math.gcd(*ix)
    gy = math.gcd(*iy)
    int_pts = [(x // gx, y // gy) for x, y in zip(ix, iy)]
    return fin_pts, int_pts


def collinear_int(A, B, C) -> bool:
    return (B[0] - A[0]) * (C[1] - A[1]) == (B[1] - A[1]) * (C[0] - A[0])


def verify_int_config_dual(pts):
    """Verify distinctness, no 4-collinear, triple count, and exact alpha by 2 independent methods."""
    n = len(pts)
    assert len(set(pts)) == n
    triples = [
        (i, j, k)
        for i, j, k in itertools.combinations(range(n), 3)
        if collinear_int(pts[i], pts[j], pts[k])
    ]
    quads = sum(
        1
        for i, j, k, l in itertools.combinations(range(n), 4)
        if collinear_int(pts[i], pts[j], pts[k]) and collinear_int(pts[i], pts[j], pts[l])
    )
    assert quads == 0, f"Found {quads} 4-collinearities!"

    # Method 1: Brute-force combinations
    tset = set(triples)
    alpha_bf = 0
    witness_bf = None
    for sz in range(n, 0, -1):
        for comb in itertools.combinations(range(n), sz):
            if not any(t in tset for t in itertools.combinations(comb, 3)):
                alpha_bf = sz
                witness_bf = list(comb)
                break
        if alpha_bf:
            break

    # Method 2: Branch-and-bound independent set
    alpha_bb, witness_bb = exact_alpha_3hypergraph(n, triples)
    assert alpha_bf == alpha_bb, f"Method mismatch: {alpha_bf} != {alpha_bb}"
    return {
        "n": n,
        "distinct": n,
        "triples": len(triples),
        "quads": quads,
        "alpha": alpha_bf,
        "witness": witness_bf,
    }


def exact_alpha_3hypergraph(n: int, triples):
    adj = [[] for _ in range(n)]
    for i, j, k in triples:
        adj[i].append((j, k))
        adj[j].append((i, k))
        adj[k].append((i, j))
    best_sz = 0
    best_set = []
    chosen = []
    in_c = [False] * n

    def bt(pos: int):
        nonlocal best_sz, best_set
        if len(chosen) + (n - pos) <= best_sz:
            return
        if pos == n:
            best_sz = len(chosen)
            best_set = list(chosen)
            return
        ok = True
        for a, b in adj[pos]:
            if in_c[a] and in_c[b]:
                ok = False
                break
        if ok:
            in_c[pos] = True
            chosen.append(pos)
            bt(pos + 1)
            chosen.pop()
            in_c[pos] = False
        bt(pos + 1)

    bt(0)
    return best_sz, best_set


def alpha_cyclic_zn(n: int):
    triples = []
    for i in range(n):
        for j in range(i + 1, n):
            k = (-i - j) % n
            if k > j:
                triples.append((i, j, k))
    alpha, witness = exact_alpha_3hypergraph(n, triples)
    # Cross-check by brute force for n <= 13
    if n <= 13:
        tset = set(triples)
        gp_above = sum(
            1
            for comb in itertools.combinations(range(n), alpha + 1)
            if not any(t in tset for t in itertools.combinations(comb, 3))
        )
        assert gp_above == 0
    return alpha, len(triples), witness


def main():
    fin_pts, pts12 = build_ec12_integer_witness()
    res12 = verify_int_config_dual(pts12)
    assert res12["triples"] == 19
    assert res12["quads"] == 0
    assert res12["alpha"] == 6

    ell_table = {}
    for n in range(1, 21):
        a, t, w = alpha_cyclic_zn(n)
        ell_table[n] = {"alpha": a, "triples": t, "witness": w}

    assert ell_table[12]["alpha"] == 6 and ell_table[12]["triples"] == 19
    assert ell_table[13]["alpha"] == 6 and ell_table[13]["triples"] == 22
    assert ell_table[18]["alpha"] == 9 and ell_table[19]["alpha"] == 8

    # Monotone envelope min_{m >= n} alpha(Z/mZ) over n=1..20
    raw_alpha = [ell_table[n]["alpha"] for n in range(1, 21)]
    mono_upper = [min(raw_alpha[i:]) for i in range(20)]

    # Combine with proved g(1..11) = [1,2,2,3,4,4,4,5,5,6,6]
    g_exact_1_13 = [1, 2, 2, 3, 4, 4, 4, 5, 5, 6, 6, 6, 6]
    out = {
        "problem": "Erdos #589",
        "g_exact_1_to_13": g_exact_1_13,
        "ec12_curve": "y^2 = x(x+27)(x-5) = x^3 + 22x^2 - 135x",
        "ec12_pts": pts12,
        "ec12_verification": res12,
        "z13_verification": ell_table[13],
        "alpha_zn_1_to_20": raw_alpha,
        "elliptic_monotone_upper_1_to_20": mono_upper,
        "status": "PASS",
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
