#!/usr/bin/env python3
"""Independent numerical and structural verifier for Erdos Problem 818 (Solymosi 2009).

Checks every intermediate inequality in Erdos818Solymosi.lean:
1. Reduction A -> strictly positive B with |B| >= (2/5)|A| for |A| >= 5.
2. Cauchy-Schwarz: |B|^4 <= |B*B| * E_x(B) and E_x(B) == sum_q s(q)^2.
3. Dyadic pigeonhole: E_x(B) <= 4 * (floor(log2 |B|) + 1) * |S| * t^2.
4. Solymosi consecutive-ray geometry: disjointness of L_i + L_{i+1}, injectivity,
   and |S| * t^2 <= 2 * |B + B|^2.
5. Final explicit constant c = min(log(2) / (625 * K^2), log(2) / 16).
"""

from collections import defaultdict
from fractions import Fraction
import math
import sys


def verify_positive_set(B):
    assert len(B) >= 2
    assert all(x > 0 for x in B)
    sumset = {a + b for a in B for b in B}
    prodset = {a * b for a in B for b in B}
    prod_fibers = defaultdict(int)
    rays = defaultdict(list)
    for x in B:
        for y in B:
            prod_fibers[x * y] += 1
            rays[Fraction(y, x)].append((x, y))
    e_prod = sum(v * v for v in prod_fibers.values())
    e_ray = sum(len(pts) ** 2 for pts in rays.values())
    assert e_prod == e_ray, f"Energy mismatch: {e_prod} != {e_ray}"
    assert len(B) ** 4 <= len(prodset) * e_prod

    L = int(math.floor(math.log2(len(B)))) + 1
    buckets = defaultdict(list)
    for q, pts in rays.items():
        j = int(math.floor(math.log2(len(pts))))
        assert 0 <= j < L
        buckets[j].append(q)
    best_j = max(range(L), key=lambda j: 4 * len(buckets[j]) * (2 ** j) ** 2)
    t = 2 ** best_j
    S = sorted([q for q, pts in rays.items() if len(pts) >= t])
    assert e_ray <= 4 * L * len(S) * (t ** 2)

    if len(S) >= 2:
        seen = set()
        for i in range(len(S) - 1):
            qL, qR = S[i], S[i + 1]
            Wi = set()
            for x1, y1 in rays[qL]:
                for x2, y2 in rays[qR]:
                    uv = (x1 + x2, y1 + y2)
                    assert uv[0] in sumset and uv[1] in sumset
                    slope = Fraction(uv[1], uv[0])
                    assert qL < slope < qR
                    Wi.add(uv)
            assert len(Wi) == len(rays[qL]) * len(rays[qR])
            assert seen.isdisjoint(Wi)
            seen |= Wi
        assert len(seen) <= len(sumset) ** 2
    assert len(S) * (t ** 2) <= 2 * (len(sumset) ** 2)
    assert len(B) ** 4 <= 8 * L * (len(sumset) ** 2) * len(prodset)
    return len(sumset), len(prodset), e_ray


def verify_set(name, A):
    A = sorted(set(A))
    assert len(A) >= 2
    sumset = {a + b for a in A for b in A}
    prodset = {a * b for a in A for b in A}
    K = len(sumset) / len(A)
    c = min(math.log(2.0) / (625.0 * K * K), math.log(2.0) / 16.0)
    lhs = c * (len(A) ** 2) / math.log(len(A))
    assert lhs <= len(prodset) + 1e-12, f"{name}: {lhs} > {len(prodset)}"
    if len(A) >= 5:
        apos = [x for x in A if x > 0]
        aneg = [-x for x in A if x < 0]
        B = apos if len(apos) >= len(aneg) else aneg
        assert 2 * len(A) <= 5 * len(B)
        verify_positive_set(B)
    return f"{name}: |A|={len(A)} |A+A|={len(sumset)} K={K:.3f} |A*A|={len(prodset)} lhs={lhs:.4f} PASS"


def main():
    cases = [
        ("small_2", [0, 1]),
        ("small_3_neg", [-5, 0, 2]),
        ("small_4", [-3, -1, 0, 4]),
        ("ap_1_12", list(range(1, 13))),
        ("ap_1_25", list(range(1, 26))),
        ("neg_ap_20", list(range(-20, 0))),
        ("mixed_sym_15", list(range(-7, 8))),
        ("shifted_ap", [100 + 3 * i for i in range(18)]),
        ("geom_2", [2 ** i for i in range(12)]),
        ("grid_2d", [2 * i + 7 * j for i in range(1, 6) for j in range(1, 5)]),
    ]
    for name, A in cases:
        print(verify_set(name, A))
    print(f"ALL {len(cases)}/{len(cases)} CASES PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
