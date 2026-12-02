#!/usr/bin/env python3
"""Arithmetic behind Proposition 5.6: the bound 5n - 9 - 3p(n), where p(n) is the least p with
D(p) >= n - 2 - p (D = packing numbers, OEIS A001839, given for every p by the Schoenheim-Spencer
formula floor(p/3 * floor((p-1)/2)) - [p = 5 mod 6]; the script checks this formula against the
OEIS values used in make_table.py).  Prints the thresholds from which it exceeds the other linear
bounds of the note (version 1.1: also the actual values of the cubic family, not only the line 4.25n - 13), and checks the explicit form 5n - 9 - 3*ceil(sqrt(6n)) for 10 <= n < N.
usage: python3 papers/e585/scripts/triple_bounds.py [N]"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
from make_table import A001839  # noqa: E402


def D(v):
    return (v * ((v - 1) // 2)) // 3 - (1 if v % 6 == 5 else 0)


assert [D(v) for v in range(len(A001839))] == A001839
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
pn, p = {}, 0
for n in range(2, N):
    while D(p) < n - 2 - p:
        p += 1
    pn[n] = p
tb = {n: 5 * n - 9 - 3 * pn[n] for n in pn}


def first_always(f):
    last = 1
    for n in range(10, N):
        if not tb[n] > f(n):
            last = n
    return last + 1


print("N =", N)
print("exceeds 4n-10 (odd) / 4n-11 (even) for all n >=", first_always(lambda n: 4 * n - 10 if n % 2 else 4 * n - 11))
print("exceeds 4.25n-13 for all n >=", first_always(lambda n: 4.25 * n - 13))


def cubic(n):
    """value of the cubic family itself at n >= 36 (thm:cubic): G_m, m = ceil((n-3)/4), minus j = 4m+3-n
    vertices a of degree 5.  Added in version 1.1: version 1.0 compared only with the line 4.25n - 13."""
    m = -(-(n - 3) // 4)
    return 17 * m + 2 - 5 * (4 * m + 3 - n)


last = max(n for n in range(36, N) if not tb[n] > cubic(n))
print("exceeds the cubic family itself (17m+2-5j, n >= 36) for all n >=", last + 1)
print("at n = 70..73: triple bound", [tb[n] for n in range(70, 74)], "cubic family", [cubic(n) for n in range(70, 74)],
      "4.25n-13", [4.25 * n - 13 for n in range(70, 74)])
print("exceeds 4.5n-11.5 for all n >=", first_always(lambda n: 4.5 * n - 11.5))
bad = [n for n in range(10, N) if tb[n] < 5 * n - 9 - 3 * math.ceil(math.sqrt(6 * n))]
print("5n-9-3*ceil(sqrt(6n)) <= bound for all 10 <= n < N:", not bad, bad[:5])
print("examples:", {n: tb[n] for n in (16, 23, 41, 78)})
