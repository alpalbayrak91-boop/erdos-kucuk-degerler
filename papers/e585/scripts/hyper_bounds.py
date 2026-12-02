#!/usr/bin/env python3
"""Arithmetic behind the section "All members of T(m)" (version 1.1): the hyperedge family T(m) compared with the other families.

1. Edge counts of T(m) built from the definition (families.py): n = 10m/3 + 3 and e = 15m + 2 hold for
   3 | m, m >= 12; for m = 9 the triple {x_7, y_1, y_10} has only two distinct elements (y_10 = y_1).
2. Lower bounds at every n (all follow from the families by Lemma 2.1(c),(d)):
     cycle(n)  = 4n - 10 (odd n >= 17), 4n - 11 (even n >= 16)                      [cycle family, thm:cycle]
     cubic(n)  = 17m + 2 - 5j, m = ceil((n-3)/4), j = 4m + 3 - n  (n >= 36)          [cubic family, thm:cubic]
     triple(n) = 5n - 9 - 3p(n), p(n) least p with D(p) >= n - 2 - p                [triple bound, prop:triple]
     hyper(n)  = max( 15m0 + 2 + 3(n - n0),  15m1 + 2 - 6(n1 - n) )  (n >= 73)       [hyperedge family, thm:T]
               where n0 = 10m0/3 + 3 <= n <= n1 = 10m1/3 + 3 are consecutive members with m0, m1 >= 21,
               3 | m: add vertices of degree 3 to T(m0), or delete vertices a (degree 6) of T(m1).
   For n >= 73, hyper(n) - 4.5 n depends only on n mod 10 (all multiples of 3 from 21 on are admissible).
3. Thresholds and a LaTeX table (written to papers/e585/hyper_table.tex).
usage (from the repository root): python3 papers/e585/scripts/hyper_bounds.py [N]
"""
import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from families import BASE_T, gp, shifted, template  # noqa: E402

N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000

# ---------------------------------------------------------------- 1. edge counts of T(m)
print("# 1. T(m) from the definition (families.py template)")
for m in range(9, 31, 3):
    hyper = shifted(BASE_T, m)
    sizes = sorted({len(set(T)) for T in hyper})
    n, E = template(*gp(m), [sorted(set(T)) for T in hyper])
    short = [T for T in hyper if len(set(T)) < 3]
    print(f"m={m:2d} n={n:3d} (10m/3+3={10 * m // 3 + 3:3d}) e={len(E):3d} (15m+2={15 * m + 2:3d}) "
          f"triple sizes={sizes} degenerate triples={short}")


# ---------------------------------------------------------------- 2. the bounds
def D(v):
    return (v * ((v - 1) // 2)) // 3 - (1 if v % 6 == 5 else 0)


pn, p = {}, 0
for n in range(2, N):
    while D(p) < n - 2 - p:
        p += 1
    pn[n] = p


def triple(n):
    return 5 * n - 9 - 3 * pn[n]


def cycle(n):
    return 4 * n - 10 if n % 2 else 4 * n - 11


def cubic(n):
    m = -(-(n - 3) // 4)
    j = 4 * m + 3 - n
    return 17 * m + 2 - 5 * j


def hyper(n):
    assert n >= 73
    m0 = 21 + 3 * ((n - 73) // 10)           # largest admissible member with n0 <= n
    n0 = 10 * m0 // 3 + 3
    m1 = m0 if n0 == n else m0 + 3
    n1 = 10 * m1 // 3 + 3
    return max(15 * m0 + 2 + 3 * (n - n0), 15 * m1 + 2 - 6 * (n1 - n))


Fr = Fraction
print("# 2. hyper(n) - 4.5 n by n mod 10 (n >= 73)")
per = {}
for n in range(73, N):
    per.setdefault(n % 10, set()).add(Fr(hyper(n)) - Fr(9, 2) * n)
for r in sorted(per):
    print(f"  n = {r} mod 10: hyper(n) - 4.5n = {sorted(float(x) for x in per[r])}")
c_hyp = min(min(v) for v in per.values())
print(f"min over n >= 73 of hyper(n) - 4.5n = {float(c_hyp)}  (so a(n) >= 4.5n {float(c_hyp):+} for n >= 73)")
print("hyper(n) = 4.5n - 11.5 exactly when n = 3 mod 10:",
      all((Fr(hyper(n)) - Fr(9, 2) * n == Fr(-23, 2)) == (n % 10 == 3) for n in range(73, N)))


def first_always(f, g, start):
    """least n0 >= start with f(n) > g(n) for all n0 <= n < N"""
    last = start - 1
    for n in range(start, N):
        if not f(n) > g(n):
            last = n
    return last + 1


print("# 3. thresholds (checked for n < N =", N, ")")
print("hyper(n) > cubic(n) for all n >=", first_always(hyper, cubic, 73))
print("hyper(n) > 4.25n - 13 for all n >=", first_always(hyper, lambda n: 4.25 * n - 13, 73))
print("hyper(n) > cycle(n) for all n >=", first_always(hyper, cycle, 73))
print("triple(n) > hyper(n) for all n >=", first_always(triple, hyper, 73))
print("triple(n) > 4.5n - 11.5 for all n >=", first_always(triple, lambda n: 4.5 * n - 11.5, 10))
print("triple(n) > cubic(n) for all n >=", first_always(triple, cubic, 36))
print("triple(n) > 4.25n - 13 for all n >=", first_always(triple, lambda n: 4.25 * n - 13, 10))
print("explicit forms (v1.1, for n >= N): 5n-9-3ceil(sqrt(6n)) > 4.5n-11.5 for all n >=",
      first_always(lambda n: 5 * n - 9 - 3 * math.isqrt(6 * n - 1) - 3, lambda n: 4.5 * n - 11.5, 10),
      "(ceil(sqrt(6n)) = isqrt(6n-1)+1); cubic(n) <= 4.25n-10.75 for 36 <= n < N:",
      all(cubic(n) <= 4.25 * n - 10.75 for n in range(36, N)))
print("largest n < N with triple(n) <= hyper(n):", max(n for n in range(73, N) if triple(n) <= hyper(n)))

import csv  # noqa: E402
with open(os.path.join(HERE, "..", "data", "table.csv")) as f:
    tab = {int(r["n"]): int(r["edges"]) for r in csv.DictReader(f)}
print("Table (data/table.csv) >= hyper(n) for 73 <= n <= 80:", all(tab[n] >= hyper(n) for n in range(73, 81)),
      [(n, tab[n], hyper(n)) for n in range(73, 81)])

# ---------------------------------------------------------------- 4. LaTeX table
rows = [73, 78, 83, 103, 123, 153, 183, 203, 303, 503, 1003]
lines = []
for n in rows:
    lines.append(f"{n} & {cycle(n)} & {cubic(n)} & {triple(n)} & {hyper(n)} \\\\")
    print(f"n={n}: cycle {cycle(n)}, cubic {cubic(n)}, triple {triple(n)}, hyper {hyper(n)}")
out = os.path.join(HERE, "..", "hyper_table.tex")
with open(out, "w") as f:
    f.write("% generated by scripts/hyper_bounds.py; do not edit\n" + "\n".join(lines) + "\n\\bottomrule\n")   # \bottomrule here: it cannot follow \input
print("written", os.path.relpath(out))
