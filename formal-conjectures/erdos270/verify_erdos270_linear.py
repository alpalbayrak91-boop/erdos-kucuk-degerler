#!/usr/bin/env python3
"""Independent verification for Erdos Problem #270 linear variant (erdos_270.variants.linear).

Checks:
1. Product identity: prod_{i=k+1}^{2k} i == (2k)! / k! == recurrence d(k+1) = 2*(2k+1)*d(k) (OEIS A001813) for k=0..60.
2. Divisibility: d(k) | d(N) for all 0 <= k <= N <= 30.
3. Geometric tail bound: (2*(2N+1))^m * d(N) <= d(N+m) for 0 <= N <= 20, 0 <= m <= 10.
4. High-precision (80-digit Decimal) check of S = sum_{k>=1} 1/d(k) and 0 < N*d(N)*R_N <= N/(4N+1) < 1 for N=1..25.
5. Zero sorry/admit/decide audit on Erdos270Linear.lean.
"""
from decimal import Decimal, getcontext
from fractions import Fraction
import hashlib
import math
from pathlib import Path

getcontext().prec = 80


def prod_icc(k: int) -> int:
    res = 1
    for i in range(k + 1, 2 * k + 1):
        res *= i
    return res


def main() -> None:
    # 1. Recurrence vs direct product vs factorial ratio (OEIS A001813)
    d = [1]
    for k in range(60):
        d.append(2 * (2 * k + 1) * d[-1])
    for k in range(61):
        p = prod_icc(k)
        f = math.factorial(2 * k) // math.factorial(k)
        assert p == d[k] == f, f"Mismatch at k={k}: {p}, {d[k]}, {f}"

    # 2. Divisibility
    div_checks = 0
    for n in range(31):
        for k in range(n + 1):
            assert d[n] % d[k] == 0
            div_checks += 1

    # 3. Geometric lower bound
    geom_checks = 0
    for n in range(21):
        base = 2 * (2 * n + 1)
        for m in range(11):
            assert (base ** m) * d[n] <= d[n + m]
            geom_checks += 1

    # 4. High-precision Decimal partial sums and tail bounds
    terms = [Decimal(1) / Decimal(d[k]) for k in range(1, 61)]
    s_approx = sum(terms, Decimal(0))
    tail_checks = 0
    for n in range(1, 26):
        head = sum((Fraction(1, d[k]) for k in range(1, n + 1)), Fraction(0))
        scaled_head = Fraction(n * d[n]) * head
        assert scaled_head.denominator == 1
        tail = sum(terms[n:], Decimal(0))
        t_val = Decimal(n * d[n]) * tail
        bound = Decimal(n) / Decimal(4 * n + 1)
        assert Decimal(0) < t_val <= bound < Decimal(1)
        tail_checks += 1

    # 5. Lean file audit
    lean_path = Path(__file__).parent / "Erdos270Linear.lean"
    lean_text = lean_path.read_text(encoding="utf-8")
    sha = hashlib.sha256(lean_text.encode("utf-8")).hexdigest()
    assert "sorry" not in lean_text, "Found sorry in Erdos270Linear.lean"
    assert "admit" not in lean_text, "Found admit in Erdos270Linear.lean"
    assert "decide" not in lean_text, "Found decide in Erdos270Linear.lean"

    print("PASS verify_erdos270_linear.py")
    print(f"RECURRENCE_CHECKS=61 DIV_CHECKS={div_checks} GEOM_CHECKS={geom_checks} TAIL_CHECKS={tail_checks}")
    print(f"FIRST_6_DENOMS={d[1:7]}")
    print(f"SERIES_ID_APPROX={str(s_approx)[:35]}")
    print(f"LEAN_SHA256={sha}")
    print(f"LEAN_BYTES={len(lean_text.encode('utf-8'))}")
    print(f"LEAN_CHR36={lean_text.count(chr(36))}")


if __name__ == "__main__":
    main()
