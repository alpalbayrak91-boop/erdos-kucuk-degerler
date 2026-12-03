#!/usr/bin/env python3
"""Independent numerical & structural verifier for formal-conjectures #9208 and #9209."""
import hashlib
import math
import pathlib


def gompertz_integral_simpson(u_max: float = 40.0, n_steps: int = 200000) -> float:
    """Compute delta = integral_0^inf exp(-u) / (1 + u) du via composite Simpson's rule."""
    if n_steps % 2 != 0:
        n_steps += 1
    h = u_max / n_steps
    def f(u: float) -> float:
        return math.exp(-u) / (1.0 + u)
    total = f(0.0) + f(u_max)
    for i in range(1, n_steps):
        w = 4.0 if i % 2 == 1 else 2.0
        total += w * f(i * h)
    return total * h / 3.0


def omega(n: int) -> int:
    """Number of distinct prime factors of n (0 for n <= 1)."""
    if n <= 1:
        return 0
    cnt = 0
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            cnt += 1
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        cnt += 1
    return cnt


def num_divisors(m: int) -> int:
    """Divisor-counting function sigma_0(m) (0 for m = 0)."""
    if m == 0:
        return 0
    ans = 1
    d = 2
    x = m
    while d * d <= x:
        if x % d == 0:
            exp = 0
            while x % d == 0:
                x //= d
                exp += 1
            ans *= (exp + 1)
        d += 1
    if x > 1:
        ans *= 2
    return ans


def main() -> int:
    delta = gompertz_integral_simpson()
    lower = 0.5 + 0.25 * math.exp(-3.0)
    upper = 1.0 - 0.5 * math.exp(-1.0)
    oeis_a073003_ref = 0.596347362323194
    assert lower < delta < upper, f'Bounds failed: {lower} < {delta} < {upper}'
    assert abs(delta - oeis_a073003_ref) < 1e-12, f'Mismatch vs A073003: {delta}'
    assert -delta < -0.5 and -1.0 < -delta, 'Old sign-bug range check failed'

    divergent = [n for n in range(1, 1001) if omega(n) != num_divisors(omega(n))]
    assert divergent[0] == 30, f'Expected first divergence at 30, got {divergent[0]}'
    assert omega(30) == 3 and num_divisors(omega(30)) == 2

    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    primorial_checks = []
    prod = 1
    for k in range(0, len(primes) + 1):
        if k > 0:
            prod *= primes[k - 1]
        om = omega(prod)
        buggy = num_divisors(om)
        assert om == k, f'Primorial P_{k}={prod} omega mismatch: {om}'
        primorial_checks.append((k, prod, om, buggy))

    print(f'FC9208_DELTA={delta:.15f} LOWER={lower:.9f} UPPER={upper:.9f} ABS_ERR_A073003={abs(delta - oeis_a073003_ref):.2e}')
    print(f'FC9209_FIRST_DIVERGENCE={divergent[0]} DIVERGENT_COUNT_1_TO_1000={len(divergent)} OMEGA_30={omega(30)} SIGMA0_OMEGA_30={num_divisors(omega(30))}')
    print('FC9209_PRIMORIALS=' + ','.join(f'k={k}:omega={om}:buggy={b}' for k, _, om, b in primorial_checks))

    base = pathlib.Path(__file__).resolve().parent
    for fname in [
        '0001-fix-9208-gompertz-constant-sign.patch',
        '0002-fix-9209-group-prime-divisors.patch',
        'VerifyFC9208_9209.lean',
        'verify_fc_9208_9209.py',
    ]:
        fpath = base / fname
        if fpath.exists():
            data = fpath.read_bytes()
            print(f'ARTIFACT {fname} bytes={len(data)} sha256={hashlib.sha256(data).hexdigest()}')
    print('VERIFY_PY_EXIT=0')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
