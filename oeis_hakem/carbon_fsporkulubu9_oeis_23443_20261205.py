#!/usr/bin/env python3
"""
COI=0 Karbon OEIS Kor Hakem Dogrulayicisi
Paket: PAKET-K10-SANDPILE-CHIRAL-ORBITS-CARBON-20261206
Tarih: 2026-12-05
Hakem Hesap: fsporkulubu9@gmail.com (CARBON)

Sifirdan iki bagimsiz matematiksel motor (uretici veya onceki hakem kodu okunmadi):
  - Motor-1: Acik graf komsulugu uzerinde dogrudan Dhar yakma (burning) testi
    ve kucuk n icin fiziksel devrilme (toppling) ozdesligi + acik D_n / Z_2
    kanonik yorunge sayimi.
  - Motor-2A: Burnside lemmasi + 2-durumlu deterministik otomata gecis matrisi
    T = [[2, 1], [1, 1]] kuvvetleriyle sabit nokta sayimi.
  - Motor-2B: Euler totient + Fibonacci/Lucas kapali formulleri ve F_n icin
    6. mertebe palindromik dogrusal rekurens (3, 2, -9, 2, 3, -1) kontrolu.

Sifir adet para sembolu (chr(36) == 0).
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import pathlib
import unittest
from typing import List, Sequence, Set, Tuple

CLAIMED_A_TERMS: List[int] = [
    5, 11, 18, 41, 75, 173, 361, 846, 1900, 4555,
    10701, 25977, 62709, 153767, 376846, 931425, 2304775, 5731190, 14275961, 35672868,
]
CLAIMED_A_REGISTERED_OFFSET: int = 1
EXPECTED_A_TRUE_OFFSET: int = 3
EXPECTED_A_EXTRA_23_24: Tuple[int, int] = (89295480, 224029261)

CLAIMED_B_TERMS: List[int] = [
    1, 2, 6, 12, 33, 76, 203, 504, 1330, 3410,
    8955, 23256, 60957, 159094, 416702, 1089648, 2853229, 7466468, 19548759, 51170460,
]
CLAIMED_B_REGISTERED_OFFSET: int = 1
EXPECTED_B_EXTRA_21_22: Tuple[int, int] = (133969386, 350713222)


def build_wheel_graph(n: int) -> Tuple[List[List[int]], List[int]]:
    if n < 3:
        raise ValueError("Wheel graph W_n requires n >= 3.")
    adj: List[List[int]] = [[] for _ in range(n + 1)]
    degrees: List[int] = [0] * n
    for i in range(n):
        adj[i] = [(i - 1) % n, (i + 1) % n, n]
        adj[n].append(i)
        degrees[i] = 3
    return adj, degrees


def build_fan_graph(n: int) -> Tuple[List[List[int]], List[int]]:
    if n < 1:
        raise ValueError("Fan graph F_n requires n >= 1.")
    adj: List[List[int]] = [[] for _ in range(n + 1)]
    degrees: List[int] = [0] * n
    if n == 1:
        adj[0] = [1]
        adj[1] = [0]
        degrees[0] = 1
        return adj, degrees
    for i in range(n):
        nb: List[int] = [n]
        if i > 0:
            nb.append(i - 1)
        if i < n - 1:
            nb.append(i + 1)
        adj[i] = nb
        adj[n].append(i)
        degrees[i] = len(nb)
    return adj, degrees


def dhar_is_recurrent(
    n: int,
    adj: Sequence[Sequence[int]],
    degrees: Sequence[int],
    config: Sequence[int],
) -> bool:
    burned = [False] * (n + 1)
    burned[n] = True
    burned_count = 0
    changed = True
    while changed:
        changed = False
        for v in range(n):
            if not burned[v]:
                bn = sum(1 for u in adj[v] if burned[u])
                if config[v] + bn >= degrees[v]:
                    burned[v] = True
                    burned_count += 1
                    changed = True
    return burned_count == n


def toppling_returns_to_self(
    n: int,
    adj: Sequence[Sequence[int]],
    degrees: Sequence[int],
    config: Sequence[int],
) -> bool:
    state = [config[v] + 1 for v in range(n)]
    toppled_counts = [0] * n
    changed = True
    while changed:
        changed = False
        for v in range(n):
            if state[v] >= degrees[v]:
                state[v] -= degrees[v]
                toppled_counts[v] += 1
                if toppled_counts[v] > 1:
                    return False
                for u in adj[v]:
                    if u < n:
                        state[u] += 1
                changed = True
    return state == list(config) and all(t == 1 for t in toppled_counts)


def dihedral_canonical(config: Tuple[int, ...]) -> Tuple[int, ...]:
    n = len(config)
    rev = config[::-1]
    best = config
    for r in range(n):
        rot = config[r:] + config[:r]
        if rot < best:
            best = rot
        rrot = rev[r:] + rev[:r]
        if rrot < best:
            best = rrot
    return best


def reversal_canonical(config: Tuple[int, ...]) -> Tuple[int, ...]:
    rev = config[::-1]
    return config if config <= rev else rev


def motor1_wheel_dn_orbits(n: int, verify_toppling: bool = False) -> Tuple[int, int]:
    adj, degrees = build_wheel_graph(n)
    orbits: Set[Tuple[int, ...]] = set()
    rec_total = 0
    for cfg in itertools.product((0, 1, 2), repeat=n):
        is_rec = dhar_is_recurrent(n, adj, degrees, cfg)
        if verify_toppling:
            assert is_rec == toppling_returns_to_self(n, adj, degrees, cfg)
        if is_rec:
            rec_total += 1
            orbits.add(dihedral_canonical(cfg))
    return len(orbits), rec_total


def motor1_fan_z2_orbits(n: int, verify_toppling: bool = False) -> Tuple[int, int]:
    adj, degrees = build_fan_graph(n)
    orbits: Set[Tuple[int, ...]] = set()
    rec_total = 0
    for cfg in itertools.product(*(range(d) for d in degrees)):
        is_rec = dhar_is_recurrent(n, adj, degrees, cfg)
        if verify_toppling:
            assert is_rec == toppling_returns_to_self(n, adj, degrees, cfg)
        if is_rec:
            rec_total += 1
            orbits.add(reversal_canonical(cfg))
    return len(orbits), rec_total


Matrix2x2 = Tuple[Tuple[int, int], Tuple[int, int]]
TRANSFER_T: Matrix2x2 = ((2, 1), (1, 1))


def mat_mul(a: Matrix2x2, b: Matrix2x2) -> Matrix2x2:
    return (
        (a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
        (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]),
    )


def mat_pow(m: Matrix2x2, exp: int) -> Matrix2x2:
    res: Matrix2x2 = ((1, 0), (0, 1))
    base = m
    e = exp
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def vec_mat(v: Tuple[int, int], m: Matrix2x2) -> Tuple[int, int]:
    return (v[0] * m[0][0] + v[1] * m[1][0], v[0] * m[0][1] + v[1] * m[1][1])


def motor2a_wheel_dn_orbits(n: int) -> int:
    rot_sum = 0
    for r in range(n):
        d = math.gcd(n, r)
        td = mat_pow(TRANSFER_T, d)
        fix_rot = (td[0][0] + td[1][1]) - 2
        rot_sum += fix_rot
    if n % 2 == 1:
        k = (n - 1) // 2
        tk = mat_pow(TRANSFER_T, k)
        fix_ref = vec_mat((1, 2), tk)[0]
        ref_sum = n * fix_ref
    else:
        k = n // 2
        tk1 = mat_pow(TRANSFER_T, k - 1)
        fix_edge = vec_mat((1, 1), tk1)[0]
        u = vec_mat((1, 2), tk1)
        fix_vert = u[0] * 3 + u[1] * 1
        ref_sum = k * fix_edge + k * fix_vert
    total = rot_sum + ref_sum
    assert total % (2 * n) == 0
    return total // (2 * n)


def motor2a_fan_z2_orbits(n: int) -> int:
    if n == 1:
        return 1
    tn2 = mat_pow(TRANSFER_T, n - 2)
    u = vec_mat((1, 1), tn2)
    fix_id = u[0] * 2 + u[1] * 1
    if n % 2 == 0:
        k = n // 2
        fix_rev = vec_mat((1, 1), mat_pow(TRANSFER_T, k - 1))[0]
    else:
        k = (n - 1) // 2
        w = vec_mat((1, 1), mat_pow(TRANSFER_T, k - 1))
        fix_rev = w[0] * 3 + w[1] * 1
    total = fix_id + fix_rev
    assert total % 2 == 0
    return total // 2


def fib_lucas(m: int) -> Tuple[int, int]:
    if m == 0:
        return 0, 2
    f0, f1 = 0, 1
    for _ in range(m):
        f0, f1 = f1, f0 + f1
    l0, l1 = 2, 1
    for _ in range(m):
        l0, l1 = l1, l0 + l1
    return f0, l0


def euler_phi(m: int) -> int:
    result = m
    p = 2
    x = m
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            result -= result // p
        p += 1
    if x > 1:
        result -= result // x
    return result


def motor2b_wheel_closed(n: int) -> int:
    rot_sum = 0
    for d in range(1, n + 1):
        if n % d == 0:
            _, l2d = fib_lucas(2 * d)
            rot_sum += euler_phi(n // d) * (l2d - 2)
    fn, ln = fib_lucas(n)
    ref_sum = n * ln if (n % 2 == 1) else 3 * n * fn
    total = rot_sum + ref_sum
    assert total % (2 * n) == 0
    return total // (2 * n)


def motor2b_fan_closed(n: int) -> int:
    f2n, _ = fib_lucas(2 * n)
    fn, ln = fib_lucas(n)
    num = f2n + (ln if (n % 2 == 1) else fn)
    assert num % 2 == 0
    return num // 2


class TestSandpileChiralOrbitsReferee(unittest.TestCase):
    def test_motor1_toppling_and_burnside_wheel_small(self) -> None:
        for n in range(3, 11):
            m1, rec = motor1_wheel_dn_orbits(n, verify_toppling=(n <= 6))
            m2a = motor2a_wheel_dn_orbits(n)
            m2b = motor2b_wheel_closed(n)
            _, l2n = fib_lucas(2 * n)
            self.assertEqual(rec, l2n - 2)
            self.assertEqual(m1, m2a)
            self.assertEqual(m2a, m2b)

    def test_motor1_toppling_and_burnside_fan_small(self) -> None:
        for n in range(1, 12):
            m1, rec = motor1_fan_z2_orbits(n, verify_toppling=(n <= 7))
            m2a = motor2a_fan_z2_orbits(n)
            m2b = motor2b_fan_closed(n)
            f2n, _ = fib_lucas(2 * n)
            self.assertEqual(rec, f2n)
            self.assertEqual(m1, m2a)
            self.assertEqual(m2a, m2b)

    def test_candidate_a_20_terms_and_extra(self) -> None:
        calc = [motor2a_wheel_dn_orbits(n) for n in range(3, 25)]
        calc_b = [motor2b_wheel_closed(n) for n in range(3, 25)]
        self.assertEqual(calc, calc_b)
        self.assertEqual(calc[:20], CLAIMED_A_TERMS)
        self.assertEqual((calc[20], calc[21]), EXPECTED_A_EXTRA_23_24)
        self.assertNotEqual(CLAIMED_A_REGISTERED_OFFSET, EXPECTED_A_TRUE_OFFSET)

    def test_candidate_b_20_terms_extra_and_recurrence(self) -> None:
        calc = [motor2a_fan_z2_orbits(n) for n in range(1, 23)]
        calc_b = [motor2b_fan_closed(n) for n in range(1, 23)]
        self.assertEqual(calc, calc_b)
        self.assertEqual(calc[:20], CLAIMED_B_TERMS)
        self.assertEqual((calc[20], calc[21]), EXPECTED_B_EXTRA_21_22)
        self.assertEqual(CLAIMED_B_REGISTERED_OFFSET, 1)
        for idx in range(6, len(calc)):
            rec_val = (
                3 * calc[idx - 1]
                + 2 * calc[idx - 2]
                - 9 * calc[idx - 3]
                + 2 * calc[idx - 4]
                + 3 * calc[idx - 5]
                - calc[idx - 6]
            )
            self.assertEqual(calc[idx], rec_val)

    def test_zero_chr36(self) -> None:
        p = pathlib.Path(__file__)
        if p.exists():
            raw = p.read_bytes()
            self.assertEqual(raw.count(36), 0)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestSandpileChiralOrbitsReferee)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    if not res.wasSuccessful():
        raise SystemExit(1)
    p = pathlib.Path(__file__)
    sha = hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else "in_memory"
    out = {
        "script_sha256": sha,
        "candidate_A": {
            "aday_id": "OEIS-23443-F91B76-1",
            "karar": "DUZELT",
            "terms_n3_22_match": True,
            "extra_n23_24": list(EXPECTED_A_EXTRA_23_24),
            "registered_offset": CLAIMED_A_REGISTERED_OFFSET,
            "required_offset": EXPECTED_A_TRUE_OFFSET,
        },
        "candidate_B": {
            "aday_id": "OEIS-23443-F91B76-2",
            "karar": "ONAY",
            "terms_n1_20_match": True,
            "extra_n21_22": list(EXPECTED_B_EXTRA_21_22),
            "registered_offset": CLAIMED_B_REGISTERED_OFFSET,
        },
    }
    print(json.dumps(out, indent=2))
