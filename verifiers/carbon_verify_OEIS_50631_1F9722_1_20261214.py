#!/usr/bin/env python3
"""Independent Carbon (COI=0) Verification for OEIS-50631-1F9722-1 (IS-BLG-92A807BE).

Package: KOMUTAN-DALGA-20261214-14-faruki985310
Verifier: faruki985310@gmail.com (COI=0 relative to veira8897 and mulayimabi98)
Date: 2026-12-14

Sequence definition:
  a(n) = minimum number of edge-disjoint copies of K_3^3 (single 3-edges) and
         K_4^3 (complete 3-uniform hypergraphs on 4 vertices, 4 triples each)
         needed to partition K_n^3
       = C(n, 3) - 3 * D(n, 4, 3) = C(n, 3) - 3 * A001843(n)

Hygiene invariants:
  - Zero ast.Assert statements (python3 -O safe).
  - Zero chr(36) characters (USD only).
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import math
import pathlib
import unittest
from typing import List, Tuple

CLAIMED_16_TERMS: List[int] = [
    0, 0, 1, 1, 7, 11, 14, 14, 30, 30, 60, 67, 91, 91, 140, 140
]

RECURRENCE_ORDER_21: List[int] = [
    1, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 1, -1
]


def bao_ji_D_n_4_3(n: int) -> int:
    """Bao & Ji (2015, Theorem 1.2) exact packing number D(n, 4, 3) = A001843(n)."""
    if n < 4:
        return 0
    inner = ((n - 1) * ((n - 2) // 2)) // 3
    if n % 6 == 0:
        inner -= 1
    return (n * inner) // 4


def a_bao_ji(n: int) -> int:
    """Exact edge-partition number a(n) = C(n, 3) - 3 * D(n, 4, 3)."""
    return math.comb(n, 3) - 3 * bao_ji_D_n_4_3(n)


def a_quasipoly_mod12(n: int) -> int:
    """Exact mod-12 quasi-polynomial valid for ALL n >= 1 (no n < 4 special case)."""
    r = n % 12
    if r in (0, 6):
        num = n * (n * n - 3 * n + 26)
    elif r in (1, 3, 7, 9):
        num = n * (n - 1) * (n + 1)
    elif r in (2, 4, 8, 10):
        num = n * (n - 1) * (n - 2)
    elif r == 5:
        num = (n + 2) * (n * n - 2 * n + 9)
    else:
        num = n * n * n + 5 * n + 54
    if num % 24 != 0:
        raise RuntimeError(f"Non-exact division by 24 at n={n}: num={num}")
    return num // 24


def exact_packing_bnb(n: int, k: int, t: int) -> int:
    """Pure-Python exact branch-and-bound for packing number D(n, k, t)."""
    if n < k:
        return 0
    t_sets = list(itertools.combinations(range(n), t))
    t_idx = {ts: i for i, ts in enumerate(t_sets)}
    k_masks: List[int] = []
    for ks in itertools.combinations(range(n), k):
        mask = 0
        for ts in itertools.combinations(ks, t):
            mask |= 1 << t_idx[ts]
        k_masks.append(mask)
    num_blocks = len(k_masks)
    t_per_k = math.comb(k, t)
    total_t = len(t_sets)
    best = 0

    def dfs(idx: int, used_mask: int, count: int) -> None:
        nonlocal best
        if count > best:
            best = count
        rem_t = total_t - used_mask.bit_count()
        if count + rem_t // t_per_k <= best:
            return
        if idx >= num_blocks:
            return
        for j in range(idx, num_blocks):
            if count + (num_blocks - j) <= best:
                break
            m = k_masks[j]
            if (used_mask & m) == 0:
                dfs(j + 1, used_mask | m, count + 1)

    dfs(0, 0, 0)
    return best


def ag32_sqs8_blocks() -> List[Tuple[int, int, int, int]]:
    """Construct all 14 affine planes in F_2^3 = AG(3, 2) = SQS(8)."""
    planes: List[Tuple[int, int, int, int]] = []
    for a in range(1, 8):
        for b in (0, 1):
            pts = tuple(
                v for v in range(8) if ((v & a).bit_count() % 2) == b
            )
            if len(pts) != 4:
                raise RuntimeError(f"Invalid plane size for a={a}, b={b}: {pts}")
            planes.append((pts[0], pts[1], pts[2], pts[3]))
    return sorted(planes)


def verify_witness_packing(n: int, blocks: List[Tuple[int, int, int, int]]) -> Tuple[int, int]:
    """Return (covered_triples, total_triples); raise RuntimeError on any duplicate triple."""
    seen = set()
    for blk in blocks:
        if len(set(blk)) != 4 or any(v < 0 or v >= n for v in blk):
            raise RuntimeError(f"Invalid block {blk} for n={n}")
        for tri in itertools.combinations(sorted(blk), 3):
            if tri in seen:
                raise RuntimeError(f"Duplicate triple {tri} in witness for n={n}")
            seen.add(tri)
    return len(seen), math.comb(n, 3)


class TestCarbonVerifyOEIS50631(unittest.TestCase):
    def test_01_hygiene_zero_assert_zero_chr36(self) -> None:
        src = pathlib.Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)
        assert_cnt = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
        self.assertEqual(assert_cnt, 0)
        self.assertEqual(src.count(chr(36)), 0)

    def test_02_exact_small_n_1_to_6(self) -> None:
        got = [math.comb(n, 3) - 3 * exact_packing_bnb(n, 4, 3) for n in range(1, 7)]
        self.assertEqual(got, CLAIMED_16_TERMS[:6])

    def test_03_exact_n7_johnson_and_n8_sqs8(self) -> None:
        d632 = exact_packing_bnb(6, 3, 2)
        self.assertEqual(d632, 4)
        johnson_ub_7 = (7 * d632) // 4
        self.assertEqual(johnson_ub_7, 7)

        sqs8 = ag32_sqs8_blocks()
        self.assertEqual(len(sqs8), 14)
        cov8, tot8 = verify_witness_packing(8, sqs8)
        self.assertEqual((cov8, tot8), (56, 56))
        self.assertEqual(tot8 - 3 * len(sqs8), 14)

        n7_blocks = [b for b in sqs8 if 7 not in b]
        self.assertEqual(len(n7_blocks), 7)
        cov7, tot7 = verify_witness_packing(7, n7_blocks)
        self.assertEqual((cov7, tot7), (28, 35))
        self.assertEqual(tot7 - 3 * len(n7_blocks), 14)

    def test_04_bao_ji_vs_mod12_quasipoly_1_to_1000(self) -> None:
        seq16 = [a_bao_ji(n) for n in range(1, 17)]
        self.assertEqual(seq16, CLAIMED_16_TERMS)
        for n in range(1, 1001):
            self.assertEqual(a_bao_ji(n), a_quasipoly_mod12(n))

    def test_05_mod6_pair_identity_and_order21_recurrence(self) -> None:
        vals = [0] + [a_bao_ji(n) for n in range(1, 1001)]
        for n in range(2, 1001):
            if n % 6 in (2, 4):
                self.assertEqual(vals[n - 1], vals[n])
                self.assertEqual(4 * vals[n], math.comb(n, 3))
        for n in range(22, 1001):
            rhs = sum(RECURRENCE_ORDER_21[i] * vals[n - 1 - i] for i in range(21))
            self.assertEqual(vals[n], rhs)


if __name__ == "__main__":
    src_bytes = pathlib.Path(__file__).read_bytes()
    print("FILE_SHA256:", hashlib.sha256(src_bytes).hexdigest())
    print("CLAIMED_16:", [a_bao_ji(n) for n in range(1, 17)])
    print("EXTENDED_30:", [a_bao_ji(n) for n in range(1, 31)])
    unittest.main(verbosity=2)
