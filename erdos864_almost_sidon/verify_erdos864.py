#!/usr/bin/env python3
"""Independent verifier for Erdős Problem #864 (Almost-Sidon sets), difference analogue,
specification variants, naive reflection counterexamples, and large-N constructions.
"""

from collections import Counter
import math
import sys


def check_sum(A, strict=False, max_mult=None):
    A = sorted(A)
    cnt = Counter()
    n = len(A)
    for i in range(n):
        start = i + 1 if strict else i
        for j in range(start, n):
            cnt[A[i] + A[j]] += 1
    rep = sorted((s, c) for s, c in cnt.items() if c >= 2)
    if len(rep) > 1:
        return False, rep
    if max_mult is not None and any(c > max_mult for _, c in rep):
        return False, rep
    return True, rep


def check_diff(A):
    A = sorted(A)
    cnt = Counter()
    n = len(A)
    for i in range(n):
        for j in range(i + 1, n):
            cnt[A[j] - A[i]] += 1
    rep = sorted((d, c) for d, c in cnt.items() if c >= 2)
    return len(rep) <= 1, rep


G_LE_WITNESSES = {
    1: [1],
    2: [1, 2],
    3: [1, 2, 3],
    4: [1, 2, 4, 5],
    5: [1, 2, 4, 6, 7],
    6: [1, 2, 4, 8, 10, 11],
    7: [1, 2, 4, 8, 12, 14, 15],
    8: [1, 2, 4, 8, 13, 17, 19, 20],
    9: [1, 2, 4, 8, 13, 18, 22, 24, 25],
    10: [1, 2, 4, 9, 13, 19, 23, 28, 30, 31],
    11: [1, 3, 4, 9, 13, 20, 27, 31, 36, 37, 39],
    12: [1, 2, 4, 9, 15, 19, 31, 35, 41, 46, 48, 49],
    13: [1, 2, 4, 13, 20, 26, 30, 34, 40, 47, 56, 58, 59],
    14: [1, 2, 8, 10, 13, 23, 27, 43, 47, 57, 60, 62, 68, 69],
}

G_DIFF_WITNESSES = {
    1: [1],
    2: [1, 2],
    3: [1, 2, 3],
    4: [1, 2, 3, 6],
    5: [1, 2, 3, 7, 10],
    6: [1, 2, 3, 7, 14, 17],
    7: [1, 2, 3, 12, 16, 19, 24],
    8: [1, 3, 4, 11, 17, 23, 28, 32],
    9: [1, 2, 3, 12, 18, 31, 36, 39, 43],
    10: [1, 3, 5, 10, 25, 26, 38, 44, 52, 55],
    11: [1, 3, 10, 14, 20, 32, 46, 47, 62, 67, 70],
}

G_LT_WITNESSES = {
    1: [1], 2: [1, 2], 3: [1, 2, 3], 4: [1, 2, 3, 4], 5: [1, 2, 3, 4, 7],
    6: [1, 2, 4, 6, 8, 9], 7: [1, 2, 5, 7, 9, 12, 13], 8: [1, 2, 5, 7, 12, 14, 17, 18],
    9: [1, 2, 4, 7, 11, 15, 19, 24, 25], 10: [1, 2, 4, 8, 13, 18, 23, 27, 29, 30],
}

G_M2_WITNESSES = {
    1: [1], 2: [1, 2], 3: [1, 2, 3], 4: [1, 2, 4, 5], 5: [1, 2, 4, 8, 9],
    6: [1, 2, 5, 6, 12, 14], 7: [1, 2, 4, 10, 17, 21, 22], 8: [1, 2, 8, 12, 21, 24, 26, 29],
    9: [1, 2, 4, 11, 22, 27, 35, 39, 41], 10: [1, 2, 5, 13, 19, 29, 42, 44, 49, 51],
}

SA_WITNESSES = {
    50: [1, 4, 5, 15, 21, 23, 28, 30, 36, 46, 47, 50],
    100: [4, 7, 11, 12, 25, 35, 41, 50, 52, 61, 67, 77, 90, 91, 95, 98],
    200: [1, 5, 10, 11, 13, 30, 43, 54, 69, 91, 109, 131, 146, 157, 170, 187, 189, 190, 195, 199],
}

EXPECTED_C_LE_1_15 = [2, 4, 8, 15, 27, 50, 89, 150, 244, 394, 631, 999, 1539, 2335, 3469]
EXPECTED_C_DIFF_1_15 = [2, 4, 8, 15, 26, 46, 80, 133, 210, 324, 494, 751, 1120, 1656, 2408]


def main():
    for k, w in G_LE_WITNESSES.items():
        ok, rep = check_sum(w, strict=False)
        if not (ok and len(w) == k and w[0] == 1):
            raise SystemExit(f'FAIL g_le k={k}: {w} {rep}')
        if [w[-1] + 1 - x for x in reversed(w)] != w:
            raise SystemExit(f'FAIL palindromic k={k}')
        if k >= 3 and rep != [(w[-1] + 1, (k + 1) // 2)]:
            raise SystemExit(f'FAIL rep k={k}: {rep}')

    for k, w in G_DIFF_WITNESSES.items():
        ok, rep = check_diff(w)
        if not (ok and len(w) == k and w[0] == 1):
            raise SystemExit(f'FAIL g_diff k={k}: {w} {rep}')

    for k, w in G_LT_WITNESSES.items():
        ok, rep = check_sum(w, strict=True)
        if not (ok and len(w) == k and w[0] == 1):
            raise SystemExit(f'FAIL g_lt k={k}: {w} {rep}')

    for k, w in G_M2_WITNESSES.items():
        ok, rep = check_sum(w, strict=False, max_mult=2)
        if not (ok and len(w) == k and w[0] == 1):
            raise SystemExit(f'FAIL g_m2 k={k}: {w} {rep}')

    ok_ce1, rep_ce1 = check_sum([1, 3, 5, 7], strict=False)
    if ok_ce1 or len(rep_ce1) != 3:
        raise SystemExit(f'FAIL ce1: {rep_ce1}')
    ok_ce2, rep_ce2 = check_sum([1, 3, 4, 6, 7, 9], strict=True)
    if ok_ce2 or len(rep_ce2) != 3:
        raise SystemExit(f'FAIL ce2: {rep_ce2}')

    c_le, c_diff = [], []
    for N in range(1, 16):
        cs = cd = 0
        for mask in range(1 << N):
            A = [i + 1 for i in range(N) if (mask >> i) & 1]
            if check_sum(A, strict=False)[0]:
                cs += 1
            if check_diff(A)[0]:
                cd += 1
        c_le.append(cs)
        c_diff.append(cd)
    if c_le != EXPECTED_C_LE_1_15:
        raise SystemExit(f'FAIL c_le: {c_le}')
    if c_diff != EXPECTED_C_DIFF_1_15:
        raise SystemExit(f'FAIL c_diff: {c_diff}')

    for N, A in SA_WITNESSES.items():
        ok, rep = check_sum(A, strict=False)
        if not (ok and min(A) >= 1 and max(A) <= N):
            raise SystemExit(f'FAIL SA N={N}: {rep}')

    print('OK: all Erdős #864 witnesses, counterexamples, and brute-force N=1..15 checks passed.')
    return 0


if __name__ == '__main__':
    sys.exit(main())
