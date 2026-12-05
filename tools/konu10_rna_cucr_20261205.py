#!/usr/bin/env python3
"""KONU-10-DISIPLINLERARASI-BILIM: RNA Unweighted Nussinov Rigidity vs H-Bond (2,3) CUCR.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
"""

import itertools
import unittest

W_HBOND = (
    (0, 2, 0, 0),
    (2, 0, 0, 0),
    (0, 0, 0, 3),
    (0, 0, 3, 0),
)
W_UNWEIGHTED = (
    (0, 1, 0, 0),
    (1, 0, 0, 0),
    (0, 0, 0, 1),
    (0, 0, 1, 0),
)
NAMES = 'AUGC'
IDX = {c: i for i, c in enumerate(NAMES)}


def nussinov_val_cnt(seq, W, theta=3):
    n = len(seq)
    dp_v = [0] * (n * n)
    dp_c = [1] * (n * n)
    for length in range(theta + 2, n + 1):
        for i in range(n - length + 1):
            j = i + length - 1
            idx = i * n + j
            bv = dp_v[idx - 1]
            bc = dp_c[idx - 1]
            wj = W[seq[j]]
            in_base = j - 1
            i_row = i * n
            for k in range(i, j - theta):
                w = wj[seq[k]]
                if w:
                    if k > i:
                        lv = dp_v[i_row + k - 1]
                        lc = dp_c[i_row + k - 1]
                    else:
                        lv = 0
                        lc = 1
                    if k + 1 <= in_base:
                        iv = dp_v[(k + 1) * n + in_base]
                        ic = dp_c[(k + 1) * n + in_base]
                    else:
                        iv = 0
                        ic = 1
                    cv = lv + iv + w
                    if cv > bv:
                        bv = cv
                        bc = lc * ic
                    elif cv == bv:
                        bc += lc * ic
            dp_v[idx] = bv
            dp_c[idx] = bc
    return dp_v, dp_c


def extend_one(seq, n, dp_v, dp_c, c, W, theta=3):
    col_v = [0] * (n + 1)
    col_c = [1] * (n + 1)
    wc = W[c]
    for i in range(n - theta - 1, -1, -1):
        bv = dp_v[i * n + (n - 1)]
        bc = dp_c[i * n + (n - 1)]
        i_row = i * n
        for k in range(i, n - theta):
            w = wc[seq[k]]
            if w:
                lv = dp_v[i_row + k - 1] if k > i else 0
                lc = dp_c[i_row + k - 1] if k > i else 1
                iv = dp_v[(k + 1) * n + (n - 1)] if k + 1 <= n - 1 else 0
                ic = dp_c[(k + 1) * n + (n - 1)] if k + 1 <= n - 1 else 1
                cv = lv + iv + w
                if cv > bv:
                    bv = cv
                    bc = lc * ic
                elif cv == bv:
                    bc += lc * ic
        col_v[i] = bv
        col_c[i] = bc
    return col_v, col_c


def traceback_unique(seq, dp_v, W, theta=3):
    n = len(seq)
    pairs = set()

    def rec(i, j):
        if j - i <= theta:
            return
        if dp_v[i * n + j] == dp_v[i * n + j - 1]:
            rec(i, j - 1)
            return
        wj = W[seq[j]]
        for k in range(i, j - theta):
            w = wj[seq[k]]
            if w:
                lv = dp_v[i * n + k - 1] if k > i else 0
                iv = dp_v[(k + 1) * n + j - 1] if k + 1 <= j - 1 else 0
                if lv + iv + w == dp_v[i * n + j]:
                    pairs.add((k, j))
                    if k > i:
                        rec(i, k - 1)
                    if k + 1 <= j - 1:
                        rec(k + 1, j - 1)
                    return

    rec(0, n - 1)
    return pairs


def traceback_extended(seq, n, dp_v, col_v, c, W, theta=3):
    if col_v[0] == dp_v[n - 1]:
        return traceback_unique(seq, dp_v, W, theta)
    wc = W[c]
    for k in range(0, n - theta):
        w = wc[seq[k]]
        if w:
            lv = dp_v[k - 1] if k > 0 else 0
            iv = dp_v[(k + 1) * n + n - 1] if k + 1 <= n - 1 else 0
            if lv + iv + w == col_v[0]:
                pairs = {(k, n)}

                def rec(i, j):
                    if j - i <= theta:
                        return
                    if dp_v[i * n + j] == dp_v[i * n + j - 1]:
                        rec(i, j - 1)
                        return
                    wj = W[seq[j]]
                    for kk in range(i, j - theta):
                        ww = wj[seq[kk]]
                        if ww:
                            llv = dp_v[i * n + kk - 1] if kk > i else 0
                            iiv = dp_v[(kk + 1) * n + j - 1] if kk + 1 <= j - 1 else 0
                            if llv + iiv + ww == dp_v[i * n + j]:
                                pairs.add((kk, j))
                                if kk > i:
                                    rec(i, kk - 1)
                                if kk + 1 <= j - 1:
                                    rec(kk + 1, j - 1)
                                return

                if k > 0:
                    rec(0, k - 1)
                if k + 1 <= n - 1:
                    rec(k + 1, n - 1)
                return pairs
    raise RuntimeError('unreachable')


def gen_canonical(n):
    def rec(pos, seen_au, seen_gc, cur):
        if pos == n:
            if seen_au and seen_gc:
                yield tuple(cur)
            return
        if not seen_au:
            cur.append(0)
            yield from rec(pos + 1, True, seen_gc, cur)
            cur.pop()
        else:
            cur.append(0)
            yield from rec(pos + 1, True, seen_gc, cur)
            cur.pop()
            cur.append(1)
            yield from rec(pos + 1, True, seen_gc, cur)
            cur.pop()
        if not seen_gc:
            cur.append(2)
            yield from rec(pos + 1, seen_au, True, cur)
            cur.pop()
        else:
            cur.append(2)
            yield from rec(pos + 1, seen_au, True, cur)
            cur.pop()
            cur.append(3)
            yield from rec(pos + 1, seen_au, True, cur)
            cur.pop()

    yield from rec(0, False, False, [])


def count_switches_bruteforce(n, W, theta=3):
    partial = 0
    cucr = 0
    for seq in itertools.product(range(4), repeat=n):
        dv, dc = nussinov_val_cnt(seq, W, theta)
        v1 = dv[n - 1]
        if v1 == 0 or dc[n - 1] != 1:
            continue
        s1 = None
        for c in range(4):
            cv, cc = extend_one(seq, n, dv, dc, c, W, theta)
            if cc[0] != 1 or cv[0] == v1:
                continue
            if s1 is None:
                s1 = traceback_unique(seq, dv, W, theta)
            s2 = traceback_extended(seq, n, dv, cv, c, W, theta)
            if not s1.issubset(s2):
                partial += 1
                if s1.isdisjoint(s2):
                    cucr += 1
    return partial, cucr


def count_switches_klein4(n, W, theta=3):
    partial_orb = 0
    cucr_orb = 0
    for seq in gen_canonical(n):
        dv, dc = nussinov_val_cnt(seq, W, theta)
        v1 = dv[n - 1]
        if v1 == 0 or dc[n - 1] != 1:
            continue
        s1 = None
        for c in range(4):
            cv, cc = extend_one(seq, n, dv, dc, c, W, theta)
            if cc[0] != 1 or cv[0] == v1:
                continue
            if s1 is None:
                s1 = traceback_unique(seq, dv, W, theta)
            s2 = traceback_extended(seq, n, dv, cv, c, W, theta)
            if not s1.issubset(s2):
                partial_orb += 1
                if s1.isdisjoint(s2):
                    cucr_orb += 1
    return 4 * partial_orb, 4 * cucr_orb


def build_odd_cucr_family(k):
    assert k >= 1 and k % 2 == 1
    m = (k - 1) // 2
    return 'AG' * (m + 1) + 'AA' + 'UC' * m + 'U', 'C'


class TestKonu10RnaCucr(unittest.TestCase):
    def test_unweighted_zero_switches_n5_to_n7(self):
        for n in (5, 6, 7):
            p, c = count_switches_bruteforce(n, W_UNWEIGHTED, 3)
            self.assertEqual((p, c), (0, 0))

    def test_bruteforce_vs_klein4_parity_n5_to_n7(self):
        expected = {5: (64, 64), 6: (608, 608), 7: (2596, 2596)}
        for n, exp in expected.items():
            self.assertEqual(count_switches_bruteforce(n, W_HBOND, 3), exp)
            self.assertEqual(count_switches_klein4(n, W_HBOND, 3), exp)

    def test_klein4_n8_n9(self):
        self.assertEqual(count_switches_klein4(8, W_HBOND, 3), (8696, 8360))
        self.assertEqual(count_switches_klein4(9, W_HBOND, 3), (31540, 29332))

    def test_odd_k_unbounded_cucr_family(self):
        for k in (1, 3, 5, 7, 9):
            w_str, c_char = build_odd_cucr_family(k)
            seq = tuple(IDX[x] for x in w_str)
            c = IDX[c_char]
            dv1, dc1 = nussinov_val_cnt(seq, W_HBOND, 3)
            dv2, dc2 = nussinov_val_cnt(seq + (c,), W_HBOND, 3)
            self.assertEqual(dc1[len(seq) - 1], 1)
            self.assertEqual(dc2[len(seq)], 1)
            self.assertEqual(dv1[len(seq) - 1], (5 * k - 1) // 2)
            self.assertEqual(dv2[len(seq)], (5 * k + 1) // 2)
            s1 = traceback_unique(seq, dv1, W_HBOND, 3)
            s2 = traceback_unique(seq + (c,), dv2, W_HBOND, 3)
            self.assertEqual(len(s1), k)
            self.assertEqual(len(s2), k)
            self.assertTrue(s1.isdisjoint(s2))


if __name__ == '__main__':
    unittest.main(verbosity=2)
