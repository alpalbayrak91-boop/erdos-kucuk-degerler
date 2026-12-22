#!/usr/bin/env python3
"""`-O`-safe unittest suite for OM-DEGER-chat-1c759d8bb8 (Erdos Problem 11 OM #85 audit)."""

from __future__ import annotations

import importlib.util
import math
import os
import unittest


def _load_verifier():
    here = os.path.dirname(os.path.abspath(__file__))
    candidates = [
        os.path.join(here, "verify_om_deger_chat_1c759d8bb8.py"),
        os.path.join(here, "..", "tools", "verify_om_deger_chat_1c759d8bb8.py"),
    ]
    for path in candidates:
        if os.path.isfile(path):
            spec = importlib.util.spec_from_file_location("verify_om_deger_chat_1c759d8bb8", path)
            if spec is not None and spec.loader is not None:
                module = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(module)
                return module
    raise FileNotFoundError("verify_om_deger_chat_1c759d8bb8.py not found")


mod = _load_verifier()


class TestOmDegerChat1c759d8bb8(unittest.TestCase):
    def test_01_h3_mod4_parity_and_20k_table(self) -> None:
        limit = 20000
        sq = bytearray(b"\x01") * (limit + 1)
        sq[0] = 0
        for p in mod.primes_upto(math.isqrt(limit)):
            p2 = p * p
            sq[p2 : limit + 1 : p2] = b"\x00" * ((limit - p2) // p2 + 1)

        cells = {(1, 0): [0, 0], (1, 1): [0, 0], (1, 2): [0, 0], (3, 0): [0, 0], (3, 1): [0, 0], (3, 2): [0, 0]}
        for n in range(3, limit + 1, 2):
            c4 = n % 4
            self.assertEqual(sq[n - 1], 1 if (c4 == 3 and sq[(n - 1) // 2] == 1) else 0)
            self.assertNotEqual((n - 2) % 4, 0)
            l = 0
            while (1 << l) < n:
                if l >= 2:
                    self.assertEqual((n - (1 << l)) % 4, c4)
                cat = l if l < 2 else 2
                cells[(c4, cat)][1] += 1
                if sq[n - (1 << l)]:
                    cells[(c4, cat)][0] += 1
                l += 1

        self.assertEqual(
            cells,
            {
                (1, 0): [0, 4999],
                (1, 1): [4054, 4999],
                (1, 2): [46001, 56809],
                (3, 0): [4056, 5000],
                (3, 1): [4049, 5000],
                (3, 2): [46080, 56809],
            },
        )

    def test_02_h1_direct_sieve_262k_and_r_le_5(self) -> None:
        limit = 262143
        sq = bytearray(b"\x01") * (limit + 1)
        sq[0] = 0
        for p in mod.primes_upto(math.isqrt(limit)):
            p2 = p * p
            sq[p2 : limit + 1 : p2] = b"\x00" * ((limit - p2) // p2 + 1)

        s1_200k = 0
        s0_200k = 0
        r0_le5: list[int] = []
        r1_le5: list[int] = []
        min_r1_gt200k = 999
        arg_r1_gt200k = -1
        mu1 = [999] * 18
        mu0 = [999] * 18

        for n in range(3, limit + 1, 2):
            r1 = 0
            l = 1
            while (1 << l) < n:
                if sq[n - (1 << l)]:
                    r1 += 1
                l += 1
            r0 = r1 + sq[n - 1]
            self.assertGreater(r1, 0)
            self.assertGreater(r0, 0)
            k_oct = n.bit_length() - 1
            if 1 <= k_oct <= 17:
                if r1 < mu1[k_oct]:
                    mu1[k_oct] = r1
                if r0 < mu0[k_oct]:
                    mu0[k_oct] = r0
            if n <= 200000:
                s1_200k += r1
                s0_200k += r0
                if r0 <= 5:
                    r0_le5.append(n)
                if r1 <= 5:
                    r1_le5.append(n)
            else:
                if r1 < min_r1_gt200k:
                    min_r1_gt200k = r1
                    arg_r1_gt200k = n

        self.assertEqual((s1_200k, s0_200k), (1271690, 1312217))
        self.assertEqual((min_r1_gt200k, arg_r1_gt200k), (8, 245183))
        self.assertEqual((len(r0_le5), max(r0_le5)), (88, 1933))
        self.assertEqual((len(r1_le5), max(r1_le5)), (117, 2543))
        self.assertEqual(sorted(set(range(49)) - {x % 49 for x in r0_le5}), [14, 18, 20])
        self.assertEqual(sorted(set(range(49)) - {x % 49 for x in r1_le5}), [20])
        self.assertEqual(len({x % 121 for x in r0_le5}), 74)
        self.assertEqual(len({x % 121 for x in r1_le5}), 86)
        self.assertEqual(mu1[1:18], [1, 2, 2, 2, 3, 4, 4, 4, 5, 5, 5, 6, 6, 7, 7, 8, 8])
        self.assertEqual(mu0[1:18], [2, 2, 2, 2, 3, 4, 4, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8])

    def test_03_h1_mobius_mass_totals_to_1e9(self) -> None:
        expected_prefixes = {
            200000: (99999, 1271690, 1312217),
            10**7: (4999999, 86416366, 88442782),
            10**8: (49999999, 999343551, 1019607785),
            10**9: (499999999, 11318086584, 11520728961),
        }
        for x, exp in expected_prefixes.items():
            self.assertEqual(mod.prefix_mass_sums(x), exp)

    def test_04_large_witnesses_b_a0_and_nonmonotonic_dyadic_drop(self) -> None:
        for n in (224681, 245183, 245849, 288829, 335497, 488749, 502573, 957989):
            self.assertEqual(mod.exact_r0_r1(n)[0], 9)

        for n in (1013552831, 1031819231, 1043555389, 1050362741, 1059544327, 2143250257, 6135462533):
            self.assertEqual(mod.exact_r0_r1(n)[1], 14)
        for n in (1043555389, 1050362741, 2143250257, 6135462533):
            self.assertEqual(mod.exact_r0_r1(n)[0], 14)

        self.assertEqual(mod.exact_r0_r1(2143250257), (14, 14))
        self.assertEqual(mod.exact_r0_r1(2177306849), (15, 15))
        self.assertEqual(mod.exact_r0_r1(6135462533), (14, 14))
        self.assertEqual(mod.exact_r0_r1(14931154687), (16, 15))
        self.assertEqual(mod.exact_r0_r1(9258117857)[0], 16)
        self.assertEqual(mod.exact_r0_r1(24126911579), (17, 16))
        self.assertEqual(mod.exact_r0_r1(29104401089), (16, 16))

        b_a0 = [5, 29, 29, 533, 849, 434977, 28819433, 28819433, 129747557, 6915752957, 2569472629649]
        for k, m in enumerate(b_a0):
            for j in range(0, k + 1):
                fac = mod.factor_int_small_or_brent(m - (1 << j))
                self.assertTrue(any(e >= 2 for e in fac.values()))

        self.assertTrue(mod.is_squarefree_upto_1e11(10329791 - 1))
        self.assertEqual(mod.factor_int_small_or_brent(23373845739407 - 1), {2: 1, 17: 1, 449: 1, 1531104791: 1})

    def test_05_h2_orders_p1000_wieferich_and_cantelli(self) -> None:
        odd_p_1000 = [p for p in mod.primes_upto(1000) if p >= 3]
        self.assertEqual(len(odd_p_1000), 167)
        prod_1000 = 1.0
        es = {}
        sum_rec_1000 = 0.0
        for p in odd_p_1000:
            p2 = p * p
            self.assertNotEqual(pow(2, p - 1, p2), 1)
            ord_p = mod.multiplicative_order_mod(2, p)
            ord_p2 = mod.multiplicative_order_mod(2, p2)
            self.assertEqual(ord_p2, p * ord_p)
            prod_1000 *= 1.0 - 1.0 / p2
            es[p] = ord_p2
            sum_rec_1000 += 1.0 / ord_p2

        self.assertAlmostEqual(prod_1000, 0.810672409742, places=12)
        self.assertAlmostEqual(sum_rec_1000, 0.316719955819, places=11)

        for p, exp_ord, exp_d1000 in (
            (1093, 364, {0: 1194285, 2: 92, 3: 272}),
            (3511, 1755, {0: 12326121, 1: 1000}),
        ):
            self.assertEqual(pow(2, p - 1, p * p), 1)
            self.assertEqual(mod.multiplicative_order_mod(2, p * p), exp_ord)
            self.assertEqual(mod.blocked_distribution(p * p, exp_ord, 1000), exp_d1000)

    def test_06_order_110_and_positive_bidiagonal_markov(self) -> None:
        first_sq: dict[int, int] = {}
        for d in range(1, 111):
            val = (1 << d) - 1
            fac = mod.factor_int_small_or_brent(val)
            prod_chk = 1
            for p, e in fac.items():
                prod_chk *= p**e
                if e >= 2 and p not in first_sq:
                    first_sq[p] = d
            self.assertEqual(prod_chk, val)
        self.assertEqual(first_sq, {3: 6, 5: 20, 7: 21, 11: 110})

        lo25, hi25 = mod.uncond_unrep_density_interval(list(range(1, 26)), False, m_cutoff=320000)
        losw, hisw = mod.uncond_unrep_density_interval(list(range(1, 25)) + [27], False, m_cutoff=320000)
        self.assertLess(hisw, lo25)
        lo33, hi33 = mod.uncond_unrep_density_interval(list(range(1, 34)), False, m_cutoff=320000)
        self.assertTrue(5.43e-49 <= lo33 <= hi33 <= 5.49e-49)


if __name__ == "__main__":
    unittest.main()
