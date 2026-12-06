import os
import sys
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..")))

from tools.carbon_coi0_htight_and_oeis8_verifier import (
    BEZOUT_SCALE,
    BEZOUT_U17,
    BEZOUT_V16,
    HTIGHT_FACTORS,
    HTIGHT_P18,
    HTIGHT_Q18,
    HTIGHT_RECURRENCE_18,
    broadcast_dom_ball_cover,
    broadcast_dom_tree_dp,
    broadcast_gb2_closed_form,
    build_rooted_trees_up_to,
    cograph_brute_cotree,
    cograph_involution_euler_dp,
    fib_cube_nullity_direct,
    fib_cube_nullity_schur,
    firefighter_burned_exact_game,
    htight_burnside_word_dp,
    htight_series_from_gf,
    is_htight_caterpillar_struct,
    iter_unlabeled_trees,
    lucas_cube_nullity_direct,
    lucas_cube_nullity_schur,
    poly_add_int,
    poly_mul_int,
)


class TestCarbonCoi0HtightAndOeis8Verifier(unittest.TestCase):
    def test_htight_rational_gf_and_bezout_minimality(self) -> None:
        prod = [1]
        for fac in HTIGHT_FACTORS:
            prod = poly_mul_int(prod, fac)
        self.assertEqual(prod, HTIGHT_Q18)

        bez = poly_add_int(
            poly_mul_int(BEZOUT_U17, HTIGHT_P18[1:]),
            poly_mul_int(BEZOUT_V16, HTIGHT_Q18),
        )
        self.assertEqual(bez, [BEZOUT_SCALE])

        gf50 = htight_series_from_gf(50)
        dfa50 = htight_burnside_word_dp(50)
        self.assertEqual(gf50, dfa50)
        self.assertEqual(
            gf50[:30],
            [
                1, 1, 1, 2, 3, 6, 9, 17, 26, 46, 74, 131, 221, 392, 675,
                1192, 2067, 3636, 6332, 11125, 19438, 34141, 59771, 104950,
                183924, 322860, 566126, 993635, 1742907, 3058865,
            ],
        )
        for idx_n in range(18, 50):
            expected = sum(HTIGHT_RECURRENCE_18[k] * gf50[idx_n - 1 - k] for k in range(18))
            self.assertEqual(gf50[idx_n], expected)

    def test_firefighter_and_broadcast_dual_engines_on_trees(self) -> None:
        pool, by_sz = build_rooted_trees_up_to(7)
        ht_vals, nr_vals, gb2_vals = [], [], []
        for n in range(1, 14):
            htc = nrc = g2c = 0
            for nei in iter_unlabeled_trees(n, pool, by_sz):
                s_ok = is_htight_caterpillar_struct(nei)
                if n <= 11:
                    btot = sum(firefighter_burned_exact_game(nei, r) for r in range(n))
                    self.assertEqual(btot == (1 if n == 1 else 2 * n - 2), s_ok)
                if s_ok:
                    htc += 1
                gb_b, rad = broadcast_dom_ball_cover(nei)
                gb_d = broadcast_dom_tree_dp(nei)
                self.assertEqual(gb_b, gb_d)
                if n >= 2 and gb_b < rad:
                    nrc += 1
                if n >= 4 and gb_b == 2:
                    g2c += 1
            ht_vals.append(htc)
            nr_vals.append(nrc)
            if n >= 4:
                gb2_vals.append(g2c)
        self.assertEqual(ht_vals, [1, 1, 1, 2, 3, 6, 9, 17, 26, 46, 74, 131, 221])
        self.assertEqual(nr_vals, [0, 0, 0, 0, 0, 1, 1, 3, 6, 16, 34, 84, 199])
        self.assertEqual(gb2_vals, broadcast_gb2_closed_form(13))

    def test_cograph_cotree_vs_involution_dp(self) -> None:
        b_all0, b_con0, b_as2, b_cs2 = cograph_brute_cotree(9)
        all0, con0, as2, cs2 = cograph_involution_euler_dp(26)
        self.assertEqual(all0[:9], b_all0)
        self.assertEqual(con0[:9], b_con0)
        self.assertEqual(as2[:9], b_as2)
        self.assertEqual(cs2[:9], b_cs2)
        self.assertEqual(
            all0[:18],
            [1, 1, 2, 3, 7, 11, 29, 48, 136, 231, 683, 1199, 3638, 6511, 20131, 36642, 114777, 211566],
        )
        self.assertEqual(
            con0[:18],
            [1, 0, 1, 1, 4, 3, 17, 14, 80, 64, 404, 339, 2153, 1829, 11917, 10341, 67948, 59761],
        )
        self.assertEqual(
            as2[:18],
            [
                1, 3, 8, 27, 83, 301, 1049, 3956, 14886, 58133, 228593, 917929,
                3713906, 15213557, 62776607, 261149606, 1092907561, 4601021422,
            ],
        )
        self.assertEqual(
            cs2[:22],
            [
                1, 2, 5, 15, 46, 159, 561, 2090, 7864, 30690, 120700, 484387,
                1960191, 8028919, 33129095, 137816697, 576747422, 2428007429,
                10271293409, 43649982280, 186237388352, 797516574509,
            ],
        )

    def test_fib_and_lucas_cube_direct_vs_schur(self) -> None:
        fib18 = [fib_cube_nullity_schur(n) for n in range(1, 19)]
        luc18 = [lucas_cube_nullity_schur(n) for n in range(1, 19)]
        for n in range(1, 11):
            self.assertEqual(fib18[n - 1], fib_cube_nullity_direct(n))
            self.assertEqual(luc18[n - 1], lucas_cube_nullity_direct(n))
        self.assertEqual(fib18, [1, 0, 1, 0, 2, 1, 3, 3, 7, 4, 8, 6, 17, 8, 27, 24, 40, 43])
        self.assertEqual(luc18, [0, 0, 1, 0, 1, 4, 2, 2, 7, 4, 5, 18, 8, 14, 37, 28, 33, 106])


if __name__ == "__main__":
    unittest.main()
