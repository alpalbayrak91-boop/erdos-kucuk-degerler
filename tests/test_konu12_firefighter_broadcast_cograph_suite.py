# SPDX-License-Identifier: MIT
"""Unit tests for tools/konu12_firefighter_broadcast_cograph_suite.py (0 ASCII-36, 0 ast.Assert)."""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from tools.konu12_firefighter_broadcast_cograph_suite import (
    HTIGHT_RECURRENCE_18,
    broadcast_gb2_closed_formula,
    compute_cograph_lightsout_series,
    compute_fib_lucas_nullities,
    compute_htight_spine_dp,
    generate_unlabeled_trees,
    is_handshaking_tight_caterpillar,
    run_self_verification,
    solve_broadcast_domination_tree,
    solve_firefighter_tree,
)


class TestKonu12FirefighterBroadcastCographSuite(unittest.TestCase):
    def test_handshaking_tight_dp_and_recurrence_n40(self) -> None:
        ht = compute_htight_spine_dp(40)
        self.assertEqual(
            ht[:16],
            [1, 1, 1, 2, 3, 6, 9, 17, 26, 46, 74, 131, 221, 392, 675, 1192],
        )
        for idx in range(18, 40):
            pred = sum(HTIGHT_RECURRENCE_18[j] * ht[idx - j - 1] for j in range(18))
            self.assertEqual(pred, ht[idx])

    def test_exact_tree_census_firefighter_and_broadcast_n13(self) -> None:
        lmax, gfb, ht, non_rad, gb2 = [], [], [], [], []
        for n in range(1, 14):
            trees = generate_unlabeled_trees(n)
            mx_b = gf = hc = nr = c2 = 0
            for _, ed in trees:
                b_tot, fl = solve_firefighter_tree(n, ed)
                tight = (n == 1) or (b_tot == 2 * n - 2)
                self.assertEqual(tight, is_handshaking_tight_caterpillar(n, ed))
                if tight:
                    hc += 1
                if b_tot > mx_b:
                    mx_b = b_tot
                if fl:
                    gf += 1
                gb, rd = solve_broadcast_domination_tree(n, ed)
                if gb < rd:
                    nr += 1
                if gb == 2:
                    c2 += 1
            lmax.append(mx_b)
            gfb.append(gf)
            ht.append(hc)
            non_rad.append(nr)
            if n >= 4:
                gb2.append(c2)
        self.assertEqual(lmax, [1, 2, 4, 6, 8, 10, 13, 15, 18, 21, 23, 26, 29])
        self.assertEqual(gfb, [0, 0, 0, 0, 0, 0, 0, 2, 6, 23, 67, 203, 561])
        self.assertEqual(ht, [1, 1, 1, 2, 3, 6, 9, 17, 26, 46, 74, 131, 221])
        self.assertEqual(non_rad, [0, 0, 0, 0, 0, 1, 1, 3, 6, 16, 34, 84, 199])
        self.assertEqual(gb2, [1, 2, 5, 8, 13, 19, 28, 39, 54, 74])
        self.assertEqual(gb2, broadcast_gb2_closed_formula(13))

    def test_cograph_lightsout_fourier_euler_n26(self) -> None:
        cog = compute_cograph_lightsout_series(26)
        self.assertEqual(
            cog["total_cographs"][:10],
            [1, 2, 4, 10, 24, 66, 180, 522, 1532, 4624],
        )
        self.assertEqual(
            cog["all_nu0"][18:26],
            [669440, 1246487, 3975757, 7462958, 23959172, 45275451, 146142349, 277706667],
        )
        self.assertEqual(
            cog["con_nu0"][18:26],
            [396263, 352808, 2353002, 2115011, 14177696, 12847321, 86465612, 78881199],
        )

    def test_fib_lucas_cubes_and_self_check(self) -> None:
        fl = compute_fib_lucas_nullities(13, 17)
        self.assertEqual(fl["fib_closed"], [1, 0, 1, 0, 2, 1, 3, 3, 7, 4, 8, 6, 17])
        self.assertEqual(fl["luc_closed"], [0, 0, 1, 0, 1, 4, 2, 2, 7, 4, 5, 18, 8])
        self.assertEqual(
            fl["fib_open"],
            [0, 1, 1, 2, 1, 3, 2, 5, 5, 8, 7, 15, 20, 27, 45, 70, 99],
        )
        self.assertEqual(
            fl["luc_open"],
            [1, 1, 2, 3, 1, 4, 1, 9, 8, 15, 3, 28, 5, 43, 42, 69, 17],
        )
        summary = run_self_verification()
        self.assertEqual(len(summary["htight_30"]), 30)


if __name__ == "__main__":
    unittest.main()
