# SPDX-License-Identifier: MIT
import unittest
from tools.erdos554_bondy_erdos_lower_bound_check import (
    bondy_erdos_color,
    verify_grid,
)


class TestErdos554BondyErdosLowerBound(unittest.TestCase):
    def test_small_grid_passes_all_invariants(self) -> None:
        cases = [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)]
        rows = verify_grid(cases)
        self.assertEqual(len(rows), len(cases))
        for row in rows:
            self.assertEqual(row["status"], "PASS")
            self.assertEqual(row["lower_bound"], row["n"] * (2 ** row["k"]) + 1)
            self.assertEqual(row["color0_max_component"], 2 * row["n"])
            self.assertTrue(row["higher_colors_bipartite"])

    def test_symmetry_and_color_range(self) -> None:
        n, k = 2, 4
        num_v = n * (2 ** k)
        for x in range(num_v):
            for y in range(x + 1, num_v):
                c1 = bondy_erdos_color(x, y, n, k)
                c2 = bondy_erdos_color(y, x, n, k)
                self.assertEqual(c1, c2)
                self.assertGreaterEqual(c1, 0)
                self.assertLess(c1, k)


if __name__ == "__main__":
    unittest.main()
