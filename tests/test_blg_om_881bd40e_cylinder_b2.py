"""Unit tests for BLG-OM-881BD40E COI=0 cylinder b_2 / t_2 audit and Z_2 x D_n equivariance."""

import random
import re
import unittest
from pathlib import Path

from denetim.coi0_hakem_blg_om_881bd40e_veira8897 import (
    T2_WITNESSES,
    cyl_adj,
    simulate_pass_allowed,
)

B2_WITNESSES = [
    (3, 9, [(1, 0), (1, 4), (0, 3), (1, 6), (2, 2), (0, 8), (2, 7), (2, 0)]),
    (4, 3, [(2, 0), (3, 1), (0, 0), (0, 2), (1, 1)]),
    (4, 4, [(1, 0), (0, 2), (0, 0), (3, 0), (3, 2), (2, 2)]),
    (4, 5, [(1, 0), (3, 2), (2, 4), (3, 1), (0, 0), (0, 3), (0, 2)]),
    (4, 6, [(2, 0), (1, 3), (2, 4), (3, 1), (0, 4), (0, 1), (3, 3)]),
    (4, 7, [(0, 0), (3, 2), (2, 3), (1, 5), (1, 1), (0, 4), (3, 5), (3, 6)]),
    (4, 8, [(2, 0), (1, 3), (1, 1), (0, 7), (1, 5), (3, 1), (3, 5), (0, 4)]),
    (3, 10, [(0, 0), (0, 5), (0, 2), (0, 8), (2, 0), (1, 4), (2, 6), (1, 7), (2, 3)]),
    (3, 11, [(0, 0), (2, 2), (1, 1), (2, 6), (2, 4), (1, 9), (1, 7), (0, 7), (0, 5)]),
    (3, 12, [(1, 0), (2, 6), (0, 7), (0, 9), (0, 11), (1, 5), (2, 1), (2, 3), (0, 3), (2, 9)]),
    (4, 9, [(1, 0), (0, 1), (1, 7), (2, 6), (1, 4), (3, 7), (1, 2), (3, 3), (3, 2)]),
    (4, 10, [(1, 0), (1, 2), (2, 9), (3, 6), (3, 8), (0, 9), (2, 5), (2, 4), (0, 4), (0, 5)]),
]


def strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/(?=\s|$)", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_block)


class TestCylinderB2AndT2(unittest.TestCase):
    def test_cylinder_degrees(self):
        for m, n in [(3, 9), (4, 3), (4, 8), (5, 6)]:
            g = cyl_adj(m, n)
            self.assertEqual(len(g), m * n)
            for v, nbrs in enumerate(g):
                r, _ = divmod(v, n)
                expected_deg = 3 if (r == 0 or r == m - 1) else 4
                self.assertEqual(len(nbrs), expected_deg)
                for u in nbrs:
                    self.assertIn(v, g[u])

    def test_all_12_b2_witnesses(self):
        for m, n, seq in B2_WITNESSES:
            hist = simulate_pass_allowed(m, n, len(seq), seq)
            self.assertEqual(hist[-1], m * n)
            self.assertLess(hist[-2], m * n)

    def test_all_7_t2_witnesses(self):
        for _, m, n, b2, t2, seq in T2_WITNESSES:
            self.assertEqual(len(seq), t2)
            self.assertLess(t2, b2)
            hist = simulate_pass_allowed(m, n, b2, seq)
            self.assertEqual(hist[-1], m * n)
            self.assertLess(hist[-2], m * n)

    def test_z2_dn_equivariance_random_schedules(self):
        rng = random.Random(20261212)
        for m, n in [(3, 7), (4, 6), (5, 8)]:
            for _ in range(10):
                T = rng.randint(3, 7)
                seq = [(rng.randrange(m), rng.randrange(n)) for _ in range(T)]
                base_hist = simulate_pass_allowed(m, n, T, seq)
                rf = [(m - 1 - r, c) for r, c in seq]
                self.assertEqual(simulate_pass_allowed(m, n, T, rf), base_hist)
                k = rng.randrange(n)
                rc = [(r, (c + k) % n) for r, c in seq]
                self.assertEqual(simulate_pass_allowed(m, n, T, rc), base_hist)
                fc = [(r, (n - c) % n) for r, c in seq]
                self.assertEqual(simulate_pass_allowed(m, n, T, fc), base_hist)

    def test_lean_symbreak_file_hygiene(self):
        lean_path = Path("formal/CylinderB2SymmetrySoundness20261212.lean")
        self.assertTrue(lean_path.exists())
        code = strip_lean_comments(lean_path.read_text(encoding="utf-8"))
        for forbidden in ("sorry", "native_decide", "set_option", "decide"):
            self.assertIsNone(re.search(rf"\b{forbidden}\b", code), f"Found {forbidden} in Lean code")


if __name__ == "__main__":
    unittest.main()
