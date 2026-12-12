"""Unit tests for clean-room Carbon audit of OEIS-31751-4CBE81-1 (A397619),
A398356 extensions, OEIS-50318-8BED1A-1, and Zhi-Wei Sun 2*x*y +- 1 sequences.
"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import oeis_31751_carbon_audit_and_sun_extensions as mod  # noqa: E402


class TestOeis31751AndSunExtensions(unittest.TestCase):
    def test_a397619_dual_algorithms_and_claimed_13(self) -> None:
        pred = lambda x, y: mod.is_prime(x * y + 1)
        for n in range(1, 9):
            bf = mod.count_paths_bruteforce(n, pred)
            hk = mod.count_paths_held_karp(n, pred)
            mm = mod.count_paths_mitm(n, pred)
            self.assertEqual(bf, hk)
            self.assertEqual(hk, mm)
            self.assertEqual(hk, mod.CLAIMED_OEIS_31751[n - 1])
        for n in range(9, 14):
            hk = mod.count_paths_held_karp(n, pred)
            mm = mod.count_paths_mitm(n, pred)
            self.assertEqual(hk, mm)
            self.assertEqual(hk, mod.CLAIMED_OEIS_31751[n - 1])

    def test_a398356_dual_ryser_vs_held_karp_and_odd_vanishing(self) -> None:
        pred = lambda x, y: mod.is_prime(x * y + 1)
        for m in (3, 5, 7, 9, 11):
            self.assertEqual(mod.count_undirected_cycles_held_karp(m, pred), 0)
        for k in range(1, 8):
            hk = mod.count_undirected_cycles_held_karp(2 * k, pred, anchor=0)
            ie = mod.count_a398356_ryser_ie(k)
            self.assertEqual(hk, ie)
            self.assertEqual(hk, mod.A398356_PUBLISHED_0_12[k])

    def test_oeis_50318_linear_minus1_dual_algorithms(self) -> None:
        pred = lambda x, y: mod.is_prime(x * y - 1)
        for n in range(1, 13):
            hk = mod.count_paths_held_karp(n, pred)
            mm = mod.count_paths_mitm(n, pred)
            self.assertEqual(hk, mm)
            self.assertEqual(hk, mod.OEIS_50318_TERMS_1_22[n - 1])

    def test_zhi_wei_sun_circular_2xy_pm1_anchor_invariance(self) -> None:
        p_m1 = lambda x, y: mod.is_prime(2 * x * y - 1)
        p_p1 = lambda x, y: mod.is_prime(2 * x * y + 1)
        for idx, n in enumerate(range(3, 13)):
            c_m0 = mod.count_undirected_cycles_held_karp(n, p_m1, anchor=0)
            c_m1 = mod.count_undirected_cycles_held_karp(n, p_m1, anchor=1)
            self.assertEqual(c_m0, c_m1)
            self.assertEqual(c_m0, mod.SUN_CIRC_2XY_MINUS1_3_22[idx])

            c_p0 = mod.count_undirected_cycles_held_karp(n, p_p1, anchor=0)
            c_p1 = mod.count_undirected_cycles_held_karp(n, p_p1, anchor=1)
            self.assertEqual(c_p0, c_p1)
            self.assertEqual(c_p0, mod.SUN_CIRC_2XY_PLUS1_3_22[idx])

    def test_twin_prime_product_collapse_for_n_ge_7(self) -> None:
        p_twin = lambda x, y: mod.is_prime(x * y - 1) and mod.is_prime(x * y + 1)
        vals = [mod.count_paths_held_karp(n, p_twin) for n in range(1, 13)]
        self.assertEqual(vals, [1, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0])

    def test_new_extension_parity_invariants(self) -> None:
        self.assertEqual(mod.A397619_NEW_EXTENSIONS[28] % 2, 0)
        self.assertEqual(mod.A397619_NEW_EXTENSIONS[29] % 2, 0)
        self.assertGreater(mod.A398356_NEW_EXTENSIONS[13], mod.A398356_PUBLISHED_0_12[12])
        self.assertGreater(mod.A398356_NEW_EXTENSIONS[14], mod.A398356_NEW_EXTENSIONS[13])
        self.assertGreater(mod.A398356_NEW_EXTENSIONS[15], mod.A398356_NEW_EXTENSIONS[14])


if __name__ == "__main__":
    unittest.main()
