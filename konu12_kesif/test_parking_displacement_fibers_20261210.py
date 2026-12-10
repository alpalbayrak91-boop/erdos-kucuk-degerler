"""Independent unittest suite for parking_displacement_fibers_20261210.py."""

import itertools
import math
import os
import unittest

from parking_displacement_fibers_20261210 import (
    compute_bruteforce,
    compute_C_full_dp,
    compute_C_sym_dp,
    compute_fiber_spectrum_dfs,
    park_classical,
    park_k_naples,
)


class TestParkingDisplacementFibers(unittest.TestCase):
    def test_endomorphism_collapse_classical_n1_to_6(self):
        for n in range(1, 7):
            bf = compute_bruteforce(n)
            self.assertEqual(bf["pf_count"], (n + 1) ** (n - 1))
            self.assertEqual(bf["img_size"], math.factorial(n))
            self.assertTrue(bf["d3_eq_d"])
            self.assertEqual(bf["fixed_pts"], 1 if n == 1 else 0)
            self.assertEqual(bf["max_fiber"], math.factorial(n))

    def test_unique_reconstructibility_theorem_n1_to_6(self):
        for n in range(1, 7):
            bf = compute_bruteforce(n)
            self.assertEqual(bf["U"], math.factorial(n - 1))
        # Explicit characterization check for n=4
        n = 4
        from collections import Counter
        fibers = Counter()
        for pref in itertools.product(range(1, n + 1), repeat=n):
            d = park_classical(pref)
            if d is not None:
                fibers[d] += 1
        for d, count in fibers.items():
            all_unlucky_after_1 = all(x >= 1 for x in d[1:])
            self.assertEqual(count == 1, all_unlucky_after_1)

    def test_three_way_parity_n1_to_6(self):
        expected_C = [1, 5, 62, 1447, 54768, 3062825]
        expected_M = [1, 2, 4, 9, 24, 62]
        for n in range(1, 7):
            bf = compute_bruteforce(n)
            pf_full, c_full = compute_C_full_dp(n)
            c_sym = compute_C_sym_dp(n)
            dfs = compute_fiber_spectrum_dfs(n)
            self.assertEqual(bf["C"], expected_C[n - 1])
            self.assertEqual(c_full, expected_C[n - 1])
            self.assertEqual(c_sym, expected_C[n - 1])
            self.assertEqual(dfs["C"], expected_C[n - 1])
            self.assertEqual(pf_full, (n + 1) ** (n - 1))
            self.assertEqual(bf["M"], expected_M[n - 1])
            self.assertEqual(dfs["M"], expected_M[n - 1])

    def test_two_way_parity_n7_to_11(self):
        for n in range(7, 12):
            pf_full, c_full = compute_C_full_dp(n)
            c_sym = compute_C_sym_dp(n)
            self.assertEqual(pf_full, (n + 1) ** (n - 1))
            self.assertEqual(c_full, c_sym)
        # Also verify M(7..8) via DFS matches C_sym
        expected_M78 = {7: 208, 8: 667}
        for n, exp_m in expected_M78.items():
            dfs = compute_fiber_spectrum_dfs(n)
            self.assertEqual(dfs["M"], exp_m)
            self.assertEqual(dfs["C"], compute_C_sym_dp(n))
            self.assertEqual(dfs["U"], math.factorial(n - 1))

    def test_1naples_abs_vs_signed_boundary(self):
        # Positive: |d_i| + 1 still satisfies D^3 == D for all 1-Naples PFs (n=2..4)
        for n in range(2, 5):
            for pref in itertools.product(range(1, n + 1), repeat=n):
                d1 = park_k_naples(pref, k=1)
                if d1 is None:
                    continue
                D1 = tuple(abs(x) + 1 for x in d1)
                d2 = park_k_naples(D1, k=1)
                self.assertIsNotNone(d2)
                D2 = tuple(abs(x) + 1 for x in d2)
                d3 = park_k_naples(D2, k=1)
                self.assertIsNotNone(d3)
                D3 = tuple(abs(x) + 1 for x in d3)
                self.assertEqual(D3, D1)
        # Negative boundary: signed shift d_i + 2 fails immediately at n=2 on (1, 1)
        d_signed = park_k_naples((1, 1), k=1)
        self.assertEqual(d_signed, (0, 1))
        shifted = tuple(x + 2 for x in d_signed)
        self.assertEqual(shifted, (2, 3))
        self.assertTrue(any(x > 2 for x in shifted))

    def test_opsec_zero_chr36(self):
        base_dir = os.path.dirname(os.path.abspath(__file__))
        for fname in [
            "parking_displacement_fibers_20261210.py",
            "test_parking_displacement_fibers_20261210.py",
        ]:
            with open(os.path.join(base_dir, fname), "r", encoding="utf-8") as f:
                text = f.read()
            self.assertEqual(text.count(chr(36)), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
