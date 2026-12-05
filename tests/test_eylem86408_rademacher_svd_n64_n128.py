#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for EYLEM-86408 pure-Python Rademacher SVD/spectral pipeline."""
from __future__ import annotations

import math
import pathlib
import random
import sys
import unittest

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
_TOOLS_DIR = _REPO_ROOT / "tools"
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

import eylem86408_rademacher_svd_n64_n128 as mod


class TestEylem86408RademacherSvd(unittest.TestCase):
    def test_01_known_singular_and_identity_matrices(self) -> None:
        rng = random.Random(1)
        # All-ones 5x5 circulant is singular (s_min == 0)
        ones5 = [[1.0] * 5 for _ in range(5)]
        s_min, g_max = mod.s_min_pure_python(ones5, rng)
        self.assertEqual(s_min, 0.0)
        self.assertAlmostEqual(g_max, 5.0, places=9)

        # 4x4 Hadamard matrix H4 has all singular values == 2.0
        H4 = [
            [1.0, 1.0, 1.0, 1.0],
            [1.0, -1.0, 1.0, -1.0],
            [1.0, 1.0, -1.0, -1.0],
            [1.0, -1.0, -1.0, 1.0],
        ]
        s_h4, g_h4 = mod.s_min_pure_python(H4, rng)
        self.assertAlmostEqual(s_h4, 2.0, places=9)
        self.assertAlmostEqual(g_h4, 2.0, places=9)

    def test_02_odd_prime_circulant_s_circ_eq_2_direct(self) -> None:
        rng = random.Random(2)
        for p in (3, 5, 7):
            singular = 0
            for mask in range(1 << p):
                row = [1.0 if (mask >> k) & 1 else -1.0 for k in range(p)]
                C = [[row[(j - i) % p] for j in range(p)] for i in range(p)]
                s_min, _ = mod.s_min_pure_python(C, rng, max_iter=40)
                if s_min < 1e-9:
                    singular += 1
            self.assertEqual(singular, 2, f"Expected S_circ({p}) == 2, got {singular}")

    def test_03_n64_toeplitz_better_conditioned_than_iid(self) -> None:
        rep = mod.run_benchmark(seed=20261205, m64=8, m128=2)
        r64 = rep["results"]["64"]
        self.assertGreater(r64["toeplitz"]["median_sqrt_n_smin"], r64["iid"]["median_sqrt_n_smin"])
        self.assertEqual(rep["chr36"], 0)

    def test_04_kural3_zero_chr36(self) -> None:
        src = (_TOOLS_DIR / "eylem86408_rademacher_svd_n64_n128.py").read_bytes()
        self.assertEqual(src.count(36), 0)


if __name__ == "__main__":
    unittest.main()
