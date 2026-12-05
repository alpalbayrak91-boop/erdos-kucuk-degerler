# SPDX-License-Identifier: MIT
"""Unit tests for independent COI=0 Neon weak k-Delta-system-free verifier."""

from __future__ import annotations

import unittest

from tools.neon_coi0_weak_delta_verifier import (
    brute_force_count,
    canonical_digest,
    hypergraph_count_python_k3,
    verify_all,
)


class TestNeonCoi0WeakDeltaVerifier(unittest.TestCase):
    def test_01_naive_brute_force_n0_to_n4_weak_k3_and_k4(self) -> None:
        tw3 = [brute_force_count(n, 3, weak=True)[2] for n in range(5)]
        tw4 = [brute_force_count(n, 4, weak=True)[2] for n in range(5)]
        self.assertEqual(tw3, [2, 4, 14, 112, 2576])
        self.assertEqual(tw4, [2, 4, 16, 240, 32512])

    def test_02_pure_python_reverse_hypergraph_k3_n0_to_n5(self) -> None:
        tw3 = [hypergraph_count_python_k3(n, weak=True)[2] for n in range(6)]
        fw3 = [hypergraph_count_python_k3(n, weak=True)[1] for n in range(6)]
        self.assertEqual(tw3, [2, 4, 14, 112, 2576, 184076])
        self.assertEqual(fw3, [1, 2, 3, 5, 7, 9])

    def test_03_cpp_reverse_hypergraph_full_n0_to_n5_k3_and_k4(self) -> None:
        rep = verify_all(include_strong_k4_n5=False)
        self.assertEqual(rep["Tw_3_0_to_5"], [2, 4, 14, 112, 2576, 184076])
        self.assertEqual(rep["Tw_4_0_to_5"], [2, 4, 16, 240, 32512, 97589018])
        self.assertEqual(
            [r["fw"] for r in rep["weak_k3"]],
            [1, 2, 3, 5, 7, 9],
        )
        self.assertEqual(
            [r["fw"] for r in rep["weak_k4"]],
            [1, 2, 4, 7, 11, 19],
        )
        self.assertEqual(
            canonical_digest(rep["Tw_3_0_to_5"])["sha256"],
            "1e22620218133705dde87ff4ffc2810b37781eb71a1833e91cd0114b75673aad",
        )
        self.assertEqual(
            canonical_digest(rep["Tw_4_0_to_5"])["sha256"],
            "0ebc1b8666de7bbec97ed4deb93034059fbc9731c3cd27b8b653be53ac17f77b",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
