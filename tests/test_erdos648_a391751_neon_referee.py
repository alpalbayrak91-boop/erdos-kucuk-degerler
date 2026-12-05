#!/usr/bin/env python3
"""Unit tests for Erdos #648 / OEIS A391751 Neon COI=0 Fenwick-DP referee."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

from erdos648_a391751_neon_referee_and_pow2_verifier import (  # noqa: E402
    CARBON_P_A391751_30,
    PUBLISHED_A391751_34,
    compute_a391751_fenwick,
    linear_sieve_gpf,
    run_neon_audit,
)


class TestErdos648NeonReferee(unittest.TestCase):
    def test_linear_sieve_gpf_exact(self) -> None:
        gpf, primes = linear_sieve_gpf(100)
        self.assertEqual(gpf[2], 2)
        self.assertEqual(gpf[12], 3)
        self.assertEqual(gpf[48], 3)
        self.assertEqual(gpf[54], 3)
        self.assertEqual(gpf[64], 2)
        self.assertEqual(gpf[97], 97)
        self.assertEqual(len(primes), 25)

    def test_fenwick_matches_published_a391751_and_carbon_derivatives(self) -> None:
        res = compute_a391751_fenwick(limit=5000)
        self.assertEqual(res["a391751"][:34], PUBLISHED_A391751_34)
        self.assertEqual(res["a391751_gpf"][:30], CARBON_P_A391751_30)

    def test_neon_audit_k16(self) -> None:
        summary = run_neon_audit(limit=65536, witness_count=60)
        self.assertEqual(summary["status"], "PASS")
        self.assertEqual(summary["verdict_J_t_new_oeis"], "REJECTED_2_OF_2_DUPLICATE_OF_A391751")
        self.assertEqual(summary["pow2_exponents_verified"], [2, 16])
        self.assertEqual(
            summary["dyadic_counts_k2_to_kmax"],
            [1, 1, 1, 1, 3, 3, 4, 6, 6, 9, 16, 19, 24, 33, 57],
        )


if __name__ == "__main__":
    unittest.main()
