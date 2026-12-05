#!/usr/bin/env python3
"""Unit tests for Erdos #648 / A391751 Cofactor Bound, Excluded Families & N=2^27 Verifier."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

from erdos648_a391751_cofactor_and_n27_verifier import (  # noqa: E402
    DERIVED_P_A391751_30,
    DYADIC_COUNTS_K2_TO_K27,
    POW2_CHECKPOINTS_K22_TO_K27,
    PUBLISHED_A391751_34,
    compute_a391751_patience,
    compute_dyadic_counts,
    run_audit,
    verify_cofactor_and_excluded_families,
)
from erdos648_a391751_neon_referee_and_pow2_verifier import (  # noqa: E402
    compute_a391751_fenwick,
)


class TestErdos648CofactorAndN27(unittest.TestCase):
    def test_patience_matches_fenwick_k16(self) -> None:
        limit = 1 << 16
        rec_p, gpf_p = compute_a391751_patience(limit)
        res_f = compute_a391751_fenwick(limit)
        self.assertEqual(rec_p, res_f["a391751"])
        self.assertEqual(gpf_p, res_f["a391751_gpf"])
        self.assertEqual(rec_p[:34], PUBLISHED_A391751_34)
        self.assertEqual(gpf_p[:30], DERIVED_P_A391751_30)

    def test_cofactor_bound_and_excluded_families_k17(self) -> None:
        summary = run_audit(max_k=17)
        self.assertEqual(summary["status"], "PASS")
        self.assertEqual(summary["last_record"], 1 << 17)
        self.assertEqual(summary["violations"], {
            "cofactor_violations": 0,
            "prime_violations": 0,
            "two_p_violations": 0,
            "three_p_violations": 0,
        })

    def test_dyadic_sum_matches_n27_checkpoints(self) -> None:
        self.assertEqual(len(DYADIC_COUNTS_K2_TO_K27), 26)
        for k, (expected_idx, expected_val) in POW2_CHECKPOINTS_K22_TO_K27.items():
            self.assertEqual(expected_val, 1 << k)
            self.assertEqual(sum(DYADIC_COUNTS_K2_TO_K27[: k - 1]), expected_idx)


if __name__ == "__main__":
    unittest.main()
