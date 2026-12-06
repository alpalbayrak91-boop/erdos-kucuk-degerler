#!/usr/bin/env python3
"""Unit tests for Erdos 141 ECM-62 default-options builder and verifier (0 chr36)."""
from __future__ import annotations

import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import erdos141_ecm62_fc_patch_builder as builder  # noqa: E402


class TestErdos141Ecm62FcPatch(unittest.TestCase):
    def test_zero_chr36_in_sources(self) -> None:
        b_src = pathlib.Path(builder.__file__).read_text(encoding="utf-8")
        t_src = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertEqual(b_src.count(chr(36)), 0)
        self.assertEqual(t_src.count(chr(36)), 0)

    def test_ecm_11_divisors_exact_and_prime(self) -> None:
        rep = builder.verify_ecm_11_divisors()
        self.assertEqual(rep["count"], 11)
        self.assertEqual(rep["min_bits"], 31)
        self.assertEqual(rep["max_bits"], 62)
        for (j, off), f in builder.ECM_11_DIVISORS.items():
            m = builder.P10_EXPECTED + j * 210 + off
            self.assertEqual(m % f, 0)
            self.assertNotEqual((m + 1) % f, 0)

    def test_expected_9_fermat2_offsets_are_composite(self) -> None:
        self.assertEqual(len(builder.EXPECTED_FERMAT2_OFFSETS), 9)
        for j, off in builder.EXPECTED_FERMAT2_OFFSETS:
            m = builder.P10_EXPECTED + j * 210 + off
            self.assertNotEqual(pow(2, m - 1, m), 1)
            self.assertNotEqual(pow(3, m - 1, m), 1)

    def test_cpap10_ten_terms_bpsw_prime(self) -> None:
        for i in range(10):
            self.assertTrue(builder.is_prime_mr64(builder.P10_EXPECTED + i * 210))


if __name__ == "__main__":
    unittest.main()
