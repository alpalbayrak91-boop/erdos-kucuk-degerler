"""Unit tests for IS-OEIS-52-N23-UZLASI verifier (unittest + pytest compatible, zero chr(36))."""

from __future__ import annotations

import pathlib
import unittest

from tools.is_oeis_52_n23_uzlasi_verifier import (
    CARBON_REPORTED_N23,
    N23_NONSINGLETON_DIFF_PLUS1,
    N23_NONSINGLETON_DIFF_ZERO,
    SEQ6_PROD_GT_SUM,
    SEQ7_PROD_EQ_SUM,
    SEQ8_SUM_GT_PROD,
    TRUE_EXACT_N23,
    enumerate_erdos52_exact,
    verify_n23_bitset_truncation_reconciliation,
)


class TestErdos52N23UzlasiVerifier(unittest.TestCase):
    def test_pure_python_matches_table_through_n13(self) -> None:
        gt, eq, lt = enumerate_erdos52_exact(13)
        self.assertEqual(tuple(gt), SEQ6_PROD_GT_SUM[:13])
        self.assertEqual(tuple(eq), SEQ7_PROD_EQ_SUM[:13])
        self.assertEqual(tuple(lt), SEQ8_SUM_GT_PROD[:13])

    def test_partition_conservation_through_n26(self) -> None:
        for idx in range(26):
            n = idx + 1
            self.assertEqual(
                SEQ6_PROD_GT_SUM[idx] + SEQ7_PROD_EQ_SUM[idx] + SEQ8_SUM_GT_PROD[idx],
                (1 << n) - 1,
            )

    def test_carbon_vs_neon_n23_exact_truncation_transfer(self) -> None:
        rep = verify_n23_bitset_truncation_reconciliation()
        self.assertEqual(rep["status"], "VERIFIED")
        self.assertEqual(TRUE_EXACT_N23[0] - N23_NONSINGLETON_DIFF_PLUS1, CARBON_REPORTED_N23[0])
        self.assertEqual(
            TRUE_EXACT_N23[1] - N23_NONSINGLETON_DIFF_ZERO + N23_NONSINGLETON_DIFF_PLUS1,
            CARBON_REPORTED_N23[1],
        )
        self.assertEqual(TRUE_EXACT_N23[2] + N23_NONSINGLETON_DIFF_ZERO, CARBON_REPORTED_N23[2])
        self.assertEqual(rep["n25_exact"], [33495955, 47644, 10832])
        self.assertEqual(rep["n26_exact"], [67031827, 62784, 14252])

    def test_zero_chr36_across_new_artifacts(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        targets = [
            repo_root / "tools" / "is_oeis_52_n23_uzlasi_verifier.py",
            repo_root / "tests" / "test_is_oeis_52_n23_uzlasi_verifier.py",
            repo_root / "formal" / "Erdos52BitsetTruncationReconciliation.lean",
            repo_root / "adaylar" / "s5_e13_e34_e52_e73" / "e52_n25_uzlasi_denetci.cpp",
        ]
        for p in targets:
            if p.exists():
                raw = p.read_bytes()
                self.assertNotIn(36, raw, f"chr(36) found in {p}")


if __name__ == "__main__":
    unittest.main()
