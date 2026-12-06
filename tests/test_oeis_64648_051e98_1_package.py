"""Tests for the IKILI_ONAYLI OEIS-64648-051E98-1 publication package."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import verify_oeis_64648_051e98_1_package as mod


class TestOeis64648Package(unittest.TestCase):
    def test_bruteforce_matches_expected_n1_to_8(self) -> None:
        got = [mod.count_bruteforce(n) for n in range(1, 9)]
        self.assertEqual(got, mod.EXPECTED_B_1_TO_24[:8])

    def test_forward_and_backward_dp_agree_n1_to_12(self) -> None:
        for n in range(1, 13):
            fwd = mod.count_forward_dp(n)
            bwd = mod.count_backward_dp(n)
            self.assertEqual(fwd, bwd, f"DP mismatch at n={n}")
            self.assertEqual(fwd, mod.EXPECTED_B_1_TO_24[n - 1])

    def test_full_package_verification(self) -> None:
        res = mod.verify_all(REPO_ROOT)
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["bfile_rows"], 24)
        self.assertEqual(len(res["sha256"]["bfile"]), 64)
        self.assertEqual(len(res["sha256"]["draft"]), 64)
        self.assertEqual(len(res["sha256"]["lean"]), 64)


if __name__ == "__main__":
    unittest.main()
