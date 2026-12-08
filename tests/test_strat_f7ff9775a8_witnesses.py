# SPDX-License-Identifier: MIT
"""Unit tests for STRAT-F7FF9775A8 Shannon C_7^5 (r=6) & Ramsey R(3,10; 40) verified witness bundle."""
from __future__ import annotations

import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parent.parent / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import verify_strat_f7ff9775a8_witnesses as ver


class TestStratF7FF9775A8Witnesses(unittest.TestCase):
    def test_verify_bundle_and_sha256(self) -> None:
        res = ver.verify_bundle()
        self.assertTrue(res["verified"])
        self.assertEqual(res["shannon_r6_certified_subsets"], 3262027633690)
        self.assertEqual(res["ramsey_n40_best_ext_triangles"], 0)
        self.assertEqual(res["ramsey_n40_best_ext_exact_i10"], 350)


if __name__ == "__main__":
    unittest.main()
