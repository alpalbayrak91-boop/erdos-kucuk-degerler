# SPDX-License-Identifier: MIT
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import wang3x3_cpsat_cross_audit as mod


class TestWang3x3CpsatCrossAudit(unittest.TestCase):
    def test_cross_audit_all_verified(self) -> None:
        res = mod.verify_cross_audit(ROOT / "data")
        self.assertTrue(res["all_verified"])
        self.assertTrue(res["duality_ok"])
        self.assertTrue(res["class399_monotonicity_ok"])
        self.assertTrue(res["sha240_ok"])
        self.assertTrue(res["sha241_ok"])
        self.assertTrue(res["len17_ok"])
        self.assertTrue(res["engines_ok"])
        self.assertEqual(res["class_240_profiles"], 391)
        self.assertEqual(res["class_241_profiles"], 761)


if __name__ == "__main__":
    unittest.main()
