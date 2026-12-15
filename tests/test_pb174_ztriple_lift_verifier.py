"""Unit tests for tools/pb174_ztriple_lift_verifier.py (python3 -O safe, 0 chr(36))."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import pb174_ztriple_lift_verifier as mod


class TestPB174ZTripleLiftVerifier(unittest.TestCase):
    def test_01_full_audit_passes(self) -> None:
        res = mod.run_full_audit()
        self.assertTrue(res["all_ok"])
        self.assertEqual(res["cards"], [38, 38, 38])
        self.assertEqual(res["rem_zero_phi174"], [True, True, True])
        self.assertEqual(res["polygon_free"], [True, True, True])
        self.assertTrue(res["icv_equal"])
        self.assertEqual(res["icv_max"], 23)
        self.assertEqual(res["icv_sum"], 703)
        self.assertEqual(res["pairwise_non_dihedral"], [True, True, True])

    def test_02_phi174_palindromic_and_order(self) -> None:
        full = (1,) + mod.PHI174_TAIL
        self.assertEqual(len(full), 57)
        self.assertEqual(full, full[::-1])
        x174 = [1] + [0] * 174
        one56 = [0] * 55 + [1]
        self.assertEqual(mod.poly_mod_phi174(x174), one56)
        for d in (87, 58, 6):
            self.assertNotEqual(mod.poly_mod_phi174([1] + [0] * d), one56)

    def test_03_lifted_stab2_involution(self) -> None:
        res = mod.run_full_audit()
        st = res["stab2_lifted"]
        self.assertEqual(st["balanced"], [True, True])
        self.assertEqual(st["polygon_free"], [True, True])
        self.assertTrue(st["icv_equal"])
        self.assertTrue(st["non_dihedral"])
        self.assertTrue(st["swap_157_a_to_b"])
        self.assertTrue(st["swap_157_b_to_a"])

    def test_04_crt_lift_cardinality_law(self) -> None:
        for t in mod.T29_TRIPLE:
            s = mod.crt_lift_6p(t, p=29)
            self.assertEqual(len(s), 29 + len(t))
            self.assertEqual(len(set(s)), 38)


if __name__ == "__main__":
    unittest.main()
