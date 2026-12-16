"""Unit tests for tools/universal_6p_crt_fiber_lift_verifier.py.
Zero ast.Assert (python3 -O safe), zero chr(36).
"""

from __future__ import annotations

import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parent.parent / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import universal_6p_crt_fiber_lift_verifier as v  # noqa: E402


class TestUniversal6pCrtFiberLift(unittest.TestCase):
    def test_z6_fiber_classification_4096_to_13_and_6(self) -> None:
        valid_all, valid_2_1 = v.classify_z6_fibers()
        self.assertEqual(len(valid_all), 13)
        self.assertEqual(len(valid_2_1), 6)
        self.assertIn(([0, 2], [1]), valid_2_1)
        self.assertIn(([], []), valid_all)

    def test_fourier_b0_and_nonzero_b_identity(self) -> None:
        err = v.check_fourier_identities(5, (0, 1))
        self.assertLess(err, 1e-12)

    def test_stabilizer_ratio_2x_affine_and_1x_dihedral(self) -> None:
        checked, ok = v.verify_stabilizer_ratios()
        self.assertEqual(checked, 86)
        self.assertTrue(ok)

    def test_full_audit_including_157_cycle_and_k9_counterexample(self) -> None:
        res = v.run_full_audit()
        self.assertTrue(res["all_ok"])
        self.assertTrue(res["cycle157_4cycle_and_dihedral_swap_ok"])
        self.assertTrue(res["k9_unbalanced_counterexample_ok"])


if __name__ == "__main__":
    unittest.main()
