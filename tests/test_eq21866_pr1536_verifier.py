"""Unit tests for tools/eq21866_pr1536_verifier.py."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.eq21866_pr1536_verifier import (
    DUAL_PAIRS,
    all_magmas,
    op_rev,
    pair_map_has_left_inverse,
    right_projection_magma,
    run_audit,
    sample_magmas,
    satisfies_equation,
    verify_pointwise_duality,
)


class TestEq21866PR1536Verifier(unittest.TestCase):
    def test_n1_trivial_magma_satisfies_all_eight(self) -> None:
        m1 = all_magmas(1)
        self.assertEqual(len(m1), 1)
        t = m1[0]
        for a, b in DUAL_PAIRS:
            self.assertTrue(satisfies_equation(t, a))
            self.assertTrue(satisfies_equation(t, b))
        self.assertTrue(pair_map_has_left_inverse(t))
        self.assertTrue(verify_pointwise_duality(t))

    def test_n2_exhaustive_no_models_and_duality(self) -> None:
        m2 = all_magmas(2)
        self.assertEqual(len(m2), 16)
        for t in m2:
            self.assertTrue(verify_pointwise_duality(t))
            for a, b in DUAL_PAIRS:
                self.assertFalse(satisfies_equation(t, a))
                self.assertFalse(satisfies_equation(t, b))
                self.assertEqual(
                    satisfies_equation(t, a),
                    satisfies_equation(op_rev(t), b),
                )

    def test_n3_sample_no_models_and_pointwise_duality(self) -> None:
        m3 = sample_magmas(3, count=500, seed=20261205)
        self.assertEqual(len(m3), 500)
        for t in m3:
            for a, b in DUAL_PAIRS:
                self.assertFalse(satisfies_equation(t, a))
                self.assertFalse(satisfies_equation(t, b))
        for t in m3[:50]:
            self.assertTrue(verify_pointwise_duality(t))

    def test_right_projection_triviality(self) -> None:
        self.assertTrue(satisfies_equation(right_projection_magma(1), 21864))
        self.assertTrue(satisfies_equation(right_projection_magma(1), 21865))
        for n in (2, 3):
            rp = right_projection_magma(n)
            self.assertFalse(satisfies_equation(rp, 21864))
            self.assertFalse(satisfies_equation(rp, 21865))

    def test_run_audit_summary(self) -> None:
        summary = run_audit(n3_sample_size=200, seed=20261205)
        self.assertEqual(summary["n2_total"], 16)
        self.assertTrue(summary["n2_duality_ok"])
        self.assertTrue(summary["n3_pointwise_duality_ok"])
        self.assertTrue(summary["n3_global_duality_ok"])
        for count in summary["n2_counts"].values():
            self.assertEqual(count, 0)
        for count in summary["n3_counts"].values():
            self.assertEqual(count, 0)


if __name__ == "__main__":
    unittest.main()
