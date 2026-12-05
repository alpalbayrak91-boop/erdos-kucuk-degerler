"""Unit tests for COI=0 BLG-D56BFE42 Independent Verifier & Formal-Gap Closure."""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))

import k3_blg_d56bfe42_coi0_verifier as v  # noqa: E402


class TestBlgD56bfe42Coi0Verifier(unittest.TestCase):
    def test_pure_ast_gate_zero_globals(self):
        self.assertEqual(v.mostar_szeged_bridge_cycle_audit_gate_bps.__code__.co_names, ())
        self.assertEqual(v.mostar_szeged_bridge_cycle_audit_gate_bps(13186, 1083444, 0, 0), 10000)
        self.assertEqual(v.mostar_szeged_bridge_cycle_audit_gate_bps(13185, 1083444, 0, 0), 0)
        self.assertEqual(v.mostar_szeged_bridge_cycle_audit_gate_bps(13186, 1071076, 0, 0), 0)
        self.assertEqual(v.mostar_szeged_bridge_cycle_audit_gate_bps(13186, 1083444, 1, 0), 0)
        self.assertEqual(v.mostar_szeged_bridge_cycle_audit_gate_bps(13186, 1083444, 0, 1), 0)

    def test_cleanroom_floyd_n3_to_9_and_offcycle_bridge_invariance(self):
        floyd = v.cleanroom_verify_floyd_n3_to_9()
        self.assertEqual(floyd["n3_to_9_trees"], 93)
        self.assertEqual(floyd["n3_to_9_extensions"], 2049)
        self.assertGreater(floyd["offcycle_bridge_checks"], 8000)
        self.assertEqual(floyd["offcycle_bridge_violations"], 0)
        self.assertEqual(floyd["floyd_mismatches"], 0)

    def test_lean_artifacts_hygiene(self):
        lean_info = v.audit_lean_artifacts()
        for rel, meta in lean_info.items():
            self.assertEqual(meta["sorry_hits"], 0, rel)
            self.assertEqual(meta["custom_axiom_hits"], 0, rel)
            self.assertEqual(meta["chr36_count"], 0, rel)
            self.assertGreater(meta["bytes"], 5000, rel)


if __name__ == "__main__":
    unittest.main()
