# SPDX-License-Identifier: MIT
"""Pure-Python stdlib unit tests for STRAT-5FF621BE75 Modal v7 witness bundle."""
from __future__ import annotations

import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

import verify_strat_5ff621be75_modal_v7_witnesses as ver_mod


class TestStrat5FF621BE75ModalV7Witnesses(unittest.TestCase):
    def test_01_live_modal_v7_witness_bundle_and_zero_usd_cost(self) -> None:
        self.assertTrue(ver_mod.DEFAULT_WITNESS_JSON.is_file())
        res = ver_mod.audit_witness_bundle(ver_mod.DEFAULT_WITNESS_JSON)
        self.assertTrue(res["ok"])
        self.assertEqual(res["package_code"], "STRAT-5FF621BE75")
        self.assertTrue(res["modal_run_id"].startswith("ap-"))
        self.assertTrue(res["shannon_367_verified"])
        self.assertEqual(res["quotient_14_classes_verified"], 14)
        self.assertGreaterEqual(res["ramsey_deg9_basins_verified"], 1)
        self.assertEqual(res["net_billed_usd"], 0.0)

    def test_02_pure_init_lean_soundness_file_hygiene(self) -> None:
        lean_path = REPO_ROOT / "formal" / "ModalShannonQuotientAndRamseyQuadSoundness.lean"
        self.assertTrue(lean_path.is_file())
        txt = lean_path.read_text(encoding="utf-8")
        self.assertIn("SPDX-License-Identifier: MIT", txt)
        self.assertNotIn("sorry", txt.split("-/")[-1])
        self.assertNotIn("axiom ", txt)
        self.assertNotIn(chr(36), txt)
        self.assertIn("theorem quotient_box32_injective", txt)
        self.assertIn("theorem weight3_z7_quotient_le_49_and_343", txt)
        self.assertIn("theorem weight4_z7_quotient_le_52_and_lt_368", txt)
        self.assertIn("theorem ramsey_all_ik_transversal_deletion_soundness", txt)


if __name__ == "__main__":
    unittest.main()
