#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
Unit test suite for STRAT-B6161E2C3A (v45_fsporkulubu9, Karbon):
Shannon C_7^5 + Ramsey R(3,10; 40) live Google Colab Free-Tier CPU run, notebooks,
Pure-Init Lean 4.36.0 module, independent COI=0 verifier, and 'ACIK' separation.
Zero raw assert (python3 -O safe), zero ASCII 36 (KURAL-3), pure stdlib for CI.
"""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS = ROOT / "tools"
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import verify_shannon_ramsey_v45_fsporkulubu9_strat_b6161e2c3a as verifier


class TestShannonRamseyV45Fsporkulubu9(unittest.TestCase):
    def test_full_coi0_verification_and_sidecars(self) -> None:
        summary = verifier.verify_all()
        self.assertTrue(summary["ok"])
        self.assertEqual(summary["paket_kodu"], "STRAT-B6161E2C3A")
        self.assertEqual(summary["version"], "v45_fsporkulubu9")
        self.assertEqual(summary["model"], "Karbon")
        self.assertEqual(summary["shannon_summary"]["adjacent_2slab_490_infeasible"], 490)
        self.assertEqual(summary["shannon_summary"]["newly_closed_B6_to_B13_2slabs"], 280)
        self.assertEqual(summary["shannon_summary"]["canonical_u14_classes"], 14)
        self.assertGreaterEqual(summary["shannon_summary"]["canonical_u14_proven_below_368"], 8)
        self.assertEqual(summary["ramsey_summary"]["konig_2v_models_optimal"], 96)
        self.assertEqual(summary["ramsey_summary"]["v44_open_37_deg10_newly_closed"], 37)
        self.assertEqual(summary["ramsey_summary"]["exhaustive_3v_111edge_optimal"], 3144)
        self.assertEqual(summary["ramsey_summary"]["exhaustive_4v_146edge_optimal"], 1212)
        for v in summary["negative_self_tests_4_of_4"].values():
            self.assertTrue(v)

    def test_notebooks_valid_free_tier_nbformat_v4(self) -> None:
        for nb_path in (verifier.NB_SH, verifier.NB_RM):
            nb = json.loads(nb_path.read_text(encoding="utf-8"))
            self.assertEqual(nb["nbformat"], 4)
            self.assertGreaterEqual(len(nb["cells"]), 3)
            colab_meta = nb.get("metadata", {}).get("colab", {})
            self.assertNotEqual(colab_meta.get("machine_shape"), "hm")
            joined = "\n".join("".join(c.get("source", [])) for c in nb["cells"])
            self.assertIn("STRAT-B6161E2C3A", joined)
            self.assertIn("ACIK", joined)
            self.assertNotIn(chr(36), joined)


if __name__ == "__main__":
    unittest.main()
