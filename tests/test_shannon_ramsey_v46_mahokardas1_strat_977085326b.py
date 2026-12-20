#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
Unit test suite for STRAT-977085326B (v46_mahokardas1, Karbon):
Shannon C_7^5 + Ramsey R(3,10; 40) live Google Colab Free-Tier CPU run, notebooks,
independent COI=0 verifier, and 'ACIK' separation.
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

import verify_shannon_ramsey_v46_mahokardas1_strat_977085326b as verifier


class TestShannonRamseyV46Mahokardas1(unittest.TestCase):
    def test_full_coi0_verification_and_sidecars(self) -> None:
        summary = verifier.verify_all()
        self.assertTrue(summary["ok"])
        self.assertEqual(summary["paket_kodu"], "STRAT-977085326B")
        self.assertEqual(summary["version"], "v46_mahokardas1")
        self.assertEqual(summary["model"], "Karbon")
        self.assertEqual(summary["shannon_summary"]["new_B14_to_B21_2slabs_infeasible"], 280)
        self.assertEqual(summary["shannon_summary"]["cumulative_22basin_1_2_3_4_slabs"], [770, 2310, 3080, 1540])
        self.assertEqual(summary["shannon_summary"]["open_u6_tested"], 6)
        self.assertEqual(summary["ramsey_summary"]["nonzero_rem_2v_models_optimal"], 90)
        self.assertEqual(summary["ramsey_summary"]["tf5_topologies_verified"], 388)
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
            self.assertIn("STRAT-977085326B", joined)
            self.assertIn("ACIK", joined)
            self.assertNotIn(chr(36), joined)


if __name__ == "__main__":
    unittest.main()
