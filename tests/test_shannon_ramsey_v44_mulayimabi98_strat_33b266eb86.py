#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Unit test suite for STRAT-33B266EB86 (v44_mulayimabi98, Carbon):
Shannon C_7^5 + Ramsey R(3,10; 40) live Google Colab Pro/Ultra run, notebooks,
Lean 4 module, independent COI=0 verifier, and 'kanit tamamlanmadi' separation.
Zero raw assert (python3 -O safe), zero ASCII 36 (KURAL-3).
"""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS = ROOT / "tools"
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import verify_shannon_ramsey_v44_mulayimabi98_strat_33b266eb86 as verifier


class TestShannonRamseyV44Mulayimabi98(unittest.TestCase):
    def test_full_coi0_verification_and_sidecars(self) -> None:
        summary = verifier.verify_all()
        self.assertTrue(summary["ok"])
        self.assertEqual(summary["paket_kodu"], "STRAT-33B266EB86")
        self.assertEqual(summary["version"], "v44_mulayimabi98")
        self.assertEqual(summary["model"], "Carbon")
        self.assertEqual(summary["shannon_summary"]["newly_closed_B1_to_B5_models"], 350)
        self.assertEqual(summary["ramsey_summary"]["konig_2v_models_solved"], 58)
        for v in summary["negative_self_tests_4_of_4"].values():
            self.assertTrue(v)

    def test_notebooks_valid_nbformat_v4(self) -> None:
        import json

        for nb_path in (verifier.NB_SH, verifier.NB_RM):
            nb = json.loads(nb_path.read_text(encoding="utf-8"))
            self.assertEqual(nb["nbformat"], 4)
            self.assertGreaterEqual(len(nb["cells"]), 3)
            joined = "\n".join("".join(c.get("source", [])) for c in nb["cells"])
            self.assertIn("STRAT-33B266EB86", joined)
            self.assertIn("kanit tamamlanmadi", joined)
            self.assertNotIn(chr(36), joined)


if __name__ == "__main__":
    unittest.main()
