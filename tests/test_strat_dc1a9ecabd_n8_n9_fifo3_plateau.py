"""Unit tests for STRAT-DC1A9ECABD:
n=3..9 census (273,191 connected graphs), n=9 H_2 > H_0 & biconnected H_1 > H_0
exact rational witnesses, and G_tri(L) FIFO_3 memory-plateau Lean 4 formalization.
"""

import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import strat_dc1a9ecabd_n8_n9_fifo3_verifier as verifier


class TestStratDc1a9ecabdN8N9Fifo3Plateau(unittest.TestCase):
    def test_exact_witnesses_and_fifo3_plateau(self):
        res = verifier.verify_all()
        self.assertEqual(res["status"], "OK")
        self.assertEqual(res["g_tri_fifo3_L4_to_12_verified"], 9)
        self.assertEqual(res["n9_H2_gt_H0_witnesses_verified"], 5)
        self.assertEqual(res["n9_extremal_witnesses_verified"], 5)

    def test_census_table_consistency(self):
        man = json.loads(
            (REPO_ROOT / "data" / "strat_dc1a9ecabd_n8_n9_gtri_fifo3_witnesses.json").read_text(
                encoding="utf-8"
            )
        )
        rows = man["n3_to_n9_exhaustive_census"]
        self.assertEqual([r["n"] for r in rows], [3, 4, 5, 6, 7, 8, 9])
        self.assertEqual(sum(r["connected"] for r in rows), 273191)
        self.assertEqual([r["H2_gt_H1_d2"] for r in rows], [0, 0, 0, 0, 3, 68, 1416])
        self.assertEqual([r["H2_gt_H1_bi"] for r in rows], [0, 0, 0, 0, 0, 39, 1131])
        self.assertEqual([r["H2_gt_H0_all"] for r in rows], [0, 0, 0, 0, 0, 0, 5])
        self.assertEqual([r["H1_gt_H0_bi"] for r in rows], [0, 0, 0, 0, 0, 0, 43])

    def test_lean_fifo3_plateau_hygiene(self):
        lean_src = (REPO_ROOT / "formal" / "G_tri_L_fifo3_plateau.lean").read_text(encoding="utf-8")
        self.assertIn("theorem fifo3_g_tri_unique", lean_src)
        self.assertIn("theorem g_tri_fifo3_equals_fifo2_plateau", lean_src)
        self.assertIn("theorem fifo3_l4_unique", lean_src)
        self.assertNotIn("sorry", lean_src)
        self.assertNotIn("by decide", lean_src)


if __name__ == "__main__":
    unittest.main()
