import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import strat_0a9c958bf1_n8_fifo3_and_gkr_verifier as verifier


class TestStrat0a9c958bf1N8Fifo3AndGkr(unittest.TestCase):
    def test_verify_all_witnesses_closed_forms_and_lean_hygiene(self):
        res = verifier.verify_all()
        self.assertEqual(res["status"], "OK")
        self.assertEqual(res["witnesses_verified"], 4)
        self.assertEqual(res["r5_crossing_verified_L"], [20, 21])
        self.assertEqual(res["lean_hygiene"], "PASS")

    def test_n3_to_n8_fifo3_oeis_candidates_and_n8_parity(self):
        manifest = REPO_ROOT / "data" / "strat_0a9c958bf1_n8_fifo3_and_gkr_phase_transition.json"
        data = json.loads(manifest.read_text(encoding="utf-8"))
        n8 = data["n8_parity_check"]
        self.assertEqual(n8["total_connected_graphs"], 11117)
        self.assertEqual(n8["delta_ge_2_graphs"], 7442)
        self.assertEqual(n8["biconnected_graphs"], 7123)
        self.assertEqual(n8["H1_gt_H0_all"], 1)
        self.assertEqual(n8["H2_gt_H1_all"], 263)
        self.assertEqual(n8["H2_gt_H0_all"], 0)
        rows = data["n3_to_n8_exhaustive_fifo3_census"]
        self.assertEqual([r["H3_gt_H2_all"] for r in rows], [0, 2, 4, 24, 166, 1295])
        self.assertEqual([r["H3_gt_H1_all"] for r in rows], [0, 1, 2, 11, 68, 504])
        self.assertEqual([r["H3_gt_H2_bi"] for r in rows], [0, 0, 0, 3, 22, 178])
        self.assertEqual([r["H3_gt_H2_d2"] for r in rows], [0, 0, 1, 8, 46, 325])
        self.assertEqual(rows[-1]["strict_H1_lt_H2_lt_H3_bi"], 1)


if __name__ == "__main__":
    unittest.main()
