import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import strat_2643db8ade_n8_fifo4_and_trichotomy_verifier as verifier


class TestStrat2643db8adeN8Fifo4AndTrichotomy(unittest.TestCase):
    def test_verify_all_exact_witnesses_and_plateaus(self):
        res = verifier.verify_all()
        self.assertEqual(res["status"], "OK")
        self.assertEqual(res["witnesses_verified"], 4)
        self.assertEqual(res["g_leaf_and_g_k4_plateaus_verified_L"], [6, 7, 8])
        self.assertEqual(res["lean_hygiene"], "PASS")

    def test_n8_parity_and_census_invariants(self):
        manifest = REPO_ROOT / "data" / "strat_2643db8ade_n8_numpy_scipy_and_fifo4_witnesses.json"
        data = json.loads(manifest.read_text(encoding="utf-8"))
        n8 = data["n8_numpy_scipy_independent_reproduction"]
        self.assertEqual(n8["total_connected_graphs"], 11117)
        self.assertEqual(n8["delta_ge_2_graphs"], 7442)
        self.assertEqual(n8["biconnected_graphs"], 7123)
        self.assertEqual(n8["singular_systems"], 0)
        self.assertEqual(n8["H1_gt_H0_all"], 1)
        self.assertEqual(n8["H2_gt_H1_all"], 263)
        self.assertEqual(n8["H2_gt_H1_d2"], 68)
        self.assertEqual(n8["H2_gt_H1_bi"], 39)
        self.assertEqual(n8["H2_gt_H0_all"], 0)

    def test_n3_to_n7_fifo4_oeis_candidates(self):
        manifest = REPO_ROOT / "data" / "strat_2643db8ade_n8_numpy_scipy_and_fifo4_witnesses.json"
        data = json.loads(manifest.read_text(encoding="utf-8"))
        rows = data["n3_to_n7_exhaustive_fifo4_census"]
        self.assertEqual([r["H4_gt_H2_all"] for r in rows], [0, 2, 3, 29, 176])
        self.assertEqual([r["H4_gt_H3_d2"] for r in rows], [0, 0, 3, 13, 87])
        self.assertEqual([r["H4_gt_H1_d2"] for r in rows], [0, 0, 0, 0, 2])


if __name__ == "__main__":
    unittest.main()
