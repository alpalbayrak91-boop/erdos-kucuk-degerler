import json
import pathlib
import sys
import tempfile
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "tools"))

import shannon_c7_5_ramsey_r3_10_colab_v7 as v7


class TestShannonRamseyColabV7(unittest.TestCase):
    def test_14_order7_subgroup_orbits_exact(self):
        orbits = v7.enumerate_order7_subgroup_orbits()
        self.assertEqual(len(orbits), 14)
        self.assertIn((0, 0, 0, 1, 2), orbits)
        self.assertIn((0, 1, 1, 1, 3), orbits)
        self.assertIn((1, 1, 1, 3, 3), orbits)

    def test_independent_verifiers_detect_invalid_inputs(self):
        bad_c7 = v7.independent_verify_c7_code([[0, 0, 0, 0, 0], [1, 0, 6, 0, 1]], dim=5)
        self.assertFalse(bad_c7["valid"])
        good_c7 = v7.independent_verify_c7_code([[0, 0, 0, 0, 0], [2, 0, 0, 0, 0]], dim=5)
        self.assertTrue(good_c7["valid"])

        tri_adj = [0b110, 0b101, 0b011]
        v_tri = v7.independent_verify_ramsey_graph(tri_adj, k=3)
        self.assertEqual(v_tri["triangles"], 1)
        self.assertFalse(v_tri["valid_r3_k_witness"])

    def test_ramsey_n40_deg9_i10_24_candidate_verified(self):
        art_path = REPO_ROOT / "adaylar" / "STRAT-BD21C3A31F" / "strat_bd21c3a31f_shannon_ramsey_v7_results.json"
        self.assertTrue(art_path.exists())
        data = json.loads(art_path.read_text(encoding="utf-8"))
        nw = data["ramsey_r3_10_n40_tabu"]["new_repo_best_near_witness"]
        ver = v7.independent_verify_ramsey_graph(nw["adj_masks"], k=10)
        self.assertTrue(ver["symmetric_loopless"])
        self.assertEqual(ver["triangles"], 0)
        self.assertEqual(ver["edges"], 179)
        self.assertLessEqual(ver["deg_max"], 9)
        self.assertTrue(ver["degree_valid_le_k_minus_1"])
        self.assertEqual(ver["exact_Ik"], 24)
        self.assertEqual(ver["sha256_16"], "4dd05b34e8746eb8")
        self.assertFalse(ver["valid_r3_k_witness"])

    def test_notebooks_valid_nbformat_and_zero_dollar_symbol(self):
        for name in (
            "colab_shannon_c7_5_368_cpsat_v7.ipynb",
            "colab_ramsey_r3_10_40_tabu_v7.ipynb",
        ):
            p = REPO_ROOT / "notebooks" / name
            self.assertTrue(p.exists(), f"Missing notebook {name}")
            raw = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw, f"Dollar symbol found in {name}")
            nb = json.loads(raw)
            self.assertEqual(nb.get("nbformat"), 4)
            self.assertGreaterEqual(len(nb.get("cells", [])), 3)

    def test_strict_routing_verified_vs_candidate(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            p_cand = v7.route_witness_artifact(root, "STRAT-BD21C3A31F", "cand", {"ok": False}, False)
            p_ver = v7.route_witness_artifact(root, "STRAT-BD21C3A31F", "ver", {"ok": True}, True)
            self.assertIn("adaylar", p_cand.parts)
            self.assertIn("verified_witnesses", p_ver.parts)


if __name__ == "__main__":
    unittest.main()
