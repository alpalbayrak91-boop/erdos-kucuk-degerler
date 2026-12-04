import hashlib
import json
import pathlib
import shutil
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
import sys

if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

import shannon_c7_5_ramsey_r3_10_colab_v9 as v9


class TestShannonRamseyColabV9(unittest.TestCase):
    def test_32clique_compression_exact(self) -> None:
        res = v9.verify_32clique_compression_c7_5()
        self.assertTrue(res["exact_1d_pair_cover"])
        self.assertEqual(res["vertices_5d"], 16807)
        self.assertEqual(res["edges_5d"], 2033647)
        self.assertEqual(res["clique_size"], 32)
        self.assertEqual(res["compression_ratio"], 121.0)

    def test_notebooks_valid_json_and_telemetry(self) -> None:
        nb_paths = [
            REPO_ROOT / "notebooks" / "colab_shannon_c7_5_368_cpsat_v9.ipynb",
            REPO_ROOT / "notebooks" / "colab_ramsey_r3_10_40_tabu_v9.ipynb",
        ]
        for p in nb_paths:
            self.assertTrue(p.exists(), f"Missing notebook: {p}")
            raw = p.read_text(encoding="utf-8")
            self.assertNotIn("$", raw, f"Dollar sign forbidden in {p.name}")
            nb = json.loads(raw)
            self.assertEqual(nb.get("nbformat"), 4)
            self.assertGreaterEqual(len(nb.get("cells", [])), 3)
            self.assertIn("sha256", raw)
            self.assertIn("estimated_cu", raw)
            self.assertIn("elapsed_sec", raw)

    def test_verified_witnesses_and_sha256_log(self) -> None:
        w_path = REPO_ROOT / "data" / "verified_witnesses" / "strat_710c784d6e_shannon_ramsey_v9_witnesses.json"
        l_path = REPO_ROOT / "data" / "verified_witnesses" / "strat_710c784d6e_verification_log.json"
        self.assertTrue(w_path.exists())
        self.assertTrue(l_path.exists())

        w_data = json.loads(w_path.read_text(encoding="utf-8"))
        l_data = json.loads(l_path.read_text(encoding="utf-8"))

        # Verify 364-codeword C_7^5 independent set independently
        c7 = w_data["shannon_c7_5_verified_independent_set_364"]
        ver_c7 = v9.independent_verify_c7_code(c7["codewords"], 5)
        self.assertTrue(ver_c7["valid"])
        self.assertEqual(ver_c7["size"], 364)
        self.assertFalse(ver_c7["target_368_reached"])
        self.assertEqual(ver_c7["sha256"], c7["sha256"])

        # Verify n=40 triangle-free I_10=19 near-witness independently
        r19 = w_data["ramsey_r3_10_n40_near_witness_tf_i10_19"]
        ver_r19 = v9.independent_verify_ramsey_graph(r19["adj_masks"], 10)
        self.assertTrue(ver_r19["symmetric_loopless"])
        self.assertEqual(ver_r19["triangles"], 0)
        self.assertEqual(ver_r19["edges"], 179)
        self.assertEqual(ver_r19["exact_Ik"], 19)
        self.assertFalse(ver_r19["valid_r3_k_witness"])
        self.assertEqual(ver_r19["sha256"], r19["verification"]["sha256"])

        # Verify n=40 deg<=9 I_10=21 near-witness independently
        r21 = w_data["ramsey_r3_10_n40_near_witness_deg9_i10_21"]
        ver_r21 = v9.independent_verify_ramsey_graph(r21["adj_masks"], 10)
        self.assertEqual(ver_r21["triangles"], 0)
        self.assertEqual(ver_r21["deg_max"], 9)
        self.assertEqual(ver_r21["exact_Ik"], 21)
        self.assertFalse(ver_r21["valid_r3_k_witness"])

        # Verify artifact sha256 entries in log match disk bytes
        for rel, expected_sha in l_data["artifact_sha256"].items():
            actual_sha = hashlib.sha256((REPO_ROOT / rel).read_bytes()).hexdigest()
            self.assertEqual(actual_sha, expected_sha, f"SHA mismatch for {rel}")

    def test_polak_schrijver_projection(self) -> None:
        pts, w = v9.project_ps_382_c7_5(382, 7)
        self.assertEqual(w, [1, 7, 49, 343, 109])
        self.assertEqual(len(pts), 382)

    def test_ramsey_c99_smoke(self) -> None:
        if shutil.which("gcc") is None:
            self.skipTest("gcc not installed")
        res = v9.run_ramsey_v9_relaxed_tabu(max_sec=0.3, seed=2026120471)
        self.assertEqual(res["verified_best_tf"]["triangles"], 0)
        self.assertLessEqual(res["verified_best_tf"]["exact_Ik"], 19)


if __name__ == "__main__":
    unittest.main()
