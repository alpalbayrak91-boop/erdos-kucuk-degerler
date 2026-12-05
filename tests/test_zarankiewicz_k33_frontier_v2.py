import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import zarankiewicz_k33_gls_multicore as zgls


class TestZarankiewiczK33FrontierV2(unittest.TestCase):
    def test_frontier_artifact_near_witnesses_dual_axis(self):
        art_path = ROOT / "results" / "zarankiewicz_k33_frontier_colab_20261208.json"
        data = json.loads(art_path.read_text(encoding="utf-8"))
        self.assertEqual(data["paket_kodu"], "COLAB-ZAR-K33-SINIR-20261208")
        slices = data["frontier_slices_summary"]
        expected_k33 = {
            "14x20_w132": (14, 20, 132, 1),
            "16x19_w143": (16, 19, 143, 1),
            "24x25_w245": (24, 25, 245, 2),
            "25x25_w253": (25, 25, 253, 2),
        }
        for key, (m, n, w, k33_exp) in expected_k33.items():
            nw = slices[key]["best_near_witness"]
            v = zgls.verify_matrix_dual_axis(nw["rows"], m, n, w, expected_k33=k33_exp)
            self.assertEqual(v["sha256"], nw["sha256"])

    def test_v2_notebook_has_five_open_frontier_targets(self):
        nb_path = ROOT / "notebooks" / "colab_zarankiewicz_k33_cpsat_tabu_lns_v2.ipynb"
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
        src = "".join("".join(c.get("source", [])) for c in nb["cells"])
        for token in ["(14, 20, 132", "(16, 19, 143", "(24, 25, 245", "(25, 25, 253", "(23, 24, 231"]:
            self.assertIn(token, src)

    def test_multicore_gls_tabu_smoke_small_exact_zero(self):
        res = zgls.run_c99_gls_tabu(6, 6, 24, steps=2000, seed=20261208, restarts_per_thread=2, threads=2)
        self.assertEqual(res["ones"], 24)
        self.assertEqual(res["k33"], 0)


if __name__ == "__main__":
    unittest.main()
