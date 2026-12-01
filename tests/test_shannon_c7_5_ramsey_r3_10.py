"""Unit tests for Shannon C_7^5 and Ramsey R(3,10) CP-SAT/Tabu/Box-Clique/Cayley engine."""

from __future__ import annotations

import ast
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import shannon_c7_5_ramsey_r3_10_search as engine  # noqa: E402


class TestShannonC7Power5(unittest.TestCase):
    def test_verifier_rejects_adjacent_and_duplicates(self) -> None:
        res_adj = engine.verify_c7_5_independent_set([[0, 0, 0, 0, 0], [1, 0, 0, 0, 6]])
        self.assertFalse(res_adj["valid"])
        self.assertEqual(res_adj["reason"], "confusable_pair")

        res_dup = engine.verify_c7_5_independent_set([[0, 0, 0, 0, 0], [0, 0, 0, 0, 0]])
        self.assertFalse(res_dup["valid"])
        self.assertTrue(str(res_dup["reason"]).startswith("duplicate"))

        res_rng = engine.verify_c7_5_independent_set([[0, 0, 0, 0, 7]])
        self.assertFalse(res_rng["valid"])

        res_ok = engine.verify_c7_5_independent_set([[0, 0, 0, 0, 0], [2, 0, 0, 0, 0]])
        self.assertTrue(res_ok["valid"])
        self.assertEqual(res_ok["size"], 2)

    def test_witness_json_c7_5_is_independently_verified_367(self) -> None:
        data_path = ROOT / "data" / "shannon_c7_5_ramsey_r3_10_witnesses.json"
        bundle = json.loads(data_path.read_text(encoding="utf-8"))
        c7 = bundle["shannon_c7_5"]
        ver = engine.verify_c7_5_independent_set(c7["codewords"])
        self.assertTrue(ver["valid"])
        self.assertGreaterEqual(ver["size"], 367)
        self.assertEqual(ver["sha256"], c7["verification"]["sha256"])

    @unittest.skipUnless(engine.HAS_ORTOOLS, "ortools not installed")
    def test_cpsat_lns_step_preserves_independence(self) -> None:
        data_path = ROOT / "data" / "shannon_c7_5_ramsey_r3_10_witnesses.json"
        bundle = json.loads(data_path.read_text(encoding="utf-8"))
        cur_ids = [engine.tuple_to_id_c7_5(w) for w in bundle["shannon_c7_5"]["codewords"]]
        g = engine.C7Power5Graph()
        lns = engine.cpsat_lns_step_c7_5(g, cur_ids, destroy_k=12, time_limit_s=3.0, seed=7)
        self.assertGreaterEqual(lns["new_size"], len(cur_ids))
        ver = engine.verify_c7_5_independent_set(
            [list(engine.id_to_tuple_c7_5(v)) for v in lns["ids"]]
        )
        self.assertTrue(ver["valid"])

    @unittest.skipUnless(engine.HAS_ORTOOLS, "ortools not installed")
    def test_cpsat_box_clique_lns_reduces_constraints_and_preserves_independence(self) -> None:
        data_path = ROOT / "data" / "shannon_c7_5_ramsey_r3_10_witnesses.json"
        bundle = json.loads(data_path.read_text(encoding="utf-8"))
        cur_ids = [engine.tuple_to_id_c7_5(w) for w in bundle["shannon_c7_5"]["codewords"]]
        g = engine.C7Power5Graph()
        pw = engine.cpsat_lns_step_c7_5(g, cur_ids, destroy_k=32, time_limit_s=3.0, seed=132)
        bx = engine.cpsat_box_clique_lns_step_c7_5(
            g, cur_ids, destroy_k=32, time_limit_s=3.0, seed=132, destroy_mode="l1_ball"
        )
        self.assertEqual(pw["candidates"], bx["candidates"])
        self.assertLess(bx["box_cliques"], pw["conflict_edges"])
        self.assertGreaterEqual(bx["new_size"], len(cur_ids))
        ver = engine.verify_c7_5_independent_set(
            [list(engine.id_to_tuple_c7_5(v)) for v in bx["ids"]]
        )
        self.assertTrue(ver["valid"])

        sl = engine.cpsat_box_clique_lns_step_c7_5(
            g, cur_ids, destroy_k=24, time_limit_s=3.0, seed=29, destroy_mode="coord_slice"
        )
        self.assertGreaterEqual(sl["new_size"], len(cur_ids))
        ver_sl = engine.verify_c7_5_independent_set(
            [list(engine.id_to_tuple_c7_5(v)) for v in sl["ids"]]
        )
        self.assertTrue(ver_sl["valid"])


class TestRamseyR310(unittest.TestCase):
    def test_verifier_detects_triangle_and_independent_set(self) -> None:
        k3 = engine.edges_to_masks([[0, 1], [1, 2], [0, 2]], 3)
        res_tri = engine.verify_ramsey_3_k_graph(k3, 3, 4)
        self.assertFalse(res_tri["valid"])
        self.assertEqual(res_tri["reason"], "contains_triangle")

        empty4 = [0, 0, 0, 0]
        res_ind = engine.verify_ramsey_3_k_graph(empty4, 4, 4)
        self.assertFalse(res_ind["valid"])
        self.assertEqual(res_ind["alpha"], 4)

        c5 = engine.make_circulant_graph(5, [1])
        res_c5 = engine.verify_ramsey_3_k_graph(c5, 5, 3)
        self.assertTrue(res_c5["valid"])
        self.assertEqual(res_c5["alpha"], 2)

    def test_witness_json_ramsey_baselines_and_circulant_nonexistence(self) -> None:
        data_path = ROOT / "data" / "shannon_c7_5_ramsey_r3_10_witnesses.json"
        bundle = json.loads(data_path.read_text(encoding="utf-8"))
        r = bundle["ramsey_r3_10"]

        b35 = r["verified_baselines"]["r3_9_n35_circulant"]
        v35 = engine.verify_ramsey_3_k_graph(engine.edges_to_masks(b35["edges"], 35), 35, 9)
        self.assertTrue(v35["valid"])
        self.assertEqual(v35["alpha"], 8)
        self.assertEqual(v35["sha256"], b35["verification"]["sha256"])

        b38 = r["verified_baselines"]["r3_10_n38_circulant"]
        v38 = engine.verify_ramsey_3_k_graph(engine.edges_to_masks(b38["edges"], 38), 38, 10)
        self.assertTrue(v38["valid"])
        self.assertEqual(v38["alpha"], 9)
        self.assertEqual(v38["sha256"], b38["verification"]["sha256"])

        c40 = engine.exhaust_tf_circulants(40, k=10, min_diff_count=4)
        self.assertFalse(c40["witness_exists"])
        self.assertEqual(c40["tested_tf_circulants"], 3590)

    def test_order40_abelian_cayley_nonexistence_z40_and_z20xz2(self) -> None:
        z40 = engine.exhaust_tf_cayley_group_40("Z40", k=10, min_deg=4, max_deg=9)
        self.assertFalse(z40["witness_exists"])
        self.assertEqual(z40["tested_tf_cayley_graphs"], 2882)

        z20 = engine.exhaust_tf_cayley_group_40("Z20xZ2", k=10, min_deg=4, max_deg=9)
        self.assertFalse(z20["witness_exists"])
        self.assertEqual(z20["tested_tf_cayley_graphs"], 5600)

    @unittest.skipUnless(engine.HAS_ORTOOLS, "ortools not installed")
    def test_cpsat_cegar_exact_r3_4(self) -> None:
        res8 = engine.cpsat_cegar_ramsey_3_k(8, 4, max_rounds=20, time_per_round_s=5.0)
        self.assertEqual(res8["status"], "SAT_WITNESS")
        self.assertTrue(res8["verification"]["valid"])

        res9 = engine.cpsat_cegar_ramsey_3_k(9, 4, max_rounds=40, time_per_round_s=5.0)
        self.assertEqual(res9["status"], "UNSAT")

    @unittest.skipUnless(shutil.which("gcc") is not None, "gcc not installed")
    def test_c99_accelerator_compiles_and_runs_smoke(self) -> None:
        with tempfile.TemporaryDirectory(dir=ROOT) as td:
            exe = engine.compile_c_ramsey_binary(Path(td))
            self.assertIsNotNone(exe)
            out = subprocess.check_output([str(exe), "40", "200", "7"], text=True)
            rec = json.loads(out)
            self.assertEqual(rec["n"], 40)
            self.assertEqual(rec["steps"], 200)
            self.assertIn("best_energy", rec)


class TestColabNotebook(unittest.TestCase):
    def test_notebook_json_and_python_syntax(self) -> None:
        nb_path = ROOT / "notebooks" / "colab_shannon_c7_5_and_ramsey_r3_10_search.ipynb"
        nb = json.loads(nb_path.read_text(encoding="utf-8"))
        self.assertEqual(nb["nbformat"], 4)
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        self.assertGreaterEqual(len(code_cells), 5)
        for cell in code_cells:
            ast.parse("".join(cell["source"]))


if __name__ == "__main__":
    unittest.main()
