# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit tests for Shannon C_7^5 / C_7^10 and Ramsey R(3,10) engine (v2.0.0).

Runs cleanly under bare Python 3.12 stdlib (ProofGate Portfolio CI) as well as
with optional OR-Tools CP-SAT and gcc -O3 C99 accelerators.
"""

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


class TestShannonC7Power5And10(unittest.TestCase):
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

    def test_witness_json_c7_5_and_vendi_archive_and_c7_10_iai(self) -> None:
        data_path = ROOT / "data" / "shannon_c7_5_ramsey_r3_10_witnesses.json"
        bundle = json.loads(data_path.read_text(encoding="utf-8"))
        c7 = bundle["shannon_c7_5"]
        ver = engine.verify_c7_5_independent_set(c7["codewords"])
        self.assertTrue(ver["valid"])
        self.assertGreaterEqual(ver["size"], 367)
        self.assertEqual(ver["sha256"], c7["verification"]["sha256"])

        # Vendi archive: empty archive raises ValueError cleanly (no ZeroDivisionError)
        with self.assertRaises(ValueError):
            engine.compute_vendi_diversity_metrics([])

        vendi = engine.generate_vendi_diverse_c7_5_archive(target_count=4)
        self.assertEqual(vendi["metrics"]["archive_size"], 4)
        self.assertEqual(vendi["metrics"]["distinct_l1_spectra"], 4)
        self.assertTrue(vendi["metrics"]["pairwise_aut_nonisomorphic"])
        self.assertGreater(vendi["metrics"]["vendi_q1_schur_l1"], 1.1)

        # IaI Punctured-Product CC(10, 7, 134753) reconstruction & exhaustive verification
        c10 = engine.construct_iai_c7_10_134753()
        self.assertEqual(len(c10), 134753)
        ver10 = engine.verify_c7_10_independent_set(c10, use_c99_if_available=True)
        self.assertTrue(ver10["valid"])
        self.assertEqual(ver10["conflicts"], 0)
        self.assertEqual(ver10["duplicates"], 0)
        self.assertEqual(
            ver10["sha256"],
            c7["iai_punctured_product_c7_10"]["verification"]["sha256"],
        )
        self.assertGreater(ver10["theta_lower_bound"], 3.2580207)

    @unittest.skipUnless(engine.HAS_ORTOOLS, "ortools not installed")
    def test_cpsat_lns_and_quotient_tube_cuts(self) -> None:
        data_path = ROOT / "data" / "shannon_c7_5_ramsey_r3_10_witnesses.json"
        bundle = json.loads(data_path.read_text(encoding="utf-8"))
        cur_ids = [engine.tuple_to_id_c7_5(w) for w in bundle["shannon_c7_5"]["codewords"]]
        g = engine.C7Power5Graph()
        pw = engine.cpsat_lns_step_c7_5(g, cur_ids, destroy_k=28, time_limit_s=2.5, seed=132)
        bx = engine.cpsat_box_clique_lns_step_c7_5(
            g, cur_ids, destroy_k=28, time_limit_s=2.5, seed=132, destroy_mode="l1_ball"
        )
        self.assertEqual(pw["candidates"], bx["candidates"])
        self.assertLess(bx["box_cliques"], pw["conflict_edges"])
        self.assertGreaterEqual(bx["quotient_tube_cuts"], 1)
        self.assertGreaterEqual(bx["new_size"], len(cur_ids))
        ver = engine.verify_c7_5_independent_set(
            [list(engine.id_to_tuple_c7_5(v)) for v in bx["ids"]]
        )
        self.assertTrue(ver["valid"])


class TestRamseyR310AndAll14Cayley(unittest.TestCase):
    def test_verifier_and_incremental_delta_bk_exactness(self) -> None:
        k3 = engine.edges_to_masks([[0, 1], [1, 2], [0, 2]], 3)
        res_tri = engine.verify_ramsey_3_k_graph(k3, 3, 4)
        self.assertFalse(res_tri["valid"])
        self.assertEqual(res_tri["reason"], "contains_triangle")

        c5 = engine.make_circulant_graph(5, [1])
        res_c5 = engine.verify_ramsey_3_k_graph(c5, 5, 3)
        self.assertTrue(res_c5["valid"])
        self.assertEqual(res_c5["alpha"], 2)

        # Verify Incremental Delta-BK matches exact difference of full k-indset count
        masks39 = list(engine.N39_TF_I10_EQ_4_MASKS)
        base_i10 = engine.count_exact_k_indsets(masks39, 39, 10)
        self.assertEqual(base_i10, 4)
        self.assertEqual(engine.count_triangles_masks(masks39, 39), 0)
        for u, v in [(28, 38), (0, 1), (4, 8)]:
            delta = engine.delta_indep_k_pair(masks39, 39, u, v, k=10)
            toggled = list(masks39)
            had = (toggled[u] >> v) & 1
            toggled[u] ^= 1 << v
            toggled[v] ^= 1 << u
            after_i10 = engine.count_exact_k_indsets(toggled, 39, 10)
            expected = (base_i10 + delta) if had else (base_i10 - delta)
            self.assertEqual(after_i10, expected)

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

    def test_all_14_order40_group_axioms_and_cayley_counts(self) -> None:
        inv_recs = engine.verify_all_14_order40_group_invariants()
        self.assertEqual(len(inv_recs), 14)

        z40 = engine.exhaust_tf_cayley_group_40("Z40", k=10, min_deg=4, max_deg=9)
        self.assertFalse(z40["witness_exists"])
        self.assertEqual(z40["tested_tf_cayley_graphs"], 2882)

        dic10 = engine.exhaust_tf_cayley_group_40("Dic10", k=10, min_deg=4, max_deg=9)
        self.assertFalse(dic10["witness_exists"])
        self.assertEqual(dic10["tested_tf_cayley_graphs"], 2736)

        q8z5 = engine.exhaust_tf_cayley_group_40("Q8xZ5", k=10, min_deg=4, max_deg=9)
        self.assertFalse(q8z5["witness_exists"])
        self.assertEqual(q8z5["tested_tf_cayley_graphs"], 2592)

        data_path = ROOT / "data" / "shannon_c7_5_ramsey_r3_10_witnesses.json"
        bundle = json.loads(data_path.read_text(encoding="utf-8"))
        cay = bundle["ramsey_r3_10"]["cayley_order40_nonexistence_certificates"]
        self.assertEqual(cay["groups_scanned"], 14)
        self.assertEqual(cay["total_tested_tf_cayley_order40"], 2103338)
        self.assertFalse(cay["any_witness_exists"])

    @unittest.skipUnless(engine.HAS_ORTOOLS, "ortools not installed")
    def test_cpsat_cegar_exact_r3_4(self) -> None:
        res8 = engine.cpsat_cegar_ramsey_3_k(8, 4, max_rounds=20, time_per_round_s=5.0)
        self.assertEqual(res8["status"], "SAT_WITNESS")
        self.assertTrue(res8["verification"]["valid"])

        res9 = engine.cpsat_cegar_ramsey_3_k(9, 4, max_rounds=40, time_per_round_s=5.0)
        self.assertEqual(res9["status"], "UNSAT")

    @unittest.skipUnless(shutil.which("gcc") is not None, "gcc not installed")
    def test_c99_accelerator_compiles_and_runs_smoke(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            exe = engine.compile_c_ramsey_binary(Path(td))
            self.assertIsNotNone(exe)
            res = subprocess.run(
                [str(exe), "40", "200", "7", "2.0"],
                check=True,
                capture_output=True,
                text=True,
            )
            rec = json.loads(res.stdout)
            self.assertEqual(rec["n"], 40)
            self.assertEqual(rec["steps"], 200)
            self.assertIn("best_energy", rec)


class TestColabNotebookAndLeanHygiene(unittest.TestCase):
    def test_notebook_json_and_python_ast_and_zero_chr36(self) -> None:
        nb_path = ROOT / "notebooks" / "colab_shannon_c7_5_and_ramsey_r3_10_search.ipynb"
        raw_nb = nb_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw_nb)
        nb = json.loads(raw_nb)
        self.assertEqual(nb["nbformat"], 4)
        code_cells = [c for c in nb["cells"] if c["cell_type"] == "code"]
        self.assertGreaterEqual(len(code_cells), 5)
        for cell in code_cells:
            ast.parse("".join(cell["source"]))

        lean_path = ROOT / "formal" / "ShannonC7RamseyR310Soundness.lean"
        raw_lean = lean_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw_lean)
        self.assertNotIn("sorry", [tok for tok in raw_lean.split() if tok == "sorry"])



class TestV3ValidTupleAndTrueR39Archive(unittest.TestCase):
    def test_valid_tuple_322_and_c7_200_trajectory(self) -> None:
        data_path = ROOT / "data" / "shannon_c7_5_ramsey_r3_10_witnesses.json"
        bundle = json.loads(data_path.read_text(encoding="utf-8"))
        self.assertEqual(bundle["schema_version"], "3.0.0")

        vt = engine.load_canonical_c7_5_valid_tuple_322()
        ver = engine.verify_c7_5_valid_tuple(
            vt["i_codewords"], vt["s_subset"], vt["f0_map"], vt["f1_map"], vt["x_codewords"]
        )
        self.assertTrue(ver["valid"])
        self.assertEqual(ver["profile"], [367, 8, 367, 322])
        self.assertEqual(ver["h_count"], 26)
        self.assertEqual(ver["v_count"], 19)

        c10_star = engine.construct_valid_tuple_c7_10_star_square(vt)
        self.assertEqual(len(c10_star), 134753)
        ver10 = engine.verify_c7_10_independent_set(c10_star, use_c99_if_available=True)
        self.assertTrue(ver10["valid"])
        self.assertEqual(ver10["conflicts"], 0)

        traj = engine.compute_c7_200_valid_tuple_trajectory((367, 8, 367, 322))
        self.assertTrue(traj["c7_200_theta_exact_18dp"].startswith("3.258805369885"))
        self.assertTrue(traj["steps"][-1]["strictly_beats_gao_321"])

    def test_12_true_r3_10_n39_witnesses_and_graph6_and_1pt_extensions(self) -> None:
        data_path = ROOT / "data" / "shannon_c7_5_ramsey_r3_10_witnesses.json"
        bundle = json.loads(data_path.read_text(encoding="utf-8"))
        arch = bundle["ramsey_r3_10"]["r3_10_n39_true_witness_vendi_archive"]
        self.assertEqual(len(arch["witnesses"]), 12)
        self.assertEqual(arch["total_one_vertex_n40_extensions_checked"], 20527)
        self.assertFalse(arch["any_one_vertex_n40_extension_valid"])

        seen_sha = set()
        for rec in arch["witnesses"]:
            n_dec, masks_dec = engine.graph6_to_adj_masks(rec["graph6"])
            self.assertEqual(n_dec, 39)
            self.assertEqual(masks_dec, rec["adj_masks"])
            ver = engine.verify_ramsey_3_k_graph(masks_dec, 39, 10)
            self.assertTrue(ver["valid"])
            self.assertEqual(ver["triangles"], 0)
            self.assertEqual(ver["alpha"], 9)
            seen_sha.add(ver["sha256"])
        self.assertEqual(len(seen_sha), 12)

        vendi = engine.compute_r39_vendi_diversity_metrics(engine.R3_10_N39_TRUE_WITNESS_ARCHIVE_MASKS)
        self.assertEqual(vendi["archive_size"], 12)
        self.assertEqual(vendi["distinct_edge_counts"], 11)
        self.assertGreater(vendi["vendi_q1_rbf_schoenberg"], 2.0)

        ext0 = engine.exhaust_one_vertex_n40_extensions(engine.R3_10_N39_TRUE_WITNESS_ARCHIVE_MASKS[0])
        self.assertEqual(ext0["candidates_checked"], 9)
        self.assertEqual(ext0["valid_n40_extensions"], 0)

    @unittest.skipUnless(engine.HAS_ORTOOLS, "ortools not installed")
    def test_cpsat_c4_g35_synthesizer_and_valid_tuple_lns(self) -> None:
        syn = engine.cpsat_synthesize_c4_g35_r39(target_cross_edges=28, time_limit_s=5.0, hint_adj39=engine.R3_10_N39_TRUE_WITNESS_ARCHIVE_MASKS[0])
        self.assertTrue(syn["valid"])
        self.assertEqual(syn["verification"]["num_edges"], 172)

        g = engine.C7Power5Graph()
        r_tuples = list(engine.load_polak_schrijver_r367_ordered())
        x_fiber = [((2 - w[1]) % 7, w[3], w[0], (2 - w[2]) % 7, w[4]) for w in r_tuples]
        x_fiber[267] = (1, 5, 6, 3, 5)
        x_ids = list(engine.VALID_TUPLE_322_X_IDS)
        opt = engine.cpsat_optimize_valid_tuple_x_c7_5(g, x_ids, destroy_limit=60, time_limit_s=2.5)
        self.assertEqual(opt["d1"], 322)


if __name__ == "__main__":
    unittest.main()
