#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit and Adversarial Mutation Tests for tools/b2_gp_p5_p11_coi0_referee_20261208.py.
Zero ASCII-36 bytes, 0.0000 USD.
"""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path("/home/alp/workspace/agent-hub/projects")
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools import b2_gp_p5_p11_coi0_referee_20261208 as ref


class TestB2GpP5P11Coi0Referee(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.bin_path = ref.ensure_coi0_cpp_rup_binary()
        # Run fast end-to-end referee once for shared structural assertions
        cls.fast_report = ref.run_full_referee(verify_heavy_lrat=False, out_json=None)

    def test_01_zero_chr36_and_zero_ast_assert_hygiene(self) -> None:
        ref_path = Path(ref.__file__).resolve()
        test_path = Path(__file__).resolve()
        h_ref = ref.self_hygiene_check(ref_path)
        self.assertEqual(h_ref["chr36_count"], 0)
        self.assertEqual(h_ref["ast_assert_count"], 0)
        self.assertNotIn(36, test_path.read_bytes())

    def test_02_gp_n2_girth_classification_and_closed_form_band(self) -> None:
        for n in range(5, 35):
            adj = ref.build_gp_graph(n, 2)
            self.assertTrue(ref.is_connected_regular(adj, 3))
            g = ref.compute_bfs_girth(adj)
            if n == 6:
                self.assertEqual(g, 3)
            elif n == 8:
                self.assertEqual(g, 4)
            else:
                self.assertEqual(g, 5)
            w = ref.gp_n2_closed_form_witness(n)
            expected = 5 if n in (5, 6) else (6 if n in (7, 8) else (n // 2 + 3))
            self.assertEqual(len(w), expected)
            self.assertEqual(len(set(w)), expected)
            sim = ref.dual_verify_graph_witness(adj, w)
            self.assertTrue(sim["full_burn"])

    def test_03_gp14_and_gp15_lean_witness_traces_and_cnf_reconstruction(self) -> None:
        a1 = self.fast_report["objective_A1_gp_n2"]
        self.assertEqual(a1["gp14_lean_witness_trace"], [1, 2, 4, 7, 8, 9, 13, 16, 21, 28])
        self.assertEqual(a1["gp15_lean_witness_trace"][-2:], [25, 30])
        self.assertTrue(a1["heavy_gp14_gp15_t9_lrat"]["GP(14,2)_T9"]["reconstructed_cnf_exact_match"])
        self.assertTrue(a1["heavy_gp14_gp15_t9_lrat"]["GP(15,2)_T9"]["reconstructed_cnf_exact_match"])
        self.assertEqual(a1["saat19_43_lrat_verified"], 43)
        self.assertEqual(a1["saat19_43_total_rup_steps"], 633151)

    def test_04_oeis_a111684_and_a248355_divergences(self) -> None:
        a1 = self.fast_report["objective_A1_gp_n2"]
        a2 = self.fast_report["objective_A2_p5_grid"]
        self.assertEqual(a1["gp_n2_seq_n5_to_24"], [5, 5, 6, 6, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15])
        self.assertEqual(a1["oeis_a111684_split_at_n23"]["b2_gp23_2"], 14)
        self.assertEqual(a1["oeis_a111684_split_at_n23"]["a111684_25"], 15)
        self.assertEqual(a2["row_P5_x_P1_to_16"], [4, 5, 6, 7, 8, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14])
        self.assertEqual(a2["oeis_a248355_split_at_n16"]["b2_p5x16"], 14)
        self.assertEqual(a2["oeis_a248355_split_at_n16"]["a248355_16"], 13)

    def test_05_p5_grid_21_pure_rup_lrat_and_p7x9_frontier443(self) -> None:
        a2 = self.fast_report["objective_A2_p5_grid"]
        self.assertEqual(a2["certificates_verified"], 21)
        self.assertEqual(a2["total_rup_add_steps"], 245859)
        self.assertEqual(a2["total_rup_hints"], 24571917)
        self.assertEqual(a2["total_rat_steps"], 0)
        self.assertEqual(a2["p7x9_frontier443_2step_completions"], 0)

    def test_06_c3x13_exact_9_and_p8x10_p9x10_p11x11_bands(self) -> None:
        b = self.fast_report["objective_B_harvest"]
        self.assertEqual(b["C_3xC_13"]["exact_b2"], 9)
        self.assertEqual(b["C_3xC_13"]["t8_rup_steps"], 50228)
        self.assertEqual(b["C_3xC_13"]["t9_trace"], [1, 2, 4, 7, 12, 18, 24, 31, 39])
        self.assertEqual(b["P_8xP_10"]["proved_band"], [12, 13])
        self.assertEqual(b["P_9xP_10"]["proved_band"], [13, 14])
        self.assertEqual(b["P_11xP_11"]["proved_band"], [15, 16])

    def test_07_adversarial_rat_hint_and_broken_rup_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            cnf = tdp / "t.cnf"
            lrat_ok = tdp / "ok.lrat"
            lrat_rat = tdp / "rat.lrat"
            lrat_no_empty = tdp / "noempty.lrat"
            lrat_bad_unit = tdp / "badunit.lrat"
            cnf.write_text("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n", encoding="ascii")
            lrat_ok.write_text("5 2 0 1 2 0\n6 0 5 3 4 0\n", encoding="ascii")
            lrat_rat.write_text("5 2 0 -1 2 0\n6 0 5 3 4 0\n", encoding="ascii")
            lrat_no_empty.write_text("5 2 0 1 2 0\n", encoding="ascii")
            lrat_bad_unit.write_text("5 2 0 1 0\n6 0 5 3 4 0\n", encoding="ascii")

            c_ok = ref.verify_lrat_pure_rup_cpp(self.bin_path, cnf, lrat_ok)
            p_ok = ref.verify_lrat_pure_rup_python(cnf, lrat_ok)
            self.assertEqual(c_ok["add_steps"], 2)
            self.assertEqual(p_ok["add_steps"], 2)

            for bad in (lrat_rat, lrat_no_empty, lrat_bad_unit):
                with self.assertRaises(ValueError):
                    ref.verify_lrat_pure_rup_cpp(self.bin_path, cnf, bad)
                with self.assertRaises(ValueError):
                    ref.verify_lrat_pure_rup_python(cnf, bad)

    def test_08_adversarial_truncated_witness_rejected(self) -> None:
        adj = ref.build_gp_graph(15, 2)
        w = ref.gp_n2_closed_form_witness(15)
        with self.assertRaises(ValueError):
            ref.dual_verify_graph_witness(adj, w[:-1])


if __name__ == "__main__":
    unittest.main(verbosity=2)
