"""Unit tests for KONU-12 Ultra-2 Dalga-26 suite."""

from __future__ import annotations

import ast
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import konu12_ultra2_tastetwin_srst_salinity_bispectrum_aksak_lindy_suite as suite


class TestKonu12Dalga26Suite(unittest.TestCase):
    def test_01_ast_hygiene_zero_assert_zero_dollar_zero_hostpath(self) -> None:
        tool_file = ROOT / "tools" / "konu12_ultra2_tastetwin_srst_salinity_bispectrum_aksak_lindy_suite.py"
        lean_file = ROOT / "formal" / "Konu12TasteTwinSrstSalinityBispectrumAksakLindySoundness.lean"
        this_file = pathlib.Path(__file__).resolve()
        src_tool = tool_file.read_text(encoding="utf-8")
        tree = ast.parse(src_tool)
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)
        for fp in (tool_file, lean_file, this_file):
            txt = fp.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
            self.assertNotIn("/" + "home" + "/", txt)

    def test_02_tastetwin_weight_dynamic_range_cap(self) -> None:
        self.assertEqual(suite.tastetwin_discriminative_weight(0.0, 500, 500), 1.00)
        self.assertEqual(suite.tastetwin_discriminative_weight(2.0, 0, 500), 1.50)

    def test_03_tastetwin_canon_conformist_vs_srst_recovery(self) -> None:
        res = suite.verify_pillar1_tastetwin_srst()
        tt_c, tt_t = res["tt_conformist_vs_truetwin"]
        sr_c, sr_t = res["srst_conformist_vs_truetwin"]
        self.assertGreater(tt_c, tt_t)
        self.assertEqual(sr_c, 50.0)
        self.assertGreater(sr_t, 75.0)

    def test_04_tastetwin_veto_blind_single_max_vs_srst_consensus(self) -> None:
        res = suite.verify_pillar1_tastetwin_srst()
        tt_a, tt_b = res["tt_polarizing_vs_unanimous"]
        sr_a, sr_b = res["srst_polarizing_vs_unanimous"]
        self.assertEqual((tt_a, tt_b), (86, 77))
        self.assertGreater(sr_b, sr_a)

    def test_05_movielens_100k_pareto_metrics(self) -> None:
        ml = suite.MOVIELENS_100K_BENCHMARK_SUMMARY
        self.assertGreater(ml["srst_heldout_residual_gain"], ml["tt_heldout_residual_gain"])
        self.assertLess(ml["srst_twin_veto_leak_pct"], 0.1)
        self.assertGreater(ml["srst_niche_outside_top50_pct"], ml["tt_niche_outside_top50_pct"])

    def test_06_maas_hoffman_concave_jensen_and_lethal_kink(self) -> None:
        p2 = suite.verify_pillar2_salinity_counterexamples()
        b_ks, s_ks = p2["concave_jensen_ks_blend_vs_seg"]
        self.assertGreater(b_ks, s_ks)
        k_seg, k_bl = p2["lethal_kink_ks_seg_vs_blend"]
        self.assertGreater(k_seg, 0.39)
        self.assertEqual(k_bl, 0.0)

    def test_07_zn_live_orbit_and_forte_12tet_census(self) -> None:
        orb12, zm12, zc12 = suite.enumerate_zn_z_stats_small(12)
        self.assertEqual((orb12, zm12, zc12), (129, 19, 38))
        self.assertNotEqual(orb12, 112)

    def test_08_z18_z21_z24_bispectrum_hierarchy(self) -> None:
        p3 = suite.verify_pillar3_bispectrum()
        self.assertLess(p3["n18_max_re_diff"], 1e-10)
        self.assertLess(p3["n21_max_re_diff"], 1e-10)
        self.assertLess(p3["n24_max_complex_diff"], 1e-10)
        self.assertEqual(p3["n24_four_runs"], (4, 3))

    def test_09_zn_non_monotone_reb_and_n24_dirb(self) -> None:
        reb = suite.ZN_EXACT_CENSUS_6_TO_24["reb_pairs"]
        dirb = suite.ZN_EXACT_CENSUS_6_TO_24["dirb_pairs"]
        self.assertEqual(reb[18 - 6 : 25 - 6], [4, 0, 6, 1, 0, 0, 55])
        self.assertEqual(dirb[24 - 6], 6)
        self.assertEqual(sum(dirb[: 24 - 6]), 0)

    def test_10_lambda9_unique_max_pulse_geodesic(self) -> None:
        p4 = suite.verify_pillar4_lucas_aksak()
        self.assertEqual(p4["lambda9_total_geodesics"], 1385)
        self.assertEqual(p4["lambda9_unique_w3_geodesics"], 1)

    def test_11_aksak_flip_graph_eulerian_perrin_padovan(self) -> None:
        st9 = suite.analyze_aksak_flip_graph(9)
        self.assertEqual(st9, {"n": 9, "vertices": 12, "edges": 9, "components": 4, "all_even": True})
        p4 = suite.verify_pillar4_lucas_aksak()
        self.assertEqual(p4["aksak_edges_5_to_15"], [5, 0, 7, 8, 9, 20, 22, 36, 52, 70, 105])

    def test_12_openlibrary_simpson_collapse_and_lindy_suppressor(self) -> None:
        p5 = suite.verify_pillar5_openlibrary_lindy()
        self.assertLess(p5["pooled_p"], 0.01)
        self.assertGreater(p5["prose_only_p"], 0.05)
        self.assertGreater(p5["partial_lindy_rho"], p5["raw_lindy_rho"])


if __name__ == "__main__":
    unittest.main()
