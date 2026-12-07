#!/usr/bin/env python3
"""
Unit tests for k10_geodetic_chord_carbon_coi0_n21.py and Konu10GeodeticChordLinearCharacterization.lean.

Zero dollar characters and zero bare assert statements.
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import unittest

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

import tools.k10_geodetic_chord_carbon_coi0_n21 as geo


class TestGeodeticChordCarbonCoi0(unittest.TestCase):
    def test_engine1_2n_vs_closed_form_all_chords_n3_to_8(self) -> None:
        cat = geo.RootedCatalog(4)
        for n in range(3, 9):
            trees = cat.generate_free_trees(n)
            self.assertEqual(len(trees), geo.EXPECTED_A000055_3_TO_21[n])
            for edges in trees:
                edge_set = {(u, v) if u < v else (v, u) for u, v in edges}
                g_tree_bf = geo.brute_force_2n_geodetic(n, edges)
                for u in range(n):
                    for v in range(u + 1, n):
                        if (u, v) in edge_set:
                            continue
                        g_uni_bf = geo.brute_force_2n_geodetic(n, edges + [(u, v)])
                        g_uni_cf, g_tree_cf = geo.closed_form_unicyclic_geodetic(n, edges, u, v)
                        self.assertEqual(g_tree_bf, g_tree_cf)
                        self.assertEqual(g_uni_bf, g_uni_cf)
                        delta = g_uni_cf - g_tree_cf
                        self.assertGreaterEqual(delta, -2)
                        self.assertLessEqual(delta, 1)

    def test_minimal_witnesses_and_counterexamples(self) -> None:
        fork5 = [(0, 1), (0, 2), (0, 3), (1, 4)]
        min_d5, max_d5 = geo.chord_scan_tree_extremes(5, fork5)
        self.assertEqual(min_d5, -1)
        self.assertEqual(max_d5, 1)

        dbroom8 = [(0, 1), (1, 4), (4, 5), (0, 2), (0, 3), (5, 6), (5, 7)]
        min_d8, max_d8 = geo.chord_scan_tree_extremes(8, dbroom8)
        self.assertEqual(min_d8, -2)
        self.assertEqual(max_d8, 1)
        g_uni8, g_tree8 = geo.closed_form_unicyclic_geodetic(8, dbroom8, 2, 6)
        self.assertEqual((g_tree8, g_uni8), (4, 2))
        self.assertEqual(geo.brute_force_2n_geodetic(8, dbroom8 + [(2, 6)]), 2)

        ce_nonadj_10 = [(0, 3), (3, 1), (1, 4), (4, 2), (0, 5), (0, 6), (1, 7), (2, 8), (2, 9)]
        min_ce, _ = geo.chord_scan_tree_extremes(10, ce_nonadj_10)
        self.assertEqual(min_ce, -2)

    def test_engine2_chord_scan_vs_engine3_branching_core_n3_to_13(self) -> None:
        cat = geo.RootedCatalog(6)
        fast_res = geo.fast_branching_core_census(13)
        for n in range(3, 14):
            trees = cat.generate_free_trees(n)
            fg = nd = d2 = d1 = 0
            for edges in trees:
                min_d, max_d = geo.chord_scan_tree_extremes(n, edges)
                if max_d <= 0:
                    fg += 1
                if min_d >= 0:
                    nd += 1
                elif min_d == -2:
                    d2 += 1
                else:
                    d1 += 1
            self.assertEqual(fast_res[n]["A000055"], len(trees))
            self.assertEqual(fast_res[n]["F_geo"], fg)
            self.assertEqual(fast_res[n]["NoDrop"], nd)
            self.assertEqual(fast_res[n]["D_2"], d2)
            self.assertEqual(fast_res[n]["D_1_only"], d1)

    def test_full_census_n3_to_21_identities_and_claimed_terms(self) -> None:
        res = geo.fast_branching_core_census(21)
        d2_3_17 = [res[n]["D_2"] for n in range(3, 18)]
        d1_3_17 = [res[n]["D_1_only"] for n in range(3, 18)]
        self.assertEqual(d2_3_17, geo.CLAIMED_D2_3_TO_17)
        self.assertEqual(d1_3_17, geo.CLAIMED_D1_ONLY_3_TO_17)

        for n in range(3, 22):
            row = res[n]
            self.assertEqual(row["A000055"], geo.EXPECTED_A000055_3_TO_21[n])
            self.assertEqual(row["F_geo"], geo.EXPECTED_A000014_3_TO_21[n])
            self.assertEqual(row["NoDrop"], geo.nodrop_closed_form(n))
            self.assertEqual(
                row["NoDrop"] + row["D_2"] + row["D_1_only"],
                row["A000055"],
            )

        self.assertEqual((res[18]["D_2"], res[18]["D_1_only"]), (103783, 20082))
        self.assertEqual((res[19]["D_2"], res[19]["D_1_only"]), (279657, 38293))
        self.assertEqual((res[20]["D_2"], res[20]["D_1_only"]), (750459, 72604))
        self.assertEqual((res[21]["D_2"], res[21]["D_1_only"]), (2007521, 136979))

    def test_source_hygiene_and_lean_file(self) -> None:
        engine_py = ROOT_DIR / "tools" / "k10_geodetic_chord_carbon_coi0_n21.py"
        test_py = Path(__file__).resolve()
        lean_file = ROOT_DIR / "formal" / "Konu10GeodeticChordLinearCharacterization.lean"
        geo.verify_source_hygiene([engine_py, test_py, lean_file])

        lean_text = lean_file.read_text(encoding="utf-8")
        for line in lean_text.splitlines():
            self.assertFalse(line.strip().startswith("import "))

        for cand in (Path("/home/alp/.elan/bin/lean"), Path("/home/spark/.elan/bin/lean")):
            if cand.exists():
                proc = subprocess.run(
                    [str(cand), "--trust=0", "-DwarningAsError=true", str(lean_file)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, msg=proc.stdout + "\n" + proc.stderr)
                self.assertNotIn("sorryAx", proc.stdout)
                self.assertNotIn("ofReduceBool", proc.stdout)
                break


if __name__ == "__main__":
    unittest.main(verbosity=2)
