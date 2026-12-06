#!/usr/bin/env python3
"""Unit test suite for KONU-12 ultra-2 Dalga 4 (SymbTr Heterophony, Satantango & Prism Percolation)."""

from __future__ import annotations

import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1] / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import konu12_ultra2_symbtr_hairpin_prism_suite as d4


class TestKonu12Ultra2SymbTrHairpinPrismSuite(unittest.TestCase):
    def test_01_symbtr_60score_universal_ao6_ordering_and_register_asymmetry(self) -> None:
        res = d4.evaluate_symbtr_heterophonic_ensembles()
        self.assertEqual(res["total_notes"], 23010)
        self.assertEqual(res["total_divergent_notes"], 1764)
        mks = res["makams"]
        self.assertEqual(len(mks), 6)
        for mk, row in mks.items():
            self.assertLess(row["AO6"], row["OO6"], f"AO6 < OO6 failed on {mk}")
            self.assertLess(row["OO6"], row["OA6"], f"OO6 < OA6 failed on {mk}")
            self.assertLess(row["OA6"], row["AA6"], f"OA6 < AA6 failed on {mk}")
        # Segah/Buselik/Hicaz/Ussak asymmetry (~30%) strictly exceeds Rast (~18.4%):
        self.assertGreater(mks["segah"]["ao_vs_oa_reduction_pct"], 31.0)
        self.assertLess(mks["rast"]["ao_vs_oa_reduction_pct"], 19.0)

    def test_02_symbtr_saba_and_ussak_seyir_pitch_bifurcation_vendi_jump(self) -> None:
        res = d4.evaluate_symbtr_heterophonic_ensembles()
        mks = res["makams"]
        self.assertGreater(mks["saba"]["vs2_gain_pct"], 11.5)
        self.assertGreater(mks["ussak"]["vs2_gain_pct"], 6.5)
        self.assertAlmostEqual(mks["buselik"]["vs2_gain_pct"], 0.0, places=4)
        # Exact millisecond conservation of Saba AE+8 (260,786 ms) -> Koma53 {+7, +8}:
        saba = d4.SYMBTR_60_SNAPSHOT["saba"]
        self.assertEqual(saba["d53"][7] + saba["d53"][8], saba["dae"][8])
        self.assertEqual(saba["d53"][18] + saba["d53"][19], saba["dae"][18])

    def test_03_satantango_folded_arch_isomorphic_to_ladder_vs_memento_hairpin(self) -> None:
        laws = d4.verify_satantango_and_mobius_laws()["satantango_vs_memento"]
        # Satantango m=6 (12 chapters): b2 = 4, c2 = 24 vs Memento H_6: b2 = 2, c2 = 38
        row6 = [r for r in laws if r["m"] == 6][0]
        self.assertEqual(row6["satantango_b2"], 4)
        self.assertEqual(row6["satantango_c2"], 24)
        self.assertEqual(row6["memento_b2"], 2)
        self.assertEqual(row6["memento_c2"], 38)
        # Verify F_m c2 matches ladder closed forms [2, 10, 8, 48, 24, 176] for m=2..7:
        self.assertEqual([r["satantango_c2"] for r in laws], [2, 10, 8, 48, 24, 176])

    def test_04_mobius_ladder_and_prism_exact_equinumerosity(self) -> None:
        mob = d4.verify_satantango_and_mobius_laws()["mobius_vs_prism2"]
        for r in mob:
            self.assertEqual(r["c2_mobius"], r["c2_prism2"], f"Mismatch at n={r['n']}")
        self.assertEqual([r["c2_mobius"] for r in mob], [6, 32, 20, 132, 56, 448, 144, 1360])

    def test_05_prism3_live_bitparallel_and_even_n14_breakout(self) -> None:
        for n in range(3, 9):
            b_live, c_live = d4.solve_prism3_bitparallel(n)
            b_exp, c_exp = d4.PRISM3_EXACT_N3_TO_14[n]
            self.assertEqual((b_live, c_live), (b_exp, c_exp))
        # Verify 5-term even formula ((4k+49)*3^(k-2) - 6*2^k)//3 matches k=2..6 and breaks by -56 at k=7 (n=14):
        for k in range(2, 7):
            n = 2 * k
            q_model = ((4 * k + 49) * (3 ** (k - 2)) - 6 * (1 << k)) // 3
            self.assertEqual(n * q_model, d4.PRISM3_EXACT_N3_TO_14[n][1])
        q7_model = ((4 * 7 + 49) * (3 ** 5) - 6 * (1 << 7)) // 3
        self.assertEqual(14 * q7_model - d4.PRISM3_EXACT_N3_TO_14[14][1], 56)

    def test_06_zero_chr36_hygiene_across_dalga4_files(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        targets = [
            root / "formal" / "Konu12SymbTrMakamHairpinPrismPercolation.lean",
            root / "tools" / "konu12_ultra2_symbtr_hairpin_prism_suite.py",
            pathlib.Path(__file__).resolve(),
        ]
        for p in targets:
            self.assertEqual(p.read_bytes().count(b"\x24"), 0, f"chr(36) found in {p}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
