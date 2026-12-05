import unittest
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import k10_geodetic_chord_dichotomy_verifier as mod


class TestGeodeticChordDichotomy(unittest.TestCase):
    def test_bruteforce_matches_formula_n3_to_n8(self) -> None:
        chords, mismatches = mod.verify_bruteforce_vs_formula(8)
        self.assertGreater(chords, 500)
        self.assertEqual(mismatches, 0)

    def test_census_n3_to_n12_exact_sequences(self) -> None:
        res = mod.run_census(12, 12)
        self.assertEqual(res["hi_mismatches"], 0)
        self.assertEqual(res["nodrop_mismatches"], 0)
        rows = res["rows"]
        self.assertEqual([r["F_geo"] for r in rows], [0, 1, 1, 2, 2, 4, 5, 10, 14, 26])
        self.assertEqual([r["D2"] for r in rows], [0, 0, 0, 0, 0, 1, 3, 16, 55, 189])
        self.assertEqual([r["NoDrop"] for r in rows], [1, 2, 2, 2, 3, 2, 3, 3, 3, 2])
        self.assertEqual([r["D1only"] for r in rows], [0, 0, 1, 4, 8, 20, 41, 87, 177, 360])
        for r in rows:
            self.assertEqual(r["NoDrop"] + r["D1only"] + r["D2"], r["trees"])
            self.assertEqual(r["F_geo"] + r["B_geo"], r["trees"])

    def test_fast_d2_matches_full_analyzer_n3_to_n11(self) -> None:
        rooted = mod.gen_rooted_by_size(5)
        for n in range(3, 12):
            for adj in mod.gen_free_trees_centroid(n, rooted):
                _, _, _, _, full_d2 = mod.analyze_tree_all_chords(adj)
                fast_d2 = mod.has_drop2_fast(adj)
                self.assertEqual(full_d2, fast_d2)


if __name__ == "__main__":
    unittest.main()
