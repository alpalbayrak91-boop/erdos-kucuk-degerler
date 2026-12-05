import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import k10_geodetic_chord_neon_verify_n18 as mod


class TestGeodeticChordNeonVerifyN18(unittest.TestCase):
    def test_beyer_hedetniemi_a000081(self) -> None:
        for m, expected in mod.A000081.items():
            self.assertEqual(len(mod.beyer_hedetniemi_rooted(m)), expected)

    def test_bruteforce_n3_to_n8(self) -> None:
        chords, mismatches = mod.verify_bruteforce(8)
        self.assertEqual(chords, 733)
        self.assertEqual(mismatches, 0)

    def test_census_n3_to_n13(self) -> None:
        res = mod.run_census(13)
        self.assertEqual(res["hi_mismatches"], 0)
        self.assertEqual(res["nodrop_mismatches"], 0)
        rows = res["rows"]
        self.assertEqual(
            [r["D2"] for r in rows],
            [0, 0, 0, 0, 0, 1, 3, 16, 55, 189, 580],
        )
        self.assertEqual(
            [r["D1only"] for r in rows],
            [0, 0, 1, 4, 8, 20, 41, 87, 177, 360, 716],
        )
        self.assertEqual(
            [r["NoDrop"] for r in rows],
            [1, 2, 2, 2, 3, 2, 3, 3, 3, 2, 5],
        )
        self.assertEqual(
            [r["F_geo"] for r in rows],
            [0, 1, 1, 2, 2, 4, 5, 10, 14, 26, 42],
        )
        for r in rows:
            self.assertEqual(r["D2"] + r["D1only"] + r["NoDrop"], r["trees"])
            self.assertEqual(r["F_geo"] + r["B_geo"], r["trees"])


if __name__ == "__main__":
    unittest.main()
