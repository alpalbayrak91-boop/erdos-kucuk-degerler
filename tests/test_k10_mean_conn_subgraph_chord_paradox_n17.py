import json
from pathlib import Path
import unittest

from tools.k10_mean_conn_subgraph_chord_paradox import (
    run_census,
    unlabeled_free_trees,
)


class TestAantiExtensionN18(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(__file__).resolve().parents[1]
        self.json_path = self.root / "results" / "k10_a_anti_n3_18_census.json"
        self.bfile_path = self.root / "results" / "b_a_anti_n3_18.txt"
        self.data = json.loads(self.json_path.read_text(encoding="utf-8"))

    def test_bfile_matches_json_sequence(self) -> None:
        lines = [ln.strip() for ln in self.bfile_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        parsed = [tuple(map(int, ln.split())) for ln in lines]
        expected = [(r["n"], r["strictly_anti_monotone"]) for r in self.data["rows"]]
        self.assertEqual(parsed, expected)
        self.assertEqual(
            self.data["strictly_anti_monotone_seq"],
            [0, 1, 1, 1, 2, 3, 3, 6, 8, 14, 21, 36, 63, 109, 197, 377],
        )

    def test_oeis_a000055_and_chord_sum_invariants(self) -> None:
        a000055 = {
            3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106,
            11: 235, 12: 551, 13: 1301, 14: 3159, 15: 7741,
            16: 19320, 17: 48629, 18: 123867,
        }
        for row in self.data["rows"]:
            n = row["n"]
            self.assertEqual(row["trees"], a000055[n])
            self.assertEqual(row["monotone_trees"], 1)
            self.assertEqual(row["monotone_trees"] + row["has_paradox_trees"], row["trees"])
            chords_per_tree = n * (n - 1) // 2 - (n - 1)
            self.assertEqual(
                row["total_dec_chords"] + row["total_inc_chords"] + row["total_eq_chords"],
                row["trees"] * chords_per_tree,
            )

    def test_python_parity_n3_to_n11_against_json(self) -> None:
        py_res = run_census(3, 11)
        for py_row, j_row in zip(py_res["rows"], self.data["rows"][:9]):
            for key in (
                "n", "trees", "monotone_trees", "has_paradox_trees",
                "strictly_anti_monotone", "has_neutral_trees",
                "total_dec_chords", "total_inc_chords", "total_eq_chords",
            ):
                self.assertEqual(py_row[key], j_row[key])

    def test_python_tree_count_n16(self) -> None:
        self.assertEqual(len(unlabeled_free_trees(16)), 19320)


if __name__ == "__main__":
    unittest.main()
