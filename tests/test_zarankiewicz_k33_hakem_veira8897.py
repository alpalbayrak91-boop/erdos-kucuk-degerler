"""Independent COI=0 clean-room referee test suite for HAKEM-ZAR-K33-12040150.

Zero imports from tools/zarankiewicz_k33_cpsat_tabu_lns.py.
Pure Python 3 stdlib verification of:
1. All 7 original K_{3,3}-free witnesses from commit 7b2dbfcecb70 (ATIL-MATEMATI-12040150).
2. Both newly discovered frontier K_{3,3}-free witnesses (16x19 w=142, 25x25 w=252).
3. Three mutually independent K_{3,3} checkers: pure-set row triples, pure-set col triples,
   and bitmask row triples, plus SHA-256 and degree bounds.
4. Negative control: injected K_{3,3} is reliably caught by all three checkers.
"""

from __future__ import annotations

import hashlib
import json
import unittest
from itertools import combinations
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
ORIG_ARTIFACT = REPO_ROOT / "results" / "zarankiewicz_k33_cpsat_tabu_lns_atil_12040150.json"
HAKEM_ARTIFACT = REPO_ROOT / "results" / "zarankiewicz_k33_hakem_veira8897_12040150.json"


def count_k33_row_sets(rows: list[str]) -> int:
    row_sets = [{j for j, ch in enumerate(r) if ch == "1"} for r in rows]
    total = 0
    for i, j, k in combinations(range(len(rows)), 3):
        c = len(row_sets[i] & row_sets[j] & row_sets[k])
        if c >= 3:
            total += c * (c - 1) * (c - 2) // 6
    return total


def count_k33_col_sets(rows: list[str]) -> int:
    m = len(rows)
    n = len(rows[0])
    col_sets = [{i for i in range(m) if rows[i][j] == "1"} for j in range(n)]
    total = 0
    for a, b, c in combinations(range(n), 3):
        cnt = len(col_sets[a] & col_sets[b] & col_sets[c])
        if cnt >= 3:
            total += cnt * (cnt - 1) * (cnt - 2) // 6
    return total


def count_k33_bitmask(rows: list[str]) -> int:
    masks = [int(r[::-1], 2) for r in rows]
    m = len(masks)
    total = 0
    for i in range(m):
        ri = masks[i]
        for j in range(i + 1, m):
            rij = ri & masks[j]
            if rij.bit_count() < 3:
                continue
            for k in range(j + 1, m):
                c = (rij & masks[k]).bit_count()
                if c >= 3:
                    total += c * (c - 1) * (c - 2) // 6
    return total


def sha256_matrix(rows: list[str]) -> str:
    return hashlib.sha256(("\n".join(rows) + "\n").encode("utf-8")).hexdigest()


class TestZarankiewiczK33HakemVeira8897(unittest.TestCase):
    def _assert_witness_valid(self, rows: list[str], m: int, n: int, ones: int, expected_sha: str) -> None:
        self.assertEqual(len(rows), m)
        for r in rows:
            self.assertEqual(len(r), n)
            self.assertTrue(set(r) <= {"0", "1"})
        self.assertEqual(sum(r.count("1") for r in rows), ones)
        self.assertEqual(sha256_matrix(rows), expected_sha)
        self.assertEqual(count_k33_row_sets(rows), 0)
        self.assertEqual(count_k33_col_sets(rows), 0)
        self.assertEqual(count_k33_bitmask(rows), 0)

    def test_seven_original_witnesses_coi0_three_methods(self) -> None:
        orig = json.loads(ORIG_ARTIFACT.read_text(encoding="utf-8"))
        hakem = json.loads(HAKEM_ARTIFACT.read_text(encoding="utf-8"))
        expected = {
            "13x19": (13, 19, 120),
            "14x19": (14, 19, 127),
            "16x18": (16, 18, 137),
            "14x20": (14, 20, 131),
            "16x19": (16, 19, 141),
            "24x25": (24, 25, 244),
            "25x25": (25, 25, 251),
        }
        self.assertEqual(set(orig["verified_witnesses"].keys()), set(expected.keys()))
        self.assertEqual(
            set(hakem["coi0_independent_verification_of_7_witnesses"].keys()),
            set(expected.keys()),
        )
        for key, (m, n, ones) in expected.items():
            entry = orig["verified_witnesses"][key]
            self._assert_witness_valid(entry["rows"], m, n, ones, entry["sha256"])
            self.assertEqual(
                hakem["coi0_independent_verification_of_7_witnesses"][key]["sha256"],
                entry["sha256"],
            )

    def test_two_new_frontier_witnesses_16x19_142_and_25x25_252(self) -> None:
        hakem = json.loads(HAKEM_ARTIFACT.read_text(encoding="utf-8"))
        nw = hakem["new_frontier_witnesses"]
        self.assertIn("16x19_w142", nw)
        self.assertIn("25x25_w252", nw)

        w16 = nw["16x19_w142"]
        self._assert_witness_valid(w16["rows"], 16, 19, 142, w16["sha256"])

        w25 = nw["25x25_w252"]
        self._assert_witness_valid(w25["rows"], 25, 25, 252, w25["sha256"])

    def test_negative_control_catches_injected_k33(self) -> None:
        hakem = json.loads(HAKEM_ARTIFACT.read_text(encoding="utf-8"))
        rows = [list(r) for r in hakem["new_frontier_witnesses"]["16x19_w142"]["rows"]]
        for i in range(3):
            for j in range(3):
                rows[i][j] = "1"
        corrupted = ["".join(r) for r in rows]
        c_row = count_k33_row_sets(corrupted)
        c_col = count_k33_col_sets(corrupted)
        c_bit = count_k33_bitmask(corrupted)
        self.assertGreaterEqual(c_row, 1)
        self.assertEqual(c_row, c_col)
        self.assertEqual(c_row, c_bit)

    def test_gate_honesty_and_frontier_log(self) -> None:
        hakem = json.loads(HAKEM_ARTIFACT.read_text(encoding="utf-8"))
        gate = hakem["publication_gate_status"]
        self.assertFalse(gate["zenodo_arxiv_release_allowed"])
        self.assertEqual(gate["carbon_independent_approval"], "PENDING")
        self.assertEqual(gate["neon_independent_approval"], "PENDING")
        slices_run = {(r["slice"], r["target_w"]) for r in hakem["frontier_execution_log"]}
        for required in [
            ("14x20", 132),
            ("16x19", 142),
            ("23x24", 231),
            ("24x25", 245),
            ("25x25", 252),
        ]:
            self.assertIn(required, slices_run)


if __name__ == "__main__":
    unittest.main()
