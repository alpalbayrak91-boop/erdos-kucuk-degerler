"""Stdlib-only unit tests for STRAT-031983D9F1 Polya/Otter enumerator, CP-SAT/Tabu JSON, and Colab notebook."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.mod4_c89_n26_polya_and_search_verifier import (
    DEFAULT_JSON,
    DEFAULT_NOTEBOOK,
    polya_otter_enumerate_stdlib,
    verify_all,
)


class TestMod4C89N26PolyaAndSearch(unittest.TestCase):
    def test_verify_all_sha_polya_witnesses_and_notebook(self) -> None:
        res = verify_all(DEFAULT_JSON, DEFAULT_NOTEBOOK)
        self.assertTrue(res["verified"])
        self.assertTrue(res["sha_ok"])
        self.assertTrue(res["polya_ok"])
        self.assertTrue(res["witnesses_ok"])
        self.assertTrue(res["notebook_ok"])
        self.assertEqual(res["c7_n70"], 6618326)
        self.assertEqual(res["c8_n75"], 233709372)
        self.assertEqual(res["c9_n73"], 691889640)

    def test_polya_otter_matches_n_le_24_and_extends_to_n75(self) -> None:
        U = polya_otter_enumerate_stdlib(max_n=75)
        self.assertEqual([U["c7"][7 * k] for k in range(1, 6)], [2, 6, 21, 106, 552])
        self.assertEqual([U["c8"][7 * k + 5] for k in range(0, 6)], [0, 2, 18, 138, 1044, 7914])
        self.assertEqual([U["c9"][7 * k + 3] for k in range(0, 6)], [1, 4, 30, 226, 1794, 14904])


if __name__ == "__main__":
    unittest.main()
