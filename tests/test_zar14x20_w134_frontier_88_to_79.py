"""Unit tests for Zarankiewicz 14x20 w=134 frontier reduction 88 -> 79 (326 pure-integer Farkas certs + Fano M_7)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import zar14x20_w134_frontier_88_to_79_verifier as v88


class TestZar14x20W134Frontier88To79(unittest.TestCase):
    def test_01_full_pure_int_farkas_verification(self) -> None:
        res = v88.run_full_verification()
        self.assertEqual(res["status"], "VERIFIED_W134_FRONTIER_88_TO_79_PURE_INT")
        self.assertEqual(res["eliminated_now"], 9)
        self.assertEqual(res["total_w134_eliminated"], 1778)
        self.assertEqual(res["total_w134_kst_profiles"], 1857)
        self.assertEqual(res["remaining_open_count"], 79)
        self.assertEqual(res["n8_upper_bound_unconditional"], 7)
        self.assertEqual(res["total_exact_farkas_certs_verified"], 326)

    def test_02_fano_m7_rigidity(self) -> None:
        fano = v88.verify_fano_m7_rigidity()
        self.assertTrue(fano["row_pair_intersections_all_2"])
        self.assertEqual(fano["fano_lines_cov0"], 7)
        self.assertEqual(fano["non_fano_triples_cov1"], 28)

    def test_03_zero_chr36_in_artifacts(self) -> None:
        for rel in (
            "tools/zar14x20_w134_frontier_88_to_79_verifier.py",
            "tests/test_zar14x20_w134_frontier_88_to_79.py",
            "formal/Zarankiewicz14x20W134Frontier88To79AndFanoM7Soundness.lean",
        ):
            p = REPO_ROOT / rel
            self.assertNotIn(chr(36), p.read_text(encoding="utf-8"), f"chr(36) in {rel}")


if __name__ == "__main__":
    unittest.main()
