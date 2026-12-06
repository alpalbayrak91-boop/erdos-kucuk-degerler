"""Unit tests for Zarankiewicz 14x20 w=136 frontier reduction 12 -> 8 (zero-SciPy exact integer Farkas)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import zar14x20_w136_frontier_12_to_8_verifier as v12


class TestZar14x20W136Frontier12To8(unittest.TestCase):
    def test_01_full_exact_integer_farkas_verification(self) -> None:
        res = v12.run_full_verification()
        self.assertEqual(res["status"], "VERIFIED_12_TO_8_EXACT_INTEGER_FARKAS")
        self.assertEqual(res["eliminated_profiles_count"], 4)
        self.assertEqual(res["total_w136_eliminated"], 512)
        self.assertEqual(res["total_w136_kst_profiles"], 520)
        self.assertEqual(tuple(res["remaining_open_8_profiles"]), v12.EXPECTED_OPEN_8_PROFILES)
        for item in res["per_profile"]:
            self.assertEqual(item["surviving_leaves"], 0)
            self.assertGreater(item["total_leaves_verified"], 0)

    def test_02_c8_le_4_and_c5_le_1_consequences(self) -> None:
        for pstr in v12.EXPECTED_OPEN_8_PROFILES:
            pd = v12.base_v.parse_profile_key(pstr)
            self.assertLessEqual(pd.get(8, 0), 4, f"8:5 should be eliminated: {pstr}")
            self.assertLessEqual(pd.get(5, 0), 1, f"5:2 should be eliminated: {pstr}")
            if pd.get(8, 0) == 4:
                self.assertEqual(pd.get(5, 0), 0, f"8:4 with 5:>=1 should be eliminated: {pstr}")

    def test_03_zero_chr36_in_artifacts(self) -> None:
        for rel in (
            "tools/zar14x20_w136_frontier_12_to_8_verifier.py",
            "tests/test_zar14x20_w136_frontier_12_to_8.py",
            "formal/Erdos827MathlibProof.lean",
        ):
            p = REPO_ROOT / rel
            if p.exists():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"), f"chr(36) found in {rel}")


if __name__ == "__main__":
    unittest.main()
