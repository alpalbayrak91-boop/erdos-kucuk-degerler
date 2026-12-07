"""Unit tests for tools/gpt_hakem_filo_856a1a_erdos240_241_verifier.py (IS-BLG-5F41926C)."""

from __future__ import annotations

import unittest
from pathlib import Path

from tools.gpt_hakem_filo_856a1a_erdos240_241_verifier import (
    OEIS_A143824_N1_TO_12,
    OEIS_A387704_N1_TO_12,
    OEIS_A387704_N1_TO_46,
    build_hakem_verdict,
    compute_b2_b3_tables,
    compute_b3_upper_bound_constants,
    compute_extended_a387704_n1_to_46,
    inspect_lean_bridge_file,
    is_bh_set,
    solve_b3_exact_rulers,
)


class TestGptHakemFilo856a1aVerifier(unittest.TestCase):
    """Verify all 5 claims of GPT-FILO-20261201-856A1A, N=1..46 A387704 extension, Lean 14/14 parity, and chr(36)==0 hygiene."""

    def test_is_bh_set_basic(self) -> None:
        self.assertTrue(is_bh_set((1, 2, 4, 8, 13), 2))
        self.assertFalse(is_bh_set((1, 2, 3), 2))
        self.assertTrue(is_bh_set((1, 2, 8, 12), 3))
        self.assertFalse(is_bh_set((1, 2, 5, 11), 3))
        self.assertTrue(is_bh_set((1, 3, 12, 27, 43, 46), 3))
        self.assertTrue(is_bh_set((1, 4, 20, 35, 44, 46), 3))

    def test_oeis_a143824_and_a387704_exact_n1_to_12(self) -> None:
        tables = compute_b2_b3_tables(12)
        self.assertEqual(tuple(tables["B2_A143824"]), OEIS_A143824_N1_TO_12)
        self.assertEqual(tuple(tables["B3_A387704"]), OEIS_A387704_N1_TO_12)

    def test_extended_a387704_n1_to_46_and_k5_k6_thresholds(self) -> None:
        w5_23 = solve_b3_exact_rulers(5, 23)
        w5_24 = solve_b3_exact_rulers(5, 24)
        self.assertEqual(len(w5_23), 0)
        self.assertEqual(
            w5_24,
            [(1, 2, 16, 19, 24), (1, 2, 16, 21, 24), (1, 4, 9, 23, 24), (1, 6, 9, 23, 24)],
        )
        ext = compute_extended_a387704_n1_to_46()
        self.assertTrue(ext["k4_unsat_le_11"])
        self.assertTrue(ext["k5_unsat_le_23"])
        self.assertTrue(ext["k6_unsat_le_45"])
        self.assertEqual(
            ext["k6_at_46_witnesses"],
            [[1, 3, 12, 27, 43, 46], [1, 4, 20, 35, 44, 46]],
        )
        self.assertEqual(ext["k6_up_to_reflection"], [[1, 3, 12, 27, 43, 46]])
        self.assertEqual(tuple(ext["a387704_n1_to_46"]), OEIS_A387704_N1_TO_46)
        self.assertTrue(ext["matches_expected_46"])

    def test_green_2001_and_white_2024_constants(self) -> None:
        constants = compute_b3_upper_bound_constants()
        self.assertEqual(constants["green_2001_exact_9dp"], 1.518294486)
        self.assertEqual(constants["white_2024_exact_9dp"], 1.515464283)
        self.assertGreater(constants["improvement_delta_9dp"], 0.00283)

    def test_lean_bridge_zero_choice_and_14_print_axioms_parity(self) -> None:
        info = inspect_lean_bridge_file()
        self.assertTrue(info["present"])
        self.assertEqual(info["theorems_count"], 14)
        self.assertEqual(info["print_axioms_count"], 14)
        self.assertTrue(info["parity_ok"])

    def test_full_hakem_verdict_dogrulandi(self) -> None:
        verdict = build_hakem_verdict()
        self.assertEqual(verdict["gpt_hakem"]["gorev_kodu"], "GPT-FILO-20261201-856A1A")
        self.assertEqual(verdict["gpt_hakem"]["hukum"], "DOGRULANDI")
        self.assertTrue(all(verdict["checks"].values()))

    def test_zero_chr36_in_module_test_and_lean(self) -> None:
        root = Path(__file__).resolve().parent.parent
        mod_path = root / "tools" / "gpt_hakem_filo_856a1a_erdos240_241_verifier.py"
        lean_path = root / "formal" / "Erdos240_241_SmallValuesAndSidonBridge.lean"
        for path in (mod_path, lean_path, Path(__file__).resolve()):
            if path.exists():
                text = path.read_text(encoding="utf-8")
                self.assertNotIn(chr(36), text, f"Forbidden chr(36) found in {path}")


if __name__ == "__main__":
    unittest.main()
