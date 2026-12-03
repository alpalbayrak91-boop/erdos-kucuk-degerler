# SPDX-License-Identifier: Apache-2.0
"""Unit tests for STRAT-1E5A08489A: m=14 N_sym_diff(14)=80 witnesses,
symmetrization weak reverse bound, unit orbit invariance, and tabu search."""
from __future__ import annotations

import json
import pathlib
import unittest

from tools.mirror_sym_cyclic_diff_m14_search import (
    EXACT_N_SYM_DIFF,
    OEIS_A004132,
    VERIFIED_M14_N80_WITNESSES,
    is_add_basis_mod_n,
    is_diff_basis_mod_n,
    is_reflection_symmetric,
    symmetrize_marks,
    tabu_search_sym_diff,
    upper_bound_sym_diff,
    verify_sym_diff_witness,
    verify_unit_orbit_invariance,
)


class TestMirrorSymCyclicDiffM14(unittest.TestCase):
    def test_01_all_m14_N80_witnesses_valid(self) -> None:
        for name, (shift, marks) in VERIFIED_M14_N80_WITNESSES.items():
            res = verify_sym_diff_witness(14, 80, marks, expected_shift=shift)
            self.assertTrue(res["all_ok"], f"Witness {name} failed: {res}")
            self.assertEqual(res["reflection_shift"], 0)
            self.assertEqual(res["ub"], 99)

    def test_02_json_witness_file_matches_and_valid(self) -> None:
        json_path = pathlib.Path(__file__).resolve().parent.parent / "data" / "n_sym_diff_m14_verified_witnesses.json"
        payload = json.loads(json_path.read_text(encoding="utf-8"))
        self.assertEqual(payload["m14_exact_n_sym_diff"], 80)
        self.assertEqual(payload["m14_upper_bound_floor_m2_div_2_plus_1"], upper_bound_sym_diff(14))
        self.assertEqual(payload["oeis_known_terms_m2_to_m13"], [OEIS_A004132[m] for m in range(2, 14)])
        self.assertEqual(payload["m14_status"]["N_sym_diff_14_eq_80"], "KANITLI")
        self.assertEqual(payload["m14_status"]["full_reverse_inequality_A004132_m_le_N_sym_diff_m"], "ACIK")
        for w in payload["verified_witnesses_m14_N80"]:
            res = verify_sym_diff_witness(w["m"], w["N"], w["marks"], expected_shift=w["shift"])
            self.assertTrue(res["all_ok"], f"JSON witness {w['id']} failed: {res}")

    def test_03_unit_orbit_invariance_on_m14_N80(self) -> None:
        _, marks = VERIFIED_M14_N80_WITNESSES["s0_f0_exact"]
        self.assertTrue(verify_unit_orbit_invariance(marks, 80))

    def test_04_symmetrization_weak_reverse_bound(self) -> None:
        # Non-symmetric modular 2-additive basis in Z_9: {0, 1, 2, 4, 5} (M + M = Z_9)
        non_sym = [0, 1, 2, 4, 5]
        self.assertTrue(is_add_basis_mod_n(non_sym, 9))
        self.assertFalse(any(is_reflection_symmetric(non_sym, 9, sh) for sh in range(9)))
        sym = symmetrize_marks(non_sym, 9, shift=0)
        self.assertTrue(is_reflection_symmetric(sym, 9, 0))
        self.assertTrue(is_diff_basis_mod_n(sym, 9))
        self.assertLessEqual(len(sym), 2 * len(non_sym))

    def test_05_tabu_search_reproduces_m14_N80_or_high_coverage(self) -> None:
        marks, cov = tabu_search_sym_diff(14, 80, mode="s0_f0", max_iters=8000, seed=180)
        self.assertIsNotNone(marks)
        self.assertGreaterEqual(cov, 76)
        self.assertEqual(EXACT_N_SYM_DIFF[14], 80)


if __name__ == "__main__":
    unittest.main()
