# SPDX-License-Identifier: Apache-2.0
"""Unit tests for N_sym_diff(14) = 80 and OEIS A004132 verification."""
import importlib.util
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.nsymdiff_a004132_m14_solver import (
    M14_N80_INDEPENDENT_WITNESSES,
    OEIS_A004132_KNOWN,
    VERIFIED_SYM_WITNESSES_M2_14,
    cpsat_sym_diff_search,
    tabu_general_add_basis_search,
    upper_bound_sym_diff,
    verify_witness,
)


class TestNSymDiffA004132M14(unittest.TestCase):
    def test_all_m2_to_m14_witnesses_valid(self) -> None:
        for m, (modulus_n, expected_shift, marks) in VERIFIED_SYM_WITNESSES_M2_14.items():
            res = verify_witness(m, modulus_n, marks)
            self.assertTrue(res["all_ok"], f"Failed for m={m}: {res}")
            self.assertEqual(res["reflection_shift"], expected_shift)
            if m <= 13:
                self.assertEqual(modulus_n, OEIS_A004132_KNOWN[m])

    def test_m14_n80_three_independent_witnesses(self) -> None:
        self.assertEqual(upper_bound_sym_diff(14), 99)
        for label, (expected_shift, marks) in M14_N80_INDEPENDENT_WITNESSES.items():
            res = verify_witness(14, 80, marks)
            self.assertTrue(res["all_ok"], f"Witness {label} failed: {res}")
            self.assertEqual(res["reflection_shift"], expected_shift)

    def test_live_cpsat_if_available(self) -> None:
        if importlib.util.find_spec("ortools") is None:
            self.skipTest("ortools not installed in this environment")
        status, marks = cpsat_sym_diff_search(14, 80, timeout_s=5.0)
        self.assertEqual(status, "SAT")
        self.assertIsNotNone(marks)
        res = verify_witness(14, 80, marks or [])
        self.assertTrue(res["all_ok"], f"Live CP-SAT witness failed: {res}")

    def test_live_tabu_smoke_m8_n30(self) -> None:
        found, best_miss, marks = tabu_general_add_basis_search(
            8, 30, restarts=6, max_steps=600, seed=20261203
        )
        self.assertTrue(found)
        self.assertEqual(best_miss, 0)
        self.assertEqual(len({(a + b) % 30 for a in marks for b in marks}), 30)


if __name__ == "__main__":
    unittest.main()
