"""Unit tests for Erdos #675 independent Neon verifier (n=1..289)."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.erdos675_n242_independent_verifier import (
    J_IDX_675_1_TO_19,
    J_VAL_675_1_TO_18,
    is_squarefree,
    verify_all,
)


class TestErdos675N242Verifier(unittest.TestCase):
    def test_verify_all_18_jumps_and_chameleon_242(self) -> None:
        res = verify_all()
        self.assertEqual(res["verified_jumps"], 18)
        self.assertEqual(res["t_242"], 4108797000)
        self.assertEqual(res["t_242_mod_169"], 48)
        self.assertEqual(res["next_jump_index"], 289)
        self.assertEqual(res["chameleon_sq_factors"], {121: [11, 13], 169: [29], 242: [11]})

    def test_monotonic_indices_and_values(self) -> None:
        self.assertEqual(len(J_VAL_675_1_TO_18), 18)
        self.assertEqual(len(J_IDX_675_1_TO_19), 19)
        for i in range(len(J_VAL_675_1_TO_18) - 1):
            self.assertLess(J_VAL_675_1_TO_18[i], J_VAL_675_1_TO_18[i + 1])
        for i in range(len(J_IDX_675_1_TO_19) - 1):
            self.assertLess(J_IDX_675_1_TO_19[i], J_IDX_675_1_TO_19[i + 1])

    def test_squarefree_edge_cases(self) -> None:
        self.assertFalse(is_squarefree(0))
        self.assertTrue(is_squarefree(1))
        self.assertFalse(is_squarefree(121))
        self.assertFalse(is_squarefree(169))
        self.assertFalse(is_squarefree(242))
        self.assertFalse(is_squarefree(289))
        self.assertTrue(is_squarefree(241))
        self.assertTrue(is_squarefree(287))


if __name__ == "__main__":
    unittest.main()
