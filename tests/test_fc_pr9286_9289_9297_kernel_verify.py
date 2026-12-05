import random
import unittest
from pathlib import Path

from tools.fc_pr9286_9289_9297_kernel_verify import (
    check_diag_dom_quadratic_form,
    check_erdos36_and_green31_thresholds,
    check_green98_q_bool_anisotropic,
    count_chr36,
    find_colton_square_pairs,
    is_refactorable,
)


class TestFormalConjecturesPR9286_9289_9297(unittest.TestCase):
    def test_green98_q_bool_anisotropic(self) -> None:
        res = check_green98_q_bool_anisotropic()
        self.assertEqual(res["tested"], 31)
        self.assertEqual(res["mod2_zeros"], 0)
        self.assertEqual(res["mod2_ones"], 31)

    def test_colton_consecutive_refactorable_square_pairs(self) -> None:
        self.assertTrue(is_refactorable(1) and is_refactorable(2))
        self.assertTrue(is_refactorable(8) and is_refactorable(9))
        self.assertTrue(is_refactorable(1520) and is_refactorable(1521))
        pairs = find_colton_square_pairs(500)
        self.assertIn((3, 8, 9), pairs)
        self.assertIn((39, 1520, 1521), pairs)
        self.assertGreaterEqual(len(pairs), 2)

    def test_erdos36_diag_dom_quad_form_nonneg(self) -> None:
        rng = random.Random(20261205)
        for n in range(1, 9):
            for _ in range(25):
                A = [[0] * n for _ in range(n)]
                for i in range(n):
                    for j in range(i + 1, n):
                        v = rng.randint(-100, 100)
                        A[i][j] = v
                        A[j][i] = v
                for i in range(n):
                    off = sum(abs(A[i][j]) for j in range(n) if j != i)
                    A[i][i] = off + rng.randint(0, 50)
                x = [rng.randint(-50, 50) for _ in range(n)]
                ok, val = check_diag_dom_quadratic_form(A, x)
                self.assertTrue(ok)
                self.assertGreaterEqual(val, 0)

    def test_erdos36_and_green31_thresholds(self) -> None:
        res = check_erdos36_and_green31_thresholds()
        for k, v in res.items():
            self.assertTrue(v, msg=f"Threshold failed: {k}")

    def test_zero_chr36_hygiene(self) -> None:
        root = Path(__file__).resolve().parents[1]
        targets = [
            root / "formal/Green98ArtinQuintic2AdicDescent.lean",
            root / "formal/ColtonRefactorablePairsDivisibilityKernel.lean",
            root / "formal/Erdos36MoserRegime3AndThresholdSoundness.lean",
            root / "tools/fc_pr9286_9289_9297_kernel_verify.py",
            root / "tests/test_fc_pr9286_9289_9297_kernel_verify.py",
        ]
        existing = [p for p in targets if p.exists()]
        self.assertGreaterEqual(len(existing), 5)
        counts = count_chr36(existing)
        for path_str, c in counts.items():
            self.assertEqual(c, 0, msg=f"chr(36) found in {path_str}")


if __name__ == "__main__":
    unittest.main()
