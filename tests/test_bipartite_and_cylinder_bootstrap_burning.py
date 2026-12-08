import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.bipartite_and_cylinder_bootstrap_burning import (
    cylinder_adj,
    forward_simulate_br,
    kmn_adj,
    kmn_closed_form,
    solve_br_cpsat,
    solve_cylinder_b2_cadical,
)


class TestBipartiteAndCylinderBootstrapBurning(unittest.TestCase):
    def test_kmn_closed_form_matches_cpsat_r1_to_4(self) -> None:
        checked = 0
        for r in range(1, 5):
            for m in range(1, 6):
                for n in range(m, 6):
                    exp = kmn_closed_form(r, m, n)
                    got, srcs = solve_br_cpsat(m + n, kmn_adj(m, n), r=r, start_t=max(1, exp - 1), max_t=exp)
                    self.assertEqual(got, exp)
                    self.assertTrue(forward_simulate_br(m + n, kmn_adj(m, n), srcs, r=r))
                    checked += 1
        self.assertEqual(checked, 60)

    def test_cylinder_c3_pn_exact_n1_to_10(self) -> None:
        expected = [3, 4, 4, 5, 6, 6, 7, 7, 8, 8]
        for idx, val in enumerate(expected, start=1):
            if idx <= 9:
                st_lo, _, _ = solve_cylinder_b2_cadical(3, idx, val - 1, timeout_s=10.0)
                self.assertEqual(st_lo, "UNSAT", f"C_3 x P_{idx} T={val-1}")
            st_hi, srcs, _ = solve_cylinder_b2_cadical(3, idx, val, timeout_s=10.0)
            self.assertEqual(st_hi, "SAT")
            self.assertIsNotNone(srcs)
            self.assertTrue(forward_simulate_br(3 * idx, cylinder_adj(3, idx), srcs or [], r=2))

    def test_cylinder_c4_pn_exact_n1_to_8(self) -> None:
        expected = [3, 4, 5, 6, 6, 7, 7, 8]
        for idx, val in enumerate(expected, start=1):
            st_lo, _, _ = solve_cylinder_b2_cadical(4, idx, val - 1, timeout_s=10.0)
            self.assertEqual(st_lo, "UNSAT", f"C_4 x P_{idx} T={val-1}")
            st_hi, srcs, _ = solve_cylinder_b2_cadical(4, idx, val, timeout_s=10.0)
            self.assertEqual(st_hi, "SAT")
            self.assertIsNotNone(srcs)
            self.assertTrue(forward_simulate_br(4 * idx, cylinder_adj(4, idx), srcs or [], r=2))

    def test_square_cylinders_n3_to_5_exact_and_n6_ub(self) -> None:
        for n, val in [(3, 4), (4, 6), (5, 7)]:
            st_lo, _, _ = solve_cylinder_b2_cadical(n, n, val - 1, timeout_s=8.0)
            self.assertEqual(st_lo, "UNSAT")
            st_hi, srcs, _ = solve_cylinder_b2_cadical(n, n, val, timeout_s=8.0)
            self.assertEqual(st_hi, "SAT")
            self.assertTrue(forward_simulate_br(n * n, cylinder_adj(n, n), srcs or [], r=2))
        st6, srcs6, _ = solve_cylinder_b2_cadical(6, 6, 9, timeout_s=5.0)
        self.assertEqual(st6, "SAT")
        self.assertTrue(forward_simulate_br(36, cylinder_adj(6, 6), srcs6 or [], r=2))

    def test_zero_chr36_in_artifacts(self) -> None:
        for rel in (
            "tools/bipartite_and_cylinder_bootstrap_burning.py",
            "tests/test_bipartite_and_cylinder_bootstrap_burning.py",
            "formal/BipartiteAndCylinderBootstrapBurning.lean",
        ):
            txt = (ROOT / rel).read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0, f"ASCII-36 found in {rel}")


if __name__ == "__main__":
    unittest.main()
