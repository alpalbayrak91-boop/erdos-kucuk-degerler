import unittest
from tools.o4_b2_verifier_20261210 import (
    O4_WITNESS_A,
    O4_WITNESS_B,
    build_o4,
    graph_invariants,
    simulate_b2,
    verify_o4_lower_bound_arithmetic,
    verify_twin_tightness,
    verify_twin_two_step_inequality,
)


class TestB2TwinAndO4(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.verts, cls.adj = build_o4()

    def test_o4_invariants(self) -> None:
        inv = graph_invariants(self.adj)
        self.assertEqual(inv["n"], 126)
        self.assertEqual(inv["edges"], 315)
        self.assertEqual(inv["min_deg"], 5)
        self.assertEqual(inv["max_deg"], 5)
        self.assertEqual(inv["diameter"], 4)
        self.assertEqual(inv["girth"], 6)

    def test_o4_witness_a_burns_all_126_in_13_rounds(self) -> None:
        self.assertEqual(len(O4_WITNESS_A), 13)
        sizes = simulate_b2(self.adj, O4_WITNESS_A)
        self.assertEqual(sizes[-1], 126)
        self.assertLess(sizes[-2], 126)

    def test_o4_witness_b_burns_all_126_in_13_rounds(self) -> None:
        self.assertEqual(len(O4_WITNESS_B), 13)
        sizes = simulate_b2(self.adj, O4_WITNESS_B)
        self.assertEqual(sizes[-1], 126)
        self.assertLess(sizes[-2], 126)

    def test_o4_lower_bound_arithmetic_proves_ge_10(self) -> None:
        cert = verify_o4_lower_bound_arithmetic(n=126, deg=5, max_spont2_b6=21)
        self.assertEqual(cert["b8_upper"], 28)
        self.assertEqual(cert["spont_gain_upper"], 70)
        self.assertEqual(cert["b9_upper"], 99)
        self.assertTrue(cert["proves_b2_ge_10"])

    def test_twin_two_step_charging_exhaustive_m3_to_m5(self) -> None:
        checked = verify_twin_two_step_inequality((3, 4, 5))
        self.assertEqual(checked[3], 3**3 * 3)
        self.assertEqual(checked[4], 3**4 * 4)
        self.assertEqual(checked[5], 3**5 * 5)

    def test_twin_upper_bound_tightness_T3_to_T10(self) -> None:
        tight = verify_twin_tightness(range(3, 11))
        for T in range(3, 11):
            self.assertTrue(tight[T], f"Failed tightness at T={T}")


if __name__ == "__main__":
    unittest.main()
