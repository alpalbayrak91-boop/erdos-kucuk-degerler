import unittest

from tools.erdos21_v15_to_v17_closure import (
    analyze_algebraic_profile,
    run_cpp_v4_dfs,
    solve_v17_n4_nine_v3_completion,
)


class TestErdos21V15ToV17Closure(unittest.TestCase):
    def test_closed_form_six_profiles_eliminated(self) -> None:
        expected_zero = [
            (15, 15),
            (16, 14),
            (16, 13),
            (16, 12),
            (17, 13),
            (17, 12),
        ]
        for V, n4 in expected_zero:
            res = analyze_algebraic_profile(V, n4)
            self.assertEqual(res["pigeonhole_ok"], 0, f"Expected 0 for V={V}, n4={n4}")

    def test_v17_n10_cpp_zero_survivors(self) -> None:
        res = run_cpp_v4_dfs(17, 10, 1, print_survivors=False)
        self.assertEqual(res["raw_v4_matrices"], 0)
        self.assertEqual(res["local_excess_survivors"], 0)

    def test_v17_n9_cpp_and_cadical_sample(self) -> None:
        res = run_cpp_v4_dfs(17, 9, 0, print_survivors=True)
        self.assertEqual(res["raw_v4_matrices"], 3127)
        self.assertEqual(res["local_excess_survivors"], 1113)
        sat_res = solve_v17_n4_nine_v3_completion(res["orbits"], max_orbits=50)
        self.assertTrue(sat_res["unsat"])
        self.assertEqual(sat_res["sat_found"], 0)


if __name__ == "__main__":
    unittest.main()
