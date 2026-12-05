import unittest
from tools.verify_eq21866_pr1536 import DUAL_PAIRS, LAWS, check_law, dual_table, scan_order
from tools.verify_kourovka120_pr9299 import analyze_m4_obstruction
from tools.verify_erdos697_pr9161 import exact_density_case, pr9161_policy_check


class TestEq21866PR1536(unittest.TestCase):
    def test_order_1_trivial_models(self):
        res = scan_order(1)
        self.assertEqual(res["total_magmas"], 1)
        for law in LAWS:
            self.assertEqual(res["models"][law], 1)

    def test_order_2_no_nontrivial_models(self):
        res = scan_order(2)
        self.assertEqual(res["total_magmas"], 16)
        for law in LAWS:
            self.assertEqual(res["models"][law], 0)

    def test_order_3_no_nontrivial_models(self):
        res = scan_order(3)
        self.assertEqual(res["total_magmas"], 19683)
        for law in LAWS:
            self.assertEqual(res["models"][law], 0)

    def test_duality_on_trivial_magma(self):
        t = [[0]]
        dt = dual_table(t)
        for primal, dual in DUAL_PAIRS:
            self.assertEqual(check_law(dt, primal), check_law(t, dual))


class TestKourovka120PR9299(unittest.TestCase):
    def test_m4_obstruction_s3_vs_c3xc3(self):
        res = analyze_m4_obstruction()
        self.assertEqual(res["S3_subgroups"], 6)
        self.assertEqual(res["C3xC3_subgroups"], 6)
        self.assertEqual(res["S3_normal_count"], 3)
        self.assertEqual(res["C3xC3_normal_count"], 6)
        self.assertEqual(res["order_isos_C3xC3_to_S3"], 24)
        self.assertEqual(res["isos_preserving_normality"], 0)
        self.assertEqual(res["S3_autos_breaking_normality"], 18)


class TestErdos697PR9161(unittest.TestCase):
    def test_exact_multi_divisor_and_empty_cases(self):
        for m, alpha in ((2, 0.5), (2, 1.2), (3, 0.8), (4, 0.7), (5, 0.4), (7, 0.35)):
            r = exact_density_case(m, alpha)
            self.assertTrue(r["delta_le_union"])
            self.assertTrue(r["union_lt_harm"])
            self.assertTrue(r["delta_lt_rhs"])

    def test_strict_inclusion_exclusion_gap(self):
        r = exact_density_case(2, 1.2)
        self.assertGreaterEqual(len(r["D"]), 3)
        self.assertNotEqual(r["delta_exact"], r["union_bound_exact"])

    def test_policy_audit_flags_216_lines(self):
        p = pr9161_policy_check(216, 50)
        self.assertTrue(p["exceeds_inline_cap"])


if __name__ == "__main__":
    unittest.main()
