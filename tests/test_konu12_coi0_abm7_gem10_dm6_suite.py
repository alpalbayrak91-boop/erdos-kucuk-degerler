import unittest

from tools.konu12_coi0_abm7_gem10_dm6_suite import (
    EXPECTED_ABM_ALL_1_TO_7,
    EXPECTED_ABM_UNLAB_ALL_1_TO_6,
    EXPECTED_DEDEKIND_1_TO_7,
    EXPECTED_GEM_C_1_TO_10,
    EXPECTED_GEM_G_1_TO_10,
    EXPECTED_M_UNLAB_1_TO_6,
    N6_EVEN_LARGE_FIELD_ONLY_MASK,
    N6_EVEN_NONREP_MASKS,
    count_abm_two_bit_slice_py,
    count_unlabeled_abm_burnside_py,
    find_pfaffian_witness_gf8,
    find_pfaffian_witness_mod_p,
    run_compiled_c_engine,
    verify_alternating_pfaffian_witness_mod_p,
)


def euler_transform(c_seq: list[int]) -> list[int]:
    max_n = len(c_seq)
    dp = [0] * (max_n + 1)
    dp[0] = 1
    for k, ck in enumerate(c_seq, start=1):
        for _ in range(ck):
            for m in range(k, max_n + 1):
                dp[m] += dp[m - k]
    return dp[1:]


class TestKonu12Coi0Abm7Gem10Dm6Suite(unittest.TestCase):
    def test_abm_two_bit_slice_n2_to_6(self):
        res = [count_abm_two_bit_slice_py(n) for n in range(2, 7)]
        self.assertEqual([m for m, _ in res], EXPECTED_DEDEKIND_1_TO_7[1:6])
        self.assertEqual([a for _, a in res], EXPECTED_ABM_ALL_1_TO_7[1:6])

    def test_abm_unlabeled_burnside_n1_to_5(self):
        unlab = count_unlabeled_abm_burnside_py(5)
        self.assertEqual(unlab["M_unlab"], EXPECTED_M_UNLAB_1_TO_6[:5])
        self.assertEqual(unlab["ABM_unlab_all"], EXPECTED_ABM_UNLAB_ALL_1_TO_6[:5])

    def test_gem_euler_transform_1_to_10(self):
        self.assertEqual(euler_transform(EXPECTED_GEM_C_1_TO_10), EXPECTED_GEM_G_1_TO_10)

    def test_even_dm_n6_field_threshold_and_universal_nonrep(self):
        w7 = find_pfaffian_witness_mod_p(N6_EVEN_LARGE_FIELD_ONLY_MASK, 6, 7)
        self.assertIsNotNone(w7)
        self.assertTrue(
            verify_alternating_pfaffian_witness_mod_p(
                N6_EVEN_LARGE_FIELD_ONLY_MASK, 6, w7, 7
            )
        )
        self.assertIsNotNone(find_pfaffian_witness_gf8(N6_EVEN_LARGE_FIELD_ONLY_MASK, 6))
        for p in (2, 3, 5):
            self.assertIsNone(find_pfaffian_witness_mod_p(N6_EVEN_LARGE_FIELD_ONLY_MASK, 6, p))
        for mask in N6_EVEN_NONREP_MASKS:
            self.assertIsNone(find_pfaffian_witness_mod_p(mask, 6, 2))
            self.assertIsNone(find_pfaffian_witness_mod_p(mask, 6, 3))
            self.assertIsNone(find_pfaffian_witness_gf8(mask, 6))

    def test_compiled_c_engine_abm7_and_gem10(self):
        c_res = run_compiled_c_engine()
        if c_res is not None:
            self.assertEqual(c_res["M7"], 2414682040998)
            self.assertEqual(c_res["ABM7_all"], 82243575950)
            self.assertEqual(c_res["ABM7_nc"], 82243575948)
            self.assertEqual((c_res["gem_g9"], c_res["gem_g10"]), (10109, 49016))
            self.assertEqual((c_res["gem_c9"], c_res["gem_c10"]), (7259, 35818))
            self.assertEqual((c_res["gem_b9"], c_res["gem_b10"]), (609, 1815))
            self.assertEqual((c_res["gem_t9"], c_res["gem_t10"]), (325, 1024))
            self.assertEqual((c_res["gem_mf9"], c_res["gem_mf10"]), (86, 145))


if __name__ == "__main__":
    unittest.main()
