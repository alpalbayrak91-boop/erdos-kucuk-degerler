"""Standard-library unittest suite (42 tests) for Erdos #983 Pomerance N=5 & N=7 + OEIS A028388.

Runs cleanly with:
  python -W error::DeprecationWarning -m unittest discover -s tests -v
Zero external dependencies, zero warnings, zero chr(36).
"""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from tools.erdos983_pomerance_a028388_audit import (
    OEIS_A028388_LOCAL_2026_01,
    OEIS_A046869_LOCAL_2026_01,
    PRIMARY_SOURCES,
    check_zero_dollar_sign,
    generate_deterministic_manifest,
    m1_build_pomerance_path,
    m1_build_witness_set,
    m1_exhaustive_subset_audit,
    m1_factorize,
    m1_first_k_primes,
    m1_gf2_rank_and_nullity,
    m1_is_prime,
    m1_num_smooth,
    m1_prime_factors_set,
    m1_primes_up_to,
    m2_find_a046869_non_a028388_counterexample,
    m2_good_primes_v1_a046869,
    m2_good_primes_v2_a028388,
    m2_path_component_bound_check,
    m2_pomerance_threshold_audit,
    m2_sieve_primes,
    m2_verify_oeis_a028388_match,
    run_full_audit,
    verify_parity_for_N,
)


class TestErdos983PomeranceA028388(unittest.TestCase):
    # --- 1. Method 1 Primality, Factorization & Smoothness ---

    def test_01_m1_is_prime_small_values(self) -> None:
        self.assertFalse(m1_is_prime(-5))
        self.assertFalse(m1_is_prime(0))
        self.assertFalse(m1_is_prime(1))
        self.assertTrue(m1_is_prime(2))
        self.assertTrue(m1_is_prime(3))
        self.assertFalse(m1_is_prime(4))
        self.assertTrue(m1_is_prime(11))
        self.assertTrue(m1_is_prime(17))
        self.assertFalse(m1_is_prime(120))
        self.assertFalse(m1_is_prime(288))

    def test_02_m1_primes_up_to_120_and_288(self) -> None:
        p120 = m1_primes_up_to(120)
        p288 = m1_primes_up_to(288)
        self.assertEqual(len(p120), 30)
        self.assertEqual(p120[-1], 113)
        self.assertEqual(len(p288), 61)
        self.assertEqual(p288[-1], 283)

    def test_03_m1_first_k_primes(self) -> None:
        first13 = m1_first_k_primes(13)
        self.assertEqual(first13, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41])

    def test_04_m1_factorize_exact_and_unit(self) -> None:
        self.assertEqual(m1_factorize(1), {})
        self.assertEqual(m1_prime_factors_set(1), frozenset())
        self.assertEqual(m1_factorize(120), {2: 3, 3: 1, 5: 1})
        self.assertEqual(m1_factorize(288), {2: 5, 3: 2})
        self.assertEqual(m1_factorize(91), {7: 1, 13: 1})
        self.assertEqual(m1_factorize(253), {11: 1, 23: 1})

    def test_05_m1_factorize_invalid_raises(self) -> None:
        with self.assertRaises(ValueError):
            m1_factorize(0)
        with self.assertRaises(ValueError):
            m1_factorize(-7)

    def test_06_m1_num_smooth_includes_one_and_composites(self) -> None:
        elems = [1, 2, 3, 6, 10, 15, 21]
        self.assertEqual(m1_num_smooth(elems, {2, 3}), 4)
        self.assertEqual(m1_num_smooth(elems, set()), 1)
        self.assertEqual(m1_num_smooth(elems, {2, 3, 5}), 6)

    # --- 2. Method 1 Pomerance Path & Witness Set ---

    def test_07_m1_pomerance_path_N3(self) -> None:
        path = m1_build_pomerance_path(3)
        self.assertEqual(path, [11, 2, 7, 3, 5])
        self.assertEqual(len(path), 5)

    def test_08_m1_pomerance_path_N5(self) -> None:
        path = m1_build_pomerance_path(5)
        self.assertEqual(path, [23, 2, 19, 3, 17, 5, 13, 7, 11])
        self.assertEqual(len(path), 9)

    def test_09_m1_pomerance_path_N7(self) -> None:
        path = m1_build_pomerance_path(7)
        self.assertEqual(path, [41, 2, 37, 3, 31, 5, 29, 7, 23, 11, 19, 13, 17])
        self.assertEqual(len(path), 13)

    def test_10_m1_pomerance_path_invalid_N_raises(self) -> None:
        with self.assertRaises(ValueError):
            m1_build_pomerance_path(1)

    def test_11_m1_witness_N5_exact_edges_and_size(self) -> None:
        w = m1_build_witness_set(5)
        self.assertEqual(w["p_N"], 11)
        self.assertEqual(w["n"], 120)
        self.assertEqual(w["edge_products"], [46, 38, 57, 51, 85, 65, 91, 77])
        self.assertEqual(w["endpoint_primes"], [23, 11])
        self.assertEqual(len(w["outside_primes"]), 21)
        self.assertEqual(len(w["witness_a"]), 31)
        self.assertLessEqual(max(w["witness_a"]), 120)

    def test_12_m1_witness_N7_exact_edges_and_size(self) -> None:
        w = m1_build_witness_set(7)
        self.assertEqual(w["p_N"], 17)
        self.assertEqual(w["n"], 288)
        self.assertEqual(w["edge_products"], [82, 74, 111, 93, 155, 145, 203, 161, 253, 209, 247, 221])
        self.assertEqual(w["endpoint_primes"], [41, 17])
        self.assertEqual(len(w["outside_primes"]), 48)
        self.assertEqual(len(w["witness_a"]), 62)
        self.assertLessEqual(max(w["witness_a"]), 288)

    # --- 3. Method 1 GF(2) Linear Dependence & Exhaustive Subset Search ---

    def test_13_m1_gf2_N5_full_and_path_rank_nullity(self) -> None:
        r1 = m1_exhaustive_subset_audit(5)
        self.assertEqual(r1["gf2_full"]["rank"], 30)
        self.assertEqual(r1["gf2_full"]["nullity"], 1)
        self.assertTrue(r1["gf2_full"]["all_kernel_products_perfect_square"])
        self.assertEqual(r1["gf2_path"]["rank"], 9)
        self.assertEqual(r1["gf2_path"]["nullity"], 1)
        self.assertEqual(r1["gf2_path"]["kernel_sizes"], [10])

    def test_14_m1_gf2_N7_full_and_path_rank_nullity(self) -> None:
        r1 = m1_exhaustive_subset_audit(7)
        self.assertEqual(r1["gf2_full"]["rank"], 61)
        self.assertEqual(r1["gf2_full"]["nullity"], 1)
        self.assertTrue(r1["gf2_full"]["all_kernel_products_perfect_square"])
        self.assertEqual(r1["gf2_path"]["rank"], 13)
        self.assertEqual(r1["gf2_path"]["nullity"], 1)
        self.assertEqual(r1["gf2_path"]["kernel_sizes"], [14])

    def test_15_m1_gf2_unique_kernel_is_entire_path_witness_N5(self) -> None:
        w = m1_build_witness_set(5)
        gf2 = m1_gf2_rank_and_nullity(w["witness_a"], w["all_primes_n"])
        expected_kernel = sorted(w["edge_products"] + w["endpoint_primes"])
        self.assertEqual(gf2["unique_kernel_subset"], expected_kernel)

    def test_16_m1_exhaustive_N3_all_proper_subsets_safe(self) -> None:
        r1 = m1_exhaustive_subset_audit(3)
        self.assertTrue(r1["exhaustive_ran"])
        self.assertTrue(r1["all_proper_subsets_safe"])
        self.assertEqual(r1["full_path_smooth_count"], 6)
        self.assertEqual(r1["min_r_exceeding"], 5)
        self.assertEqual(r1["f_exact"], 5)

    def test_17_m1_exhaustive_N5_all_512_subsets(self) -> None:
        r1 = m1_exhaustive_subset_audit(5)
        self.assertTrue(r1["exhaustive_ran"])
        self.assertTrue(r1["all_proper_subsets_safe"])
        for r in range(9):
            self.assertLessEqual(r1["max_smooth_by_r"][r], r)
        self.assertEqual(r1["max_smooth_by_r"][9], 10)
        self.assertEqual(r1["min_r_exceeding"], 9)

    def test_18_m1_exhaustive_N7_all_8192_subsets(self) -> None:
        r1 = m1_exhaustive_subset_audit(7)
        self.assertTrue(r1["exhaustive_ran"])
        self.assertTrue(r1["all_proper_subsets_safe"])
        for r in range(13):
            self.assertLessEqual(r1["max_smooth_by_r"][r], r)
        self.assertEqual(r1["max_smooth_by_r"][13], 14)
        self.assertEqual(r1["min_r_exceeding"], 13)

    def test_19_m1_outside_primes_independent_N5_and_N7(self) -> None:
        self.assertTrue(m1_exhaustive_subset_audit(5)["outside_independent"])
        self.assertTrue(m1_exhaustive_subset_audit(7)["outside_independent"])

    # --- 4. Method 2 Sieve & OEIS A028388 / A046869 Verification ---

    def test_20_m2_sieve_edge_cases(self) -> None:
        self.assertEqual(m2_sieve_primes(-1), [])
        self.assertEqual(m2_sieve_primes(0), [])
        self.assertEqual(m2_sieve_primes(1), [])
        self.assertEqual(m2_sieve_primes(2), [2])

    def test_21_m1_and_m2_prime_generators_match_up_to_2000(self) -> None:
        self.assertEqual(m1_primes_up_to(2000), m2_sieve_primes(2000))

    def test_22_m2_oeis_a028388_exact_24_term_match(self) -> None:
        oeis = m2_verify_oeis_a028388_match()
        self.assertTrue(oeis["a028388_exact_match"])
        self.assertEqual(oeis["a028388_matched_count"], 24)
        self.assertEqual(tuple(oeis["a028388_terms"]), OEIS_A028388_LOCAL_2026_01)

    def test_23_m2_oeis_a046869_exact_24_term_match(self) -> None:
        oeis = m2_verify_oeis_a028388_match()
        self.assertTrue(oeis["a046869_exact_match"])
        self.assertEqual(tuple(m2_good_primes_v1_a046869(2000)[:24]), OEIS_A046869_LOCAL_2026_01)

    def test_24_m2_a046869_vs_a028388_divergence_at_79(self) -> None:
        div = m2_find_a046869_non_a028388_counterexample(79)
        self.assertEqual(div["prime"], 79)
        self.assertEqual(div["N"], 22)
        self.assertTrue(div["in_a046869"])
        self.assertFalse(div["in_a028388"])
        self.assertGreaterEqual(len(div["failing_pairs"]), 1)
        for pair in div["failing_pairs"]:
            self.assertGreaterEqual(pair["product"], 79 * 79)

    def test_25_m2_a028388_indices_for_5_11_17_29_37_41(self) -> None:
        rows = m2_good_primes_v2_a028388(1000)
        first6 = [(r["N"], r["p_N"], r["n"]) for r in rows[:6]]
        self.assertEqual(
            first6,
            [
                (3, 5, 24),
                (5, 11, 120),
                (7, 17, 288),
                (10, 29, 840),
                (12, 37, 1368),
                (13, 41, 1680),
            ],
        )

    # --- 5. Method 2 Graph Component Proof & Pomerance Thresholds ---

    def test_26_m2_path_component_empty_and_full_N5(self) -> None:
        empty = m2_path_component_bound_check(9, 0)
        self.assertEqual(empty["smooth"], 0)
        self.assertTrue(empty["safe"])
        full = m2_path_component_bound_check(9, (1 << 9) - 1)
        self.assertEqual(full["r1"], 9)
        self.assertEqual(full["edges"], 8)
        self.assertEqual(full["endpoints"], 2)
        self.assertEqual(full["components"], 1)
        self.assertEqual(full["smooth"], 10)
        self.assertTrue(full["safe"])

    def test_27_m2_path_component_both_endpoints_proper_subset_splits(self) -> None:
        mask = (1 << 0) | (1 << 1) | (1 << 2) | (1 << 7) | (1 << 8)
        res = m2_path_component_bound_check(9, mask)
        self.assertEqual(res["r1"], 5)
        self.assertEqual(res["endpoints"], 2)
        self.assertEqual(res["components"], 2)
        self.assertEqual(res["edges"], 3)
        self.assertEqual(res["smooth"], 5)
        self.assertTrue(res["safe"])

    def test_28_m2_N5_n120_exact_values(self) -> None:
        r2 = m2_pomerance_threshold_audit(5)
        self.assertEqual(r2["p_N"], 11)
        self.assertEqual(r2["n"], 120)
        self.assertEqual(r2["pi_n"], 30)
        self.assertEqual(r2["isqrt_n"], 10)
        self.assertEqual(r2["pi_isqrt_n"], 4)
        self.assertTrue(r2["sqrt_pi_identity"])
        self.assertTrue(r2["pomerance_good_prime"])
        self.assertEqual(r2["witness_size"], 31)
        self.assertEqual(r2["f_lower_bound"], 9)
        self.assertEqual(r2["f_upper_bound_erdos_straus"], 9)
        self.assertEqual(r2["f_exact"], 9)
        self.assertEqual(r2["erdos_straus_gap_2pi_sqrt_minus_f"], -1)
        self.assertEqual(r2["two_pi_n_minus_f"], 51)

    def test_29_m2_N7_n288_exact_values(self) -> None:
        r2 = m2_pomerance_threshold_audit(7)
        self.assertEqual(r2["p_N"], 17)
        self.assertEqual(r2["n"], 288)
        self.assertEqual(r2["pi_n"], 61)
        self.assertEqual(r2["isqrt_n"], 16)
        self.assertEqual(r2["pi_isqrt_n"], 6)
        self.assertTrue(r2["sqrt_pi_identity"])
        self.assertTrue(r2["pomerance_good_prime"])
        self.assertEqual(r2["witness_size"], 62)
        self.assertEqual(r2["f_lower_bound"], 13)
        self.assertEqual(r2["f_upper_bound_erdos_straus"], 13)
        self.assertEqual(r2["f_exact"], 13)
        self.assertEqual(r2["erdos_straus_gap_2pi_sqrt_minus_f"], -1)
        self.assertEqual(r2["two_pi_n_minus_f"], 109)

    def test_30_m2_N5_and_N7_all_subgraphs_forest_and_separation(self) -> None:
        for N in (3, 5, 7):
            r2 = m2_pomerance_threshold_audit(N)
            self.assertTrue(r2["subgraph_audit_ran"])
            self.assertTrue(r2["all_subgraphs_forest_ok"])
            self.assertTrue(r2["all_subgraphs_separation_ok"])
            self.assertTrue(r2["all_proper_subsets_safe"])
            self.assertEqual(r2["full_path_smooth_count"], 2 * N)

    def test_31_m2_non_good_prime_N4_p7_fails_pomerance(self) -> None:
        r2 = m2_pomerance_threshold_audit(4)
        self.assertEqual(r2["p_N"], 7)
        self.assertFalse(r2["pomerance_good_prime"])
        self.assertFalse(r2["all_edges_le_n"])

    def test_32_m2_non_good_prime_N6_p13_fails_pomerance(self) -> None:
        r2 = m2_pomerance_threshold_audit(6)
        self.assertEqual(r2["p_N"], 13)
        self.assertFalse(r2["pomerance_good_prime"])
        self.assertFalse(r2["all_edges_le_n"])

    # --- 6. Dual-Method 100% Parity Across N = 3, 5, 7, 10, 12, 13 ---

    def _assert_parity(self, N: int) -> None:
        res = verify_parity_for_N(N)
        self.assertTrue(res["parity_100_percent"])
        self.assertEqual(res["mismatches"], [])
        self.assertEqual(res["method1"]["f_exact"], 2 * N - 1)
        self.assertEqual(res["method2"]["f_exact"], 2 * N - 1)
        self.assertEqual(res["method1"]["erdos_straus_gap_2pi_sqrt_minus_f"], -1)
        self.assertEqual(res["method2"]["erdos_straus_gap_2pi_sqrt_minus_f"], -1)

    def test_33_dual_method_parity_N3(self) -> None:
        self._assert_parity(3)

    def test_34_dual_method_parity_N5(self) -> None:
        self._assert_parity(5)

    def test_35_dual_method_parity_N7(self) -> None:
        self._assert_parity(7)

    def test_36_dual_method_parity_N10(self) -> None:
        self._assert_parity(10)

    def test_37_dual_method_parity_N12(self) -> None:
        self._assert_parity(12)

    def test_38_dual_method_parity_N13(self) -> None:
        self._assert_parity(13)

    # --- 7. Full Audit, Manifest Determinism, Primary Sources & Zero chr(36) ---

    def test_39_run_full_audit_passes(self) -> None:
        audit = run_full_audit()
        self.assertEqual(audit["task_id"], "FLEX-202611300254-7DF0B4")
        self.assertTrue(audit["all_parity_100_percent"])
        self.assertTrue(audit["oeis_audit"]["a028388_exact_match"])

    def test_40_primary_sources_urls_present(self) -> None:
        self.assertEqual(PRIMARY_SOURCES["erdos_983"], "https://www.erdosproblems.com/983")
        self.assertEqual(PRIMARY_SOURCES["oeis_a028388"], "https://oeis.org/A028388")
        self.assertIn("983.lean", PRIMARY_SOURCES["formal_conjectures_983"])

    def test_41_deterministic_manifest_reproducible_sha256(self) -> None:
        rels = [
            "tools/erdos983_pomerance_a028388_audit.py",
            "tests/test_erdos983_pomerance_a028388_audit.py",
        ]
        m1 = generate_deterministic_manifest(ROOT_DIR, rels)
        m2 = generate_deterministic_manifest(ROOT_DIR, rels)
        self.assertEqual(m1["certificate_sha256"], m2["certificate_sha256"])
        self.assertEqual(len(m1["certificate_sha256"]), 64)
        self.assertTrue(m1["payload"]["all_parity_100_percent"])
        self.assertTrue(m1["payload"]["oeis_local_2026_01_match"])

    def test_42_zero_dollar_sign_lexical_guard(self) -> None:
        paths = [
            ROOT_DIR / "tools" / "erdos983_pomerance_a028388_audit.py",
            ROOT_DIR / "tests" / "test_erdos983_pomerance_a028388_audit.py",
            ROOT_DIR / "formal" / "Erdos983PomeranceA028388Soundness.lean",
            ROOT_DIR / "e983" / "POMERANCE_A028388.md",
        ]
        guard = check_zero_dollar_sign(paths)
        self.assertTrue(guard["zero_chr36_pass"])
        self.assertEqual(guard["violations"], {})


if __name__ == "__main__":
    unittest.main()
