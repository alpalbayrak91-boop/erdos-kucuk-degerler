# SPDX-License-Identifier: MIT
"""Unit tests for OEIS-50318-8BED1A-1 COI=0 Carbon referee & Zhi-Wei Sun F_q suite."""

from __future__ import annotations

import ast
import unittest
from pathlib import Path

from konu4.oeis_50318_carbon_coi0_and_sun_ff_20261216 import (
    A229232_N3_14,
    A398356_K2_11_DUP_OEIS_14854,
    OEIS_50318_BIP_N1_25,
    OEIS_50318_BRIDGE13_N1_25,
    OEIS_50318_CANDIDATE_N1_19,
    OEIS_50318_EXTENDED_N1_25,
    PRIME_POWERS_LE_25,
    SUN_FF_PRIM_MINUS_LE_25,
    SUN_FF_PRIM_PLUS_LE_25,
    build_finite_field_tables,
    build_prime_product_adj,
    count_paths_backtrack,
    count_paths_bridge_decomposition,
    count_paths_held_karp,
    count_undirected_cycles_anchored,
    run_all_verifications,
    terms_sha256_csv,
)


class TestOeis50318CarbonCoi0AndSunFF(unittest.TestCase):
    def test_hygiene_zero_assert_zero_chr36(self) -> None:
        test_src = Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(test_src)
        asserts = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
        self.assertEqual(asserts, 0)
        self.assertEqual(test_src.count(chr(36)), 0)

    def test_oeis_50318_candidate_sha_and_three_engines(self) -> None:
        self.assertEqual(
            terms_sha256_csv(OEIS_50318_CANDIDATE_N1_19),
            "6df29244dd9b2416aee30d1ef2c90e0d68f8ea396e6326ea05a35c85dd60b19a",
        )
        for n in range(1, 13):
            masks = build_prime_product_adj(n, delta=-1, coeff=1)
            hk = count_paths_held_karp(n, masks)
            bip, a13 = count_paths_bridge_decomposition(n)
            self.assertEqual(hk, OEIS_50318_EXTENDED_N1_25[n - 1])
            self.assertEqual(hk, bip + 2 * a13)
            if n <= 9:
                self.assertEqual(count_paths_backtrack(n, masks), hk)

    def test_bridge_decomposition_table_n1_25(self) -> None:
        self.assertEqual(len(OEIS_50318_EXTENDED_N1_25), 25)
        for i in range(25):
            self.assertEqual(
                OEIS_50318_EXTENDED_N1_25[i],
                OEIS_50318_BIP_N1_25[i] + 2 * OEIS_50318_BRIDGE13_N1_25[i],
            )
        self.assertEqual(
            OEIS_50318_EXTENDED_N1_25[22:],
            (6704795570, 427113056286, 286623522034),
        )

    def test_oeis_14854_duplicate_of_a398356(self) -> None:
        for idx, k in enumerate(range(2, 7)):
            masks = build_prime_product_adj(2 * k, delta=+1, coeff=1)
            self.assertEqual(
                count_undirected_cycles_anchored(2 * k, masks, anchor=0),
                A398356_K2_11_DUP_OEIS_14854[idx],
            )

    def test_a229232_n13_degree_one_collapse(self) -> None:
        masks13 = build_prime_product_adj(13, delta=-1, coeff=1)
        self.assertEqual(masks13[12], 1 << 7)
        self.assertEqual(count_undirected_cycles_anchored(13, masks13, anchor=0), 0)
        self.assertEqual(A229232_N3_14[10], 0)

    def test_sun_finite_field_threshold_and_duality(self) -> None:
        for idx, q in enumerate(PRIME_POWERS_LE_25):
            if q <= 7:
                self.assertEqual(SUN_FF_PRIM_MINUS_LE_25[idx], 0)
                self.assertEqual(SUN_FF_PRIM_PLUS_LE_25[idx], 0)
            else:
                self.assertGreater(SUN_FF_PRIM_MINUS_LE_25[idx], 0)
                self.assertGreater(SUN_FF_PRIM_PLUS_LE_25[idx], 0)
            if q % 2 == 0 or q % 4 == 1:
                self.assertEqual(SUN_FF_PRIM_MINUS_LE_25[idx], SUN_FF_PRIM_PLUS_LE_25[idx])
        idx19 = PRIME_POWERS_LE_25.index(19)
        self.assertNotEqual(SUN_FF_PRIM_MINUS_LE_25[idx19], SUN_FF_PRIM_PLUS_LE_25[idx19])
        idx25 = PRIME_POWERS_LE_25.index(25)
        self.assertEqual(SUN_FF_PRIM_MINUS_LE_25[idx25], 41669075254)
        self.assertEqual(SUN_FF_PRIM_PLUS_LE_25[idx25], 41669075254)

    def test_sun_finite_field_edge_count_formula_q19_asymmetry(self) -> None:
        info19 = build_finite_field_tables(19)
        em = sum(bin(v).count("1") for v in info19["adj_minus"]) // 2
        ep = sum(bin(v).count("1") for v in info19["adj_plus"]) // 2
        self.assertEqual(em, 51)
        self.assertEqual(ep, 52)

    def test_full_runner_report(self) -> None:
        rep = run_all_verifications()
        self.assertEqual(rep["status"], "CARBON_COI0_OEIS50318_AND_SUN_FF_ALL_PASSED")


if __name__ == "__main__":
    unittest.main()
