# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for Set Cover X_{h,R} even-gap GF(2) corank & Pure-AST WL-2 Vendi gate."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.k4_setcover_evengap_gf2_corank_vendi import (
    VERIFIED_EVENGAP_TABLES,
    active_ncols,
    audit_pure_ast_gate,
    compute_wl2_ast_vendi,
    disjoint_dual_bitset_gf2_rank,
    dyadic_closed_form_rank_corank,
    evaluate_setcover_evengap_corank_vendi_gate,
    nu_dyadic_kernel,
    roth_sylvester_lucas_block_rank,
    run_full_evengap_verification,
    sharpened_even_gap_bound,
    verify_even_r_pascal_doubling_law,
    verify_nilpotent_and_canonical_block,
)


class TestSetCoverEvenGapGF2CorankVendi(unittest.TestCase):
    def test_pure_ast_zero_co_names_and_zero_chr36(self) -> None:
        audit = audit_pure_ast_gate()
        self.assertTrue(audit["is_pure_ast"], audit)
        self.assertEqual(audit["arg_count"], 6)
        self.assertEqual(audit["co_names"], [])
        self.assertEqual(audit["call_count"], 0)
        self.assertEqual(audit["try_count"], 0)
        self.assertEqual(audit["assert_count"], 0)
        self.assertEqual(Path(__file__).read_bytes().count(36), 0)
        tool_path = ROOT / "tools" / "k4_setcover_evengap_gf2_corank_vendi.py"
        self.assertEqual(tool_path.read_bytes().count(36), 0)

    def test_gate_rejections_and_invariant_guards(self) -> None:
        # -35000 bool / None / non-integer / NaN / Inf rejections across all 6 slots
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(True, 4, 3797, 1092, 4000, 4000),
            -35000,
        )
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(12, False, 3797, 1092, 4000, 4000),
            -35000,
        )
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(12, 4, None, 1092, 4000, 4000),
            -35000,
        )
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(12, 4, 3797, 1092.5, 4000, 4000),
            -35000,
        )
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(12, 4, 3797, 1092, float("nan"), 4000),
            -35000,
        )
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(12, 4, 3797, 1092, 4000, float("inf")),
            -35000,
        )
        # -31000 range rejections
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(12, 0, 3797, 1092, 4000, 4000),
            -31000,
        )
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(3, 4, 10, 5, 4000, 4000),
            -31000,
        )
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(65, 5, 100, 50, 4000, 4000),
            -31000,
        )
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(12, 4, 100, 101, 4000, 4000),
            -31000,
        )
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(12, 4, 3797, 1092, 999, 4000),
            -31000,
        )
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(12, 4, 3797, 1092, 4000, 64001),
            -31000,
        )
        # 0 missing-gate / invariant failures
        # Odd gap h=13, R=4 (gap=9) -> 0
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(13, 4, 7099, 2184, 4000, 4000),
            0,
        )
        # Zero gap h=4, R=4 -> 0
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(4, 4, 1, 1, 4000, 4000),
            0,
        )
        # Zero corank ncols == rank -> 0
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(6, 4, 8, 8, 4000, 4000),
            0,
        )
        # Violation of universal X^2 = 0 half-cube bound (2 * rank > 2^h) -> 0
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(6, 4, 50, 33, 4000, 4000),
            0,
        )
        # Vendi q1 or q2 below 3000 milli -> 0
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(12, 4, 3797, 1092, 2999, 4000),
            0,
        )
        self.assertEqual(
            evaluate_setcover_evengap_corank_vendi_gate(12, 4, 3797, 1092, 4000, 2999),
            0,
        )

    def test_gate_monotonicity_bounds_and_strict_supermodularity(self) -> None:
        # Minimum admissible point: h=3, R=1 (gap=2), ncols=7, rank=4 (corank=3), v1=3000, v2=3000
        min_bps = evaluate_setcover_evengap_corank_vendi_gate(3, 1, 7, 4, 3000, 3000)
        self.assertEqual(min_bps, 60000)
        # Saturated maximum point: h=16, R=4 (gap=12), ncols=64839, rank=21624 (corank=43215), v1=8000, v2=8000
        max_bps = evaluate_setcover_evengap_corank_vendi_gate(16, 4, 64839, 21624, 8000, 8000)
        self.assertEqual(max_bps, 72000)

        # Strict supermodularity on (gap, corank) and (v1, v2)
        f_00 = evaluate_setcover_evengap_corank_vendi_gate(20, 18, 200, 199, 3000, 3000)
        f_10 = evaluate_setcover_evengap_corank_vendi_gate(20, 10, 200, 199, 3000, 3000)
        f_01 = evaluate_setcover_evengap_corank_vendi_gate(20, 18, 2500, 100, 3000, 3000)
        f_11 = evaluate_setcover_evengap_corank_vendi_gate(20, 10, 2500, 100, 3000, 3000)
        self.assertLessEqual(f_00, f_10)
        self.assertLessEqual(f_00, f_01)
        self.assertGreater(f_11 + f_00, f_10 + f_01)

        g_00 = evaluate_setcover_evengap_corank_vendi_gate(12, 4, 3797, 1092, 3000, 3000)
        g_10 = evaluate_setcover_evengap_corank_vendi_gate(12, 4, 3797, 1092, 6000, 3000)
        g_01 = evaluate_setcover_evengap_corank_vendi_gate(12, 4, 3797, 1092, 3000, 6000)
        g_11 = evaluate_setcover_evengap_corank_vendi_gate(12, 4, 3797, 1092, 6000, 6000)
        self.assertGreater(g_11 + g_00, g_10 + g_01)

    def test_nilpotent_canonical_block_and_even_r_pascal_doubling(self) -> None:
        blk = verify_nilpotent_and_canonical_block(max_m=5)
        self.assertEqual(blk["total_residual"], 0)
        self.assertGreaterEqual(blk["nilpotent_checked"], 21)
        self.assertGreaterEqual(blk["even_block_checked"], 12)
        self.assertEqual(blk["smith_r1_checked"], 3)

        pas = verify_even_r_pascal_doubling_law(max_r_half=12, max_k=10)
        self.assertEqual(pas["mismatches"], 0)
        self.assertEqual(pas["pairs_checked"], 120)

    def test_triple_engine_evengap_tables_and_regime_transitions(self) -> None:
        # Verify all 6 even-gap regimes 2k in {2, 4, 6, 8, 10, 12}
        for gap in (2, 4, 6, 8, 10, 12):
            for r_val, h_val, exp_nc, exp_rk, exp_co in VERIFIED_EVENGAP_TABLES[gap]:
                self.assertEqual(active_ncols(h_val, r_val), exp_nc)
                self.assertEqual(
                    dyadic_closed_form_rank_corank(h_val, r_val),
                    (exp_nc, exp_rk, exp_co),
                )
                self.assertLessEqual(exp_rk, sharpened_even_gap_bound(h_val, r_val))
                if h_val <= 11:
                    self.assertEqual(
                        disjoint_dual_bitset_gf2_rank(h_val, r_val),
                        (exp_nc, exp_rk, exp_co),
                    )
                    self.assertEqual(
                        roth_sylvester_lucas_block_rank(h_val, r_val),
                        (exp_nc, exp_rk, exp_co),
                    )

        # Verify 2k = 8 symmetry breaking and OEIS A176222 / A006516 exact laws
        self.assertEqual(dyadic_closed_form_rank_corank(12, 4), (3797, 1092, 2705))
        self.assertEqual(sharpened_even_gap_bound(12, 4), 1093)
        self.assertEqual(dyadic_closed_form_rank_corank(13, 5), (7099, 1094, 6005))
        # OEIS A176222 at 2k = 2: corank(R+2, R) = ((R+3)^2 - 3*(R+3) + 1 + (-1)^(R+3)) // 2
        for r_val in range(0, 20):
            _, _, co_val = dyadic_closed_form_rank_corank(r_val + 2, r_val)
            n = r_val + 3
            a176222 = (n * n - 3 * n + 1 + (-1 if (n % 2 == 1) else 1)) // 2
            self.assertEqual(co_val, a176222)
        # OEIS A006516 at R = 2: rank(2k+2, 2) = 2^(2k+1) - 2^k
        for k_half in range(0, 15):
            _, rk_val, _ = dyadic_closed_form_rank_corank(2 * k_half + 2, 2)
            self.assertEqual(rk_val, (1 << (2 * k_half + 1)) - (1 << k_half))
        # Verify nu_dyadic_kernel values at R = 5
        self.assertEqual([nu_dyadic_kernel(5, s) for s in range(7)], [1, 0, 1, 0, 2, 0, 2])

    def test_wl2_vendi_above_3_and_full_verification(self) -> None:
        vendi = compute_wl2_ast_vendi()
        self.assertGreaterEqual(vendi["vs1"], 3.0)
        self.assertGreaterEqual(vendi["vs2"], 3.0)
        summary = run_full_evengap_verification(run_cpp17=False)
        self.assertEqual(summary["chr36_count"], 0)
        self.assertGreaterEqual(summary["showcase_gate_score_bps"], 60000)


if __name__ == "__main__":
    unittest.main()
