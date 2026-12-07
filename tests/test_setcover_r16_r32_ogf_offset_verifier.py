#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for tools/setcover_r16_r32_ogf_offset_verifier.py (zero chr(36))."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.setcover_r16_r32_ogf_offset_verifier import (  # noqa: E402
    analyze_two_pow_candidate,
    audit_r8_r9_candidates,
    canonical_terms_sha256,
    chebyshev_lucas_poly,
    compute_oeis_offset_tag,
    format_bfile,
    ogf_denominator_two_pow,
    poly_mul,
    poly_series_div,
    rank_c3_frobenius_block_gf2,
    rank_even_ogf_two_pow,
    rank_even_ogf_two_pow_plus_one,
    rank_kneser_schur_block_gf2,
    rank_pascal_half_period,
    rank_primal_subset_gf2,
    run_verification_suite,
    unrestricted_binomial_ceiling,
)


class TestSetCoverR16R32OgfOffsetVerifier(unittest.TestCase):
    def test_chebyshev_lucas_tower_and_ogf_difference_identity(self) -> None:
        self.assertEqual(chebyshev_lucas_poly(3), [1, -8, 20, -16, 2])
        self.assertEqual(
            chebyshev_lucas_poly(4),
            [1, -16, 104, -352, 660, -672, 336, -64, 2],
        )
        self.assertEqual(
            ogf_denominator_two_pow(4),
            [1, -20, 168, -768, 2068, -3312, 3024, -1408, 258, -8],
        )
        for m in (1, 2, 3, 4, 5):
            r_val = 1 << m
            n_terms = r_val + 6
            g_even = rank_even_ogf_two_pow(m, n_terms)
            g_odd_next = rank_even_ogf_two_pow_plus_one(m, n_terms)
            diff_direct = [g_odd_next[k] - g_even[k] for k in range(n_terms)]

            pm = chebyshev_lucas_poly(m)
            pm1 = chebyshev_lucas_poly(m + 1)
            den_prod = poly_mul([1, -4], poly_mul(pm, pm1))
            num_shift = [0] * (r_val + 1)
            num_shift[r_val] = 2
            diff_algebraic = poly_series_div(num_shift, den_prod, n_terms)
            self.assertEqual(diff_direct, diff_algebraic)
            self.assertEqual(diff_direct[:r_val], [0] * r_val)
            self.assertEqual(diff_direct[r_val], 2)

    def test_oeis_offset_0_2_convention(self) -> None:
        r16 = rank_even_ogf_two_pow(4, 10)
        r32 = rank_even_ogf_two_pow(5, 10)
        self.assertEqual(r16[:2], [1, 20])
        self.assertEqual(r32[:2], [1, 36])
        self.assertEqual(compute_oeis_offset_tag(r16, 0), ("%O A000000 0,2", 0, 2))
        self.assertEqual(compute_oeis_offset_tag(r32, 0), ("%O A000000 0,2", 0, 2))

    def test_r16_35_terms_dual_method_and_first_2adic_drop(self) -> None:
        res = analyze_two_pow_candidate(4, n_terms=35)
        self.assertEqual(res["first_2adic_drop_k"], 16)
        self.assertEqual(res["first_2adic_drop_h"], 48)
        self.assertEqual(
            res["prefix_9_sha256"],
            "93e94967c4b5140bf73deee019a074713a41329f884549e688a98d0c3db48530",
        )
        self.assertEqual(
            res["terms_sha256"],
            "cead876c636063f543cadf1a9b2f000a5474e0ea0fd6512e7fa191b9b7db8fc5",
        )
        tri = res["trifurcation_at_k_eq_R"]
        self.assertEqual(tri["rank_R"], 5993760282020)
        self.assertEqual(tri["unrestricted_ceiling_U"], 5993760282021)
        self.assertEqual(tri["rank_R_plus_1"], 5993760282022)
        self.assertEqual(res["terms"][17], 27126202533200)
        self.assertEqual(
            unrestricted_binomial_ceiling(16, 17) - res["terms"][17],
            52,
        )
        self.assertEqual(
            rank_pascal_half_period(4, 32),
            rank_c3_frobenius_block_gf2(80, 16),
        )
        self.assertEqual(res["terms"][32], 90413286692031831052048)

    def test_r32_35_terms_dual_method_and_first_2adic_drop(self) -> None:
        res = analyze_two_pow_candidate(5, n_terms=35)
        self.assertEqual(res["first_2adic_drop_k"], 32)
        self.assertEqual(res["first_2adic_drop_h"], 96)
        self.assertEqual(
            res["prefix_9_sha256"],
            "4daf0df576e84596564a787cf5bf80329c943c31aa8c83093681b659a43961ac",
        )
        self.assertEqual(
            res["terms_sha256"],
            "1cb8b0911ee5fedf366960c157c79f78ce294ae120c22475e3d1ee1395fd2e07",
        )
        tri = res["trifurcation_at_k_eq_R"]
        self.assertEqual(tri["rank_R"], 83158460314778522731373988)
        self.assertEqual(tri["unrestricted_ceiling_U"], 83158460314778522731373989)
        self.assertEqual(tri["rank_R_plus_1"], 83158460314778522731373990)
        self.assertEqual(res["terms"][33], 375614831975871075790926864)
        self.assertEqual(
            unrestricted_binomial_ceiling(32, 33) - res["terms"][33],
            100,
        )
        self.assertEqual(res["terms"][34], 1688288905414168914199536768)
        self.assertEqual(
            unrestricted_binomial_ceiling(32, 34) - res["terms"][34],
            5152,
        )

    def test_unreduced_kneser_schur_gf2_and_primal_small_h(self) -> None:
        for h in range(4, 10):
            self.assertEqual(
                rank_primal_subset_gf2(h, 4),
                rank_kneser_schur_block_gf2(h, 4),
            )
        self.assertEqual(
            [rank_kneser_schur_block_gf2(16 + d, 16) for d in range(7)],
            [1, 2, 20, 40, 232, 464, 2048],
        )
        self.assertEqual(
            [rank_kneser_schur_block_gf2(32 + d, 32) for d in range(6)],
            [1, 2, 36, 72, 704, 1408],
        )

    def test_r8_r9_dual_referee_hashes_and_bfile(self) -> None:
        audit = audit_r8_r9_candidates()
        self.assertEqual(audit["r8_even_15"][8], 1807780)
        self.assertEqual(audit["r9_even_15"][8], 1807782)
        self.assertEqual(audit["diag_gap8_1_to_13"][12], 7548)

        b16 = format_bfile(4, max_k=100)
        b32 = format_bfile(5, max_k=100)
        self.assertIn("16 5993760282020\n", b16)
        self.assertIn("32 83158460314778522731373988\n", b32)
        self.assertEqual(len([ln for ln in b16.splitlines() if ln and not ln.startswith("#")]), 101)
        self.assertEqual(len([ln for ln in b32.splitlines() if ln and not ln.startswith("#")]), 101)

    def test_full_suite_and_zero_ascii36_hygiene(self) -> None:
        suite = run_verification_suite(n_terms=35)
        self.assertEqual(suite["status"], "ALL_CHECKS_PASSED")
        target_files = [
            ROOT / "tools" / "setcover_r16_r32_ogf_offset_verifier.py",
            ROOT / "tests" / "test_setcover_r16_r32_ogf_offset_verifier.py",
            ROOT / "adaylar" / "OEIS_62924_CD8B64_1_R16_DUZELTILMIS.md",
            ROOT / "adaylar" / "OEIS_62924_CD8B64_2_R32_DUZELTILMIS.md",
        ]
        for path in target_files:
            if path.exists():
                content = path.read_text(encoding="utf-8")
                self.assertNotIn(chr(36), content, f"Forbidden chr(36) in {path}")
        self.assertEqual(len(canonical_terms_sha256([1, 20, 232])), 64)


if __name__ == "__main__":
    unittest.main()
