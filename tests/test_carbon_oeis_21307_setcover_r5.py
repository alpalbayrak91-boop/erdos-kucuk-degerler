#!/usr/bin/env python3
"""Unit tests for clean-room Carbon COI=0 verifier of OEIS-21307-BBE819-1."""

from __future__ import annotations

import importlib.util
import pathlib
import unittest


def _load_verifier():
    root = pathlib.Path(__file__).resolve().parents[1]
    mod_path = root / "tools" / "carbon_OEIS-21307-BBE819-1_verify.py"
    spec = importlib.util.spec_from_file_location("carbon_oeis_21307_verify", mod_path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class TestCarbonOeis21307SetCoverR5(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.mod = _load_verifier()

    def test_primal_vs_dyadic_and_closed_form_small_h(self) -> None:
        for r in range(1, 7):
            for h in range(r, 12):
                p = self.mod.primal_gf2_rank(h, r)
                d = self.mod.dyadic_carry_tree_gf2_rank(h, r)
                self.assertEqual(p, d, f"Mismatch at h={h}, r={r}")

    def test_candidate_12_terms_and_h17_extension(self) -> None:
        seq = [self.mod.andre_reflection_closed_form_r5(h) for h in range(5, 18)]
        self.assertEqual(
            seq,
            [1, 2, 8, 16, 46, 92, 232, 464, 1094, 2188, 4960, 9920, 21932],
        )
        dyadic_seq = [self.mod.dyadic_carry_tree_gf2_rank(h, 5) for h in range(5, 18)]
        self.assertEqual(seq, dyadic_seq)
        gf_seq = self.mod.rational_gf_r5_terms(100)
        closed_100 = [self.mod.andre_reflection_closed_form_r5(h) for h in range(5, 105)]
        self.assertEqual(gf_seq, closed_100)

    def test_ninth_term_triple_split_1092_1093_1094(self) -> None:
        r4_prefix9 = [self.mod.primal_gf2_rank(h, 4) for h in range(4, 13)]
        r5_prefix9 = [self.mod.primal_gf2_rank(h, 5) for h in range(5, 14)]
        self.assertEqual(r4_prefix9[:8], r5_prefix9[:8])
        self.assertEqual(r4_prefix9[8], 1092)
        self.assertEqual(self.mod.a182542_term(4), 1093)
        self.assertEqual(r5_prefix9[8], 1094)

    def test_universal_reflection_family_pow2_and_pow2_plus_1(self) -> None:
        for m_exp in (0, 1, 2, 3):
            r_pow = 1 << m_exp
            r_plus = r_pow + 1
            for h in range(1, 24):
                rk_pow = self.mod.dyadic_carry_tree_gf2_rank(h, r_pow)
                rk_plus = self.mod.dyadic_carry_tree_gf2_rank(h, r_plus)
                self.assertEqual(
                    (1 << h) - 2 * rk_pow,
                    self.mod.andre_reflection_walks(h, r_pow, r_pow),
                )
                self.assertEqual(
                    (1 << (h - 1)) - rk_plus,
                    self.mod.andre_reflection_walks(h - 1, r_pow, 3 * r_pow),
                )

    def test_offset_and_sha256_contract(self) -> None:
        report = self.mod.build_verification_report(include_z17_orbit=False)
        self.assertEqual(report["mathematical_offset"], 5)
        self.assertEqual(report["oeis_offset_spec"], "5,2")
        self.assertEqual(
            report["verified_terms_sha256"],
            "eac0fa63869145b5440591fa64085ae1c1a6ab02079fccccb1b07746eaf84a06",
        )


if __name__ == "__main__":
    unittest.main()
