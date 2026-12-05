# SPDX-FileCopyrightText: 2026 AlpLab Research (Alp Albayrak, ORCID 0009-0008-9737-4477)
# SPDX-License-Identifier: MIT
"""Unit tests for Section 5 SP+IR Block-Splitting Mechanism & WGSP Witness (arXiv:2612.04968v1)."""
from __future__ import annotations

import pathlib
import unittest

from tools.konu12_spd_section5_bowtie_sp_ir import (
    build_sharp_adversarial_profile,
    build_unidirectional_16bp_witness_4_6,
    count_blocking_pairs,
    exact_k23_census,
    get_minimal_wgsp_violation_witness_4_6,
    is_individually_rational,
    run_section5_bowtie_sp_ir,
    verify_individual_sp_and_ir_4_6,
    verify_section5_scaling,
    verify_section5_suite,
)


class TestKonu12SpdSection5BowtieSpIr(unittest.TestCase):
    def test_exact_k23_census_and_global_4_6_bound(self) -> None:
        res = exact_k23_census()
        self.assertEqual(res["k23_total_profiles"], 32000)
        self.assertEqual(res["k23_spanning_trees"], 12)
        self.assertEqual(res["k23_distinct_bp_vectors"], 106)
        self.assertEqual(
            res["crossed_p5_joint_bp_pairs"],
            [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)],
        )
        self.assertTrue(res["crossed_p5_product_always_zero"])
        self.assertEqual(res["k23_two_saving_tree_pairs"], 3)
        self.assertEqual(res["exact_4_6_global_max_bp"], 14)

    def test_minimal_two_worker_wgsp_violation_witness_4_6(self) -> None:
        w = get_minimal_wgsp_violation_witness_4_6()
        self.assertEqual(w["coalition"], ["w0", "w2"])
        self.assertEqual(w["true_taus"], (0, 0))
        self.assertEqual(w["true_w_match"], [0, None, 3, 4])
        self.assertEqual(w["joint_taus"], (1, 1))
        self.assertEqual(w["joint_w_match"], [1, None, 4, 3])
        self.assertFalse(w["w0_unilateral_gain"])
        self.assertFalse(w["w2_unilateral_gain"])
        self.assertTrue(w["w0_strict_gain"])
        self.assertTrue(w["w2_strict_gain"])
        self.assertTrue(w["wgsp_violated"])

    def test_unidirectional_refutation_hits_16_bp(self) -> None:
        uni = build_unidirectional_16bp_witness_4_6()
        self.assertEqual(uni["blocking_pairs"], 16)
        self.assertTrue(uni["exceeds_thm3_by_one"])

    def test_individual_sp_and_ir_stress_4_6(self) -> None:
        st = verify_individual_sp_and_ir_4_6(num_profiles=80, misreports_per_agent=12, seed=20261205)
        self.assertEqual(st["ir_violations"], 0)
        self.assertEqual(st["sp_violations"], 0)
        self.assertTrue(st["bound_14_respected"])

    def test_scaling_and_balanced_5x5_extension(self) -> None:
        rows = verify_section5_scaling()
        by_mn = {(r["m"], r["n"]): r for r in rows}
        self.assertEqual(by_mn[(4, 6)]["attained_bp"], 14)
        self.assertEqual(by_mn[(5, 5)]["attained_bp"], 15)
        self.assertEqual(by_mn[(5, 6)]["attained_bp"], 19)
        for r in rows:
            self.assertTrue(r["sharp_match"])
            m_val, n_val = int(r["m"]), int(r["n"])
            wp, fp = build_sharp_adversarial_profile(m_val, n_val)
            wm, fm, _ = run_section5_bowtie_sp_ir(m_val, n_val, wp, fp)
            self.assertTrue(is_individually_rational(m_val, n_val, wp, fp, wm, fm))
            self.assertEqual(
                count_blocking_pairs(m_val, n_val, wp, fp, wm, fm),
                (m_val - 1) * (n_val - 1) - 1,
            )

    def test_full_suite_and_lexical_hygiene(self) -> None:
        rep = verify_section5_suite()
        self.assertEqual(rep["status"], "PASS")
        root = pathlib.Path(__file__).resolve().parent.parent
        for rel in (
            "tools/konu12_spd_section5_bowtie_sp_ir.py",
            "tests/test_konu12_spd_section5_bowtie_sp_ir.py",
            "formal/Konu12SpdSection5BowtieSoundness.lean",
        ):
            target = root / rel
            self.assertTrue(target.exists())
            txt = target.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)


if __name__ == "__main__":
    unittest.main()
