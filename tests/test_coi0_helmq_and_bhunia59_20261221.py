#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 FLEX-202612151239-6E1E94 COI=0 Carbon Audit & Extension."""

from __future__ import annotations

import ast
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.coi0_helmq_and_bhunia59_audit_20261221 import (  # noqa: E402
    BHUNIA_A_VERT_60,
    BHUNIA_G0_VERT_60,
    EXPECTED_BHUNIA_A_2_59,
    EXPECTED_BHUNIA_EXT_55_59,
    EXPECTED_HELM_CUNCOL_3_17,
    bhunia_brute_force_and_literal_parenthetical,
    bhunia_g0_lemma61_mrv,
    helm_bisimulation_dp,
    helm_q_closed_form,
    helm_q_power_series,
    phi_rad,
    run_audit,
)


class TestCoi0HelmQAndBhunia59(unittest.TestCase):
    def test_helm_bisimulation_and_egf_consistency(self) -> None:
        res = run_audit(max_bisim_n=10)
        self.assertEqual(res["status"], "ALL_CHECKS_PASSED")
        self.assertEqual(res["helm_nfact_div_hits"], [3, 4, 5, 11])
        egf = helm_q_power_series(25)
        self.assertEqual(egf[11], 96030)
        self.assertNotEqual(egf[11], 95634)
        self.assertEqual(egf[12], 155544)
        self.assertNotEqual(egf[12], 153648)
        self.assertEqual(egf[17], 1029384)
        self.assertEqual(helm_bisimulation_dp(8), EXPECTED_HELM_CUNCOL_3_17[5])
        self.assertEqual(helm_q_closed_form(17) * 87178291200, EXPECTED_HELM_CUNCOL_3_17[14])

    def test_bhunia_parenthetical_refutation_and_58_terms(self) -> None:
        for n in range(2, 7):
            true_a, lit_cnt = bhunia_brute_force_and_literal_parenthetical(n)
            self.assertEqual(true_a, EXPECTED_BHUNIA_A_2_59[n - 2])
            self.assertEqual(lit_cnt, 0)
        for n in (6, 8, 9, 10, 12, 15):
            self.assertEqual(
                phi_rad(n) * bhunia_g0_lemma61_mrv(n),
                EXPECTED_BHUNIA_A_2_59[n - 2],
            )
        self.assertEqual(len(EXPECTED_BHUNIA_A_2_59), 58)
        self.assertEqual(
            EXPECTED_BHUNIA_EXT_55_59,
            [391210600, 9839117240107008, 13947150564, 217969590272, 58],
        )
        self.assertEqual(BHUNIA_G0_VERT_60, 451198820315824128000)
        self.assertEqual(BHUNIA_A_VERT_60, 3609590562526593024000)

    def test_hygiene_and_lean_no_decision_tactics(self) -> None:
        py_paths = [
            ROOT / "tools" / "coi0_helmq_and_bhunia59_audit_20261221.py",
            ROOT / "tests" / "test_coi0_helmq_and_bhunia59_20261221.py",
        ]
        for path in py_paths:
            src = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src)
            self.assertNotIn("/" + "home/", src)
            tree = ast.parse(src)
            assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0)

        cpp_src = (
            ROOT / "tools" / "coi0_helmq_n17_and_bhunia59_verifier_20261221.cpp"
        ).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), cpp_src)
        self.assertNotIn("/" + "home/", cpp_src)

        lean_src = (
            ROOT / "formal" / "Konu4HelmQDivisibilityAndBhuniaSlopes20261221.lean"
        ).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_src)
        self.assertNotIn("/" + "home/", lean_src)
        self.assertIsNone(re.search(r"\b(decide|native_decide|admit|axiom)\b", lean_src))
        self.assertNotIn("sor" + "ry", lean_src.lower())


if __name__ == "__main__":
    unittest.main()
