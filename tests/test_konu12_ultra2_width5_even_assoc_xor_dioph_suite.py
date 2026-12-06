#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Strict (-O -W error) unit tests for KONU-12 Dalga-10 (ultra-2, COI=0):
Width-5 Even-Circumference Closed Forms & n=14 Helical Phase Transition,
Associahedron GF(2) n=1..10 & Parity Laws, Adjacent-XOR 2^k-5 Transvection,
and Prime-Shifted Diophantine M_+(n) m(1..9) Extension.
"""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import konu12_ultra2_width5_even_assoc_xor_dioph_suite as suite  # noqa: E402


class TestKonu12Dalga10Suite(unittest.TestCase):
    def test_mob_and_kv_even_w5_closed_forms_and_ogf(self) -> None:
        for m in (2, 3, 4):
            self.assertEqual(suite.exact_c2_even_w5("Mob", m), suite.c2_mob_even_w5_closed(m))
        self.assertEqual(
            [suite.c2_mob_even_w5_closed(m) for m in range(2, 10)],
            suite.CERTIFIED_MOB_EVEN_W5_M2_TO_9,
        )
        self.assertEqual(
            [suite.c2_kv_even_w6_closed(m) for m in (2, 3, 4)],
            suite.CERTIFIED_KV_EVEN_W6_M2_TO_4,
        )
        ogf = suite.mob_even_w5_reduced_ogf_terms(12)
        for k in range(12):
            m = k + 2
            self.assertEqual(4 * m * ogf[k], suite.c2_mob_even_w5_closed(m))

    def test_ke_even_w5_prehelical_exact_and_n14_phase_transition(self) -> None:
        for m in (2, 3, 4):
            self.assertEqual(
                suite.exact_c2_even_w5("KE", m),
                suite.CERTIFIED_KE_EVEN_W5_M2_TO_9[m - 2],
            )
        defects = [
            suite.ke_even_w5_prehelical_reduced(m)
            - (suite.CERTIFIED_KE_EVEN_W5_M2_TO_9[m - 2] // (4 * m))
            for m in range(2, 10)
        ]
        self.assertEqual(defects[:5], [0, 0, 0, 0, 0])
        self.assertEqual(defects[5:], [4, 56, 460])

    def test_audit1_associahedron_gf2_parity_and_even_lightsout(self) -> None:
        for n in range(1, 7):
            nc, no, even_sol = suite.independent_associahedron_dyck_gf2(n)
            self.assertEqual(nc, suite.CERTIFIED_ASSOC_CLOSED_1_TO_10[n - 1])
            self.assertEqual(no, suite.CERTIFIED_ASSOC_OPEN_1_TO_10[n - 1])
            cn = suite.catalan_number(n)
            self.assertEqual(no % 2, cn % 2)
            if n == 2:
                self.assertFalse(even_sol)
                self.assertEqual(nc % 2, 1)
            elif n >= 3:
                self.assertEqual(nc % 2, 0)
                if n % 2 == 0:
                    self.assertTrue(even_sol)
        # Verify certified n=1..10 parity invariants across all 10 terms:
        for n in range(1, 11):
            cn = suite.catalan_number(n)
            self.assertEqual(suite.CERTIFIED_ASSOC_OPEN_1_TO_10[n - 1] % 2, cn % 2)
            if n >= 3:
                self.assertEqual(suite.CERTIFIED_ASSOC_CLOSED_1_TO_10[n - 1] % 2, 0)

    def test_audit2_adjacent_xor_and_transvection_bijection(self) -> None:
        for n in range(1, 8):
            l0, c0 = suite.independent_adj_xor_counts(list(range(n)))
            l1, c1 = suite.independent_adj_xor_counts(list(range(1, n + 1)))
            self.assertEqual(l0, suite.CERTIFIED_X_LIN0_1_TO_12[n - 1])
            self.assertEqual(l1, suite.CERTIFIED_X_LIN1_1_TO_12[n - 1])
            self.assertEqual(c0, suite.CERTIFIED_X_CYC0_1_TO_12[n - 1])
            self.assertEqual(c1, suite.CERTIFIED_X_CYC1_1_TO_12[n - 1])
        # Verify n=11 exact equality resonance and n=12 sign-flip crossover:
        self.assertEqual(suite.CERTIFIED_X_LIN0_1_TO_12[10], suite.CERTIFIED_X_LIN1_1_TO_12[10])
        self.assertEqual(suite.CERTIFIED_X_CYC0_1_TO_12[10], suite.CERTIFIED_X_CYC1_1_TO_12[10])
        self.assertLess(suite.CERTIFIED_X_LIN0_1_TO_12[9], suite.CERTIFIED_X_LIN1_1_TO_12[9])
        self.assertGreater(suite.CERTIFIED_X_LIN0_1_TO_12[11], suite.CERTIFIED_X_LIN1_1_TO_12[11])
        # Verify explicit transvection bijection {0..2^k-6} <-> {1..2^k-5} for k = 3..7:
        for k in range(3, 8):
            n_res = (1 << k) - 5
            d = n_res
            s0 = list(range(n_res))
            img = sorted(suite.transvection_2k_minus_5(k, x) for x in s0)
            self.assertEqual(img, list(range(1, n_res + 1)))
            for x in s0:
                self.assertEqual(
                    suite.transvection_2k_minus_5(k, suite.transvection_2k_minus_5(k, x)),
                    x,
                )
            for x in range(min(n_res, 24)):
                for y in range(min(n_res, 24)):
                    tx = suite.transvection_2k_minus_5(k, x)
                    ty = suite.transvection_2k_minus_5(k, y)
                    z = x ^ y
                    expected = (z ^ d) if ((z >> 2) & 1) else z
                    self.assertEqual(tx ^ ty, expected)

    def test_audit3_prime_diophantine_cliques_m1_to_9(self) -> None:
        res = suite.audit_prime_diophantine_cliques(180)
        self.assertEqual(res["bad_1mod6_neighbors"], 0)
        found = res["found_m_1_to_8"]
        assert isinstance(found, dict)
        for k in range(1, 9):
            self.assertEqual(found[k], suite.CERTIFIED_DIOPH_MIN_CLIQUES_1_TO_9[k][0])
        self.assertEqual(res["m9_witness_max"], 390)

    def test_artifact_hygiene_and_cumulative_200_lean_theorems(self) -> None:
        paths = [
            REPO_ROOT / "formal" / "Konu12Width5EvenAndAudits.lean",
            REPO_ROOT / "tools" / "konu12_ultra2_width5_even_assoc_xor_dioph_suite.py",
            REPO_ROOT / "tests" / "test_konu12_ultra2_width5_even_assoc_xor_dioph_suite.py",
        ]
        report_path = REPO_ROOT / "konu12" / "konu12_ultra2_dalga10_genislik5_assoc10_xor12_rapor.md"
        if report_path.exists():
            paths.append(report_path)
        lean_src = paths[0].read_text(encoding="utf-8")
        self.assertEqual(lean_src.count("\ntheorem "), 22)
        for bad_kw in ("sorry", "decide", "Classical", "axiom "):
            self.assertNotIn(bad_kw, lean_src)
        for p in paths:
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"ASCII-36 found in {p.name}")
            self.assertNotIn("/" + "home/", txt, f"Host path found in {p.name}")


if __name__ == "__main__":
    unittest.main()
