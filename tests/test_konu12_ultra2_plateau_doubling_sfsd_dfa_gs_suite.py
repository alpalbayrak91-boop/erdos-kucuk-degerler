#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Strict (-O -W error) unit tests for KONU-12 Dalga-9 (ultra-2, COI=0):
Double-Equator Percolation Partition, Width-3 General-n & Even-n=4 Plateau-Top
Closed Forms, and 3x COI=0 Independent Audits & Repairs.
"""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import konu12_ultra2_plateau_doubling_sfsd_dfa_gs_suite as suite  # noqa: E402


class TestKonu12Dalga9Suite(unittest.TestCase):
    def test_kv_double_equator_partition_and_doubling(self) -> None:
        for n, h_half in ((3, 2), (3, 4), (5, 2), (4, 3)):
            res = suite.audit_kv_double_equator_partition(n, h_half)
            self.assertEqual(res["omitboth"], 0)
            self.assertEqual(res["hitboth"], 0)
            self.assertEqual(res["omit0"], res["c2_mob"])
            self.assertEqual(res["omit0_sub"], res["c2_mob"])
            self.assertEqual(res["omith"], res["c2_mob"])
            self.assertEqual(res["tot_kv"], 2 * res["c2_mob"])

    def test_width3_general_n_closed_forms(self) -> None:
        for m in (1, 2, 3):
            n = 2 * m + 1
            _, cm = suite.exact_c2_folded_or_direct("Mob", n, 3)
            _, cke = suite.exact_c2_folded_or_direct("KE", n, 3)
            self.assertEqual(cm, suite.c2_mob_odd_w3_closed(m))
            self.assertEqual(cke, suite.c2_ke_odd_w3_closed(m))
        for m in range(1, 15):
            self.assertEqual(
                suite.c2_mob_odd_w3_closed(m + 3) + 12 * suite.c2_mob_odd_w3_closed(m + 1),
                6 * suite.c2_mob_odd_w3_closed(m + 2) + 8 * suite.c2_mob_odd_w3_closed(m),
            )
            self.assertEqual(
                suite.c2_ke_odd_w3_closed(m + 2) + 9 * suite.c2_ke_odd_w3_closed(m),
                6 * suite.c2_ke_odd_w3_closed(m + 1),
            )
            self.assertEqual(suite.c2_kv_odd_w4_closed(m), 2 * suite.c2_mob_odd_w3_closed(m))

    def test_even_n4_plateau_closed_forms_and_ogfs(self) -> None:
        for r in (1, 2):
            _, cm4 = suite.exact_c2_folded_or_direct("Mob", 4, 4 * r + 1)
            _, cke4 = suite.exact_c2_folded_or_direct("KE", 4, 4 * r + 1)
            self.assertEqual(cm4, suite.c2_mob4_plateau_closed(r))
            self.assertEqual(cke4, suite.c2_ke4_plateau_closed(r))
        self.assertEqual(
            [suite.c2_mob4_plateau_closed(r) for r in range(1, 7)],
            suite.CERTIFIED_MOB4_R1_TO_6,
        )
        self.assertEqual(
            [suite.c2_kv4_plateau_closed(r) for r in range(1, 5)],
            suite.CERTIFIED_KV4_R1_TO_4,
        )
        self.assertEqual(
            [suite.c2_ke4_plateau_closed(r) for r in range(1, 7)],
            suite.CERTIFIED_KE4_R1_TO_6,
        )
        mob_ogf = suite.mob4_reduced_ogf_terms(12)
        ke_ogf = suite.ke4_reduced_ogf_terms(12)
        for idx in range(12):
            self.assertEqual(8 * mob_ogf[idx], suite.c2_mob4_plateau_closed(idx + 1))
            self.assertEqual(8 * ke_ogf[idx], suite.c2_ke4_plateau_closed(idx + 1))

    def test_audit1_crime_punishment_dfa_orthogonality(self) -> None:
        res = suite.audit_crime_punishment_dfa_decomposition()
        self.assertLess(res["orthogonality_abs_err"], 1e-7)
        self.assertLess(res["cross_term_abs"], 1e-8)
        self.assertLess(res["step_variance_share"], 0.08)
        self.assertGreater(res["sim_alpha_raw"], 0.68)
        self.assertGreater(res["sim_alpha_resid"], 0.66)
        self.assertLess(abs(res["sim_alpha_raw"] - res["sim_alpha_resid"]), 0.05)
        self.assertLess(res["sim_alpha_within_shuf"], 0.62)

    def test_audit2_sfsd_parity_and_sawtooth_drops(self) -> None:
        for n in range(1, 13):
            a_val, cyc_val, non_alt = suite.independent_sfsd_dp(n)
            self.assertEqual(a_val, suite.CERTIFIED_A_SFSD_1_TO_23[n - 1])
            if n % 2 == 1 and n <= 11:
                self.assertEqual(non_alt, 0)
                if n >= 3:
                    self.assertEqual(cyc_val, 0)
            elif n % 2 == 0:
                self.assertEqual(cyc_val, suite.CERTIFIED_C_SFSD_EVEN_2_TO_22[n // 2 - 1])
        # Verify triple consecutive even->odd sawtooth drops at 18>19, 20>21, 22>23:
        for even_n in (18, 20, 22):
            self.assertGreater(
                suite.CERTIFIED_A_SFSD_1_TO_23[even_n - 1],
                suite.CERTIFIED_A_SFSD_1_TO_23[even_n],
            )

    def test_audit3_truncated_gs_ir_reversal_and_manipulation(self) -> None:
        res = suite.audit_truncated_gale_shapley_ir_reversal(n=40, trials=200, seed=20261206)
        self.assertLess(res["k3_match_rate"], 0.90)
        self.assertLess(res["k3_proposer_cond"], 2.0)
        self.assertGreater(res["k3_proposer_full_ir"], res["kn_proposer_full_ir"] + 2.5)
        self.assertGreater(res["k3_receiver_full_ir"], res["kn_receiver_full_ir"] + 6.0)
        self.assertEqual(res["manip_markets_verified"], 9.0)

    def test_artifact_hygiene_zero_ascii36_and_zero_host_paths(self) -> None:
        paths = [
            REPO_ROOT / "formal" / "Konu12PlateauDoublingEvenN4AndAudits.lean",
            REPO_ROOT / "tools" / "konu12_ultra2_plateau_doubling_sfsd_dfa_gs_suite.py",
            REPO_ROOT / "tests" / "test_konu12_ultra2_plateau_doubling_sfsd_dfa_gs_suite.py",
        ]
        report_path = REPO_ROOT / "konu12" / "konu12_ultra2_dalga9_plato_ciftleme_sfsd23_rapor.md"
        if report_path.exists():
            paths.append(report_path)
        lean_src = paths[0].read_text(encoding="utf-8")
        self.assertEqual(lean_src.count("\ntheorem "), 20)
        for bad_kw in ("sorry", "decide", "Classical", "axiom "):
            self.assertNotIn(bad_kw, lean_src)
        for p in paths:
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"ASCII-36 found in {p.name}")
            self.assertNotIn("/" + "home/", txt, f"Host path found in {p.name}")


if __name__ == "__main__":
    unittest.main()
