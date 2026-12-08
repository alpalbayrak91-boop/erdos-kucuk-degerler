#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit test suite for tools/b2_p9x9_t12_unsat_exact13_verifier.py (python3 -O -W error safe, chr(36) == 0)."""
from __future__ import annotations

import ast
import hashlib
import json
import shutil
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools import b2_p9x9_t12_unsat_exact13_verifier as mod


class TestB2P9x9T12UnsatExact13Verifier(unittest.TestCase):
    def test_01_hygiene_zero_chr36_zero_assert_and_lean_pure_init(self) -> None:
        paths = [
            Path(mod.__file__).resolve(),
            Path(__file__).resolve(),
            mod.LEAN_PROOF_PATH,
        ]
        hygiene = mod.audit_hygiene(paths)
        self.assertEqual(len(hygiene), 3)
        for info in hygiene.values():
            self.assertEqual(info["chr36_count"], 0)
            self.assertEqual(info["ast_assert_count"], 0)
        lean_txt = mod.LEAN_PROOF_PATH.read_text(encoding="utf-8")
        self.assertNotIn("import Mathlib", lean_txt)
        tree = ast.parse(Path(__file__).resolve().read_text(encoding="utf-8"))
        self.assertEqual(sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert)), 0)

    def test_02_three_simulators_and_p9_p10_p11_witnesses(self) -> None:
        autos9 = mod.get_automorphisms(9, 9)
        orbits9 = set()
        for rec in mod.WITNESSES_P9X9_T13:
            w = rec["seeds"]
            self.assertEqual(len(w), 13)
            s1 = mod.simulate_b2_set_lyapunov_4cut(9, 9, w)
            ok2, cnt2, tr2 = mod.simulate_b2_grid2d(9, 9, w)
            ok3, cnt3, tr3 = mod.simulate_b2_bitboard(9, 9, w)
            prev = mod.simulate_b2_set_lyapunov_4cut(9, 9, w[:-1])
            self.assertTrue(s1["ok"] and ok2 and ok3)
            self.assertFalse(prev["ok"])
            self.assertEqual(cnt2, 81)
            self.assertEqual(cnt3, 81)
            self.assertEqual(s1["trace_counts"], tr2)
            self.assertEqual(tr2, tr3)
            self.assertEqual(s1["total_semi_perim_slack"], 8)
            flat = [r * 9 + c for (r, c) in w]
            orbits9.add(min(tuple((p[v] // 9, p[v] % 9) for v in flat) for p in autos9))
        self.assertEqual(len(orbits9), 3)

        # Cross-audit V15-TUR-20261208022650-8E9180 (P_11 x P_11 T=15 119/121 SA probe vs T=16 121/121 witness)
        s11_full = mod.simulate_b2_set_lyapunov_4cut(11, 11, mod.WITNESS_P11X11_T16)
        self.assertTrue(s11_full["ok"])
        self.assertEqual(s11_full["burned"], 121)
        s11_probe = mod.simulate_b2_set_lyapunov_4cut(11, 11, mod.PROBE_P11X11_T15_8E9180)
        self.assertFalse(s11_probe["ok"])
        self.assertEqual(s11_probe["burned"], 119)

    def test_03_constructive_early_trigger_reordering_and_small_calibration(self) -> None:
        emp = mod.verify_constructive_early_trigger_permutations(samples=40)
        self.assertTrue(emp["all_passed"])
        self.assertEqual(emp["canonical_d2_orbits_9x9"], 40)
        # Live Kissat (--no-binary --plain) + drat-trim -U -L + Pure-Python LRAT + CaDiCaL on BLG-FD9E1D97 P_5xP_5 T=7
        if shutil.which("kissat") and shutil.which("drat-trim") and mod.Solver is not None:
            p5 = mod.run_live_kissat_drat_lrat_check(5, 5, 7)
            self.assertTrue(p5["kissat_plain_no_binary_unsat"])
            self.assertTrue(p5["drat_trim_U_L_verified"])
            self.assertTrue(p5["pure_python_rup_verified"])
            self.assertEqual(p5["rat_steps"], 0)
        if mod.cp_model is not None:
            self.assertEqual(mod.verify_cpsat_grid_b2(4, 4, 5, 5.0), "INFEASIBLE")
            self.assertIn(mod.verify_cpsat_grid_b2(4, 4, 6, 5.0), ("OPTIMAL", "FEASIBLE"))

    def test_04_pure_python_lrat_rat_rejection_and_positive_rup(self) -> None:
        cls = [(1, 2), (-1, 2), (1, -2), (-1, -2)]
        ok_res = mod.verify_lrat_pure_rup_python(2, cls, "5 2 0 1 2 0\n6 -2 0 3 4 0\n7 0 5 6 0\n")
        self.assertTrue(ok_res.verified)
        self.assertEqual(ok_res.rat_steps, 0)
        bad_rat = mod.verify_lrat_pure_rup_python(2, cls, "5 2 0 1 -2 0\n")
        self.assertFalse(bad_rat.verified)
        self.assertEqual(bad_rat.rat_steps, 1)

    def test_05_dual_cpp17_and_safe_rust_lrat_on_p8_t11_and_p9_t11_t12(self) -> None:
        # P_8 x P_8 T=11 frontier107
        if (mod.CERT_DIR_P8 / "b2_p8x8_t11_frontier107.lrat").exists():
            p8_res = mod.dual_verify_lrat_pair(
                mod.CERT_DIR_P8 / "b2_p8x8_t11_frontier107.cnf",
                mod.CERT_DIR_P8 / "b2_p8x8_t11_frontier107.lrat",
            )
            self.assertTrue(p8_res["dual_verified"])
            self.assertEqual(p8_res["rat_steps"], 0)

        nv12, cls12, meta12 = mod.build_4cut_early_trigger_cnf(9, 9, 12, enable_symmetry=True, enable_4cut=True)
        self.assertEqual(nv12, 23683)
        self.assertEqual(len(cls12), 72263)
        cnf12_txt = f"p cnf {nv12} {len(cls12)}\n" + "\n".join(" ".join(map(str, c)) + " 0" for c in cls12) + "\n"
        cnf12_sha = hashlib.sha256(cnf12_txt.encode("ascii")).hexdigest()
        self.assertEqual(cnf12_sha, "71452ac606a623902ea3f2c41aed996e851ff9728d2ab57b6ab82ae9bd5319cf")
        self.assertEqual(meta12["clauses_fnv1a64"], "3ad06888edc88c51")
        cert_doc = json.loads(mod.RESULTS_JSON_PATH.read_text(encoding="utf-8"))
        self.assertTrue(cert_doc["all_verified"])
        if (mod.CERT_DIR_P9 / "b2_p9x9_t12_4cut_d2.lrat.gz").exists():
            p9_t12 = mod.dual_verify_lrat_pair(
                mod.CERT_DIR_P9 / "b2_p9x9_t12_4cut_d2.cnf.gz",
                mod.CERT_DIR_P9 / "b2_p9x9_t12_4cut_d2.lrat.gz",
            )
            self.assertTrue(p9_t12["dual_verified"])
            self.assertEqual(p9_t12["rat_steps"], 0)
            self.assertEqual(p9_t12["add_steps"], 132384)
            self.assertEqual(p9_t12["del_steps"], 80960)
            self.assertEqual(p9_t12["total_hints"], 28541556)
            self.assertEqual(p9_t12["empty_clause_id"], 426517)
            self.assertEqual(p9_t12["cnf_uncompressed_sha256"], cnf12_sha)
            self.assertEqual(p9_t12["cnf_fnv1a64"], meta12["clauses_fnv1a64"])

    def test_06_oeis_a080036_unique_survival(self) -> None:
        diag9 = [len(mod.EXACT_DIAGONAL_N1_TO_N9[k]) for k in range(1, 10)]
        self.assertEqual(diag9, [1, 3, 5, 6, 8, 9, 10, 12, 13])
        # P_10 x P_10 upper bound <= 14 refutes A242535(10) = 16 unconditionally
        s10 = mod.simulate_b2_set_lyapunov_4cut(10, 10, mod.WITNESSES_P10X10_T14[0]["seeds"])
        self.assertTrue(s10["ok"])
        self.assertEqual(len(mod.WITNESSES_P10X10_T14[0]["seeds"]), 14)


if __name__ == "__main__":
    unittest.main()
