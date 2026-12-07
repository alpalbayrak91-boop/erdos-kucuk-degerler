#!/usr/bin/env python3
"""Unit tests for Erdos Problem #609 K_17 {C_3, C_5, C_7}-free 4-coloring solver & Pure-RUP LRAT verifier.

Rules compliance: zero ASCII-36 bytes (chr(36) = 0), cost 0.0000 USD.
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path("/home/alp/workspace/agent-hub/projects")
TOOLS_DIR = ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import erdos609_k17_c357_4color_solver as solver  # noqa: E402


class TestErdos609K17C3574ColorSolver(unittest.TestCase):
    def test_01_profile_census_64(self) -> None:
        cats = solver.enumerate_k17_vertex0_profiles()
        self.assertEqual(len(cats["all"]), 64)
        self.assertEqual(len(cats["cohort_ge9"]), 31)
        self.assertEqual(len(cats["cohort_eq8"]), 10)
        self.assertEqual(len(cats["cohort_eq7"]), 10)
        self.assertEqual(len(cats["eliminated_ge7"]), 51)
        self.assertEqual(len(cats["frontier_le6"]), 13)
        for prof in cats["all"]:
            self.assertEqual(sum(prof), 16)
            self.assertTrue(prof[0] >= prof[1] >= prof[2] >= prof[3] >= 0)
            self.assertGreaterEqual(prof[0], 4)

    def test_02_positive_witnesses_and_sharp_deg6_extremal(self) -> None:
        k16_res = solver.verify_edge_coloring(
            16, 4, solver.construct_k16_bipartite_4coloring(), max_forbidden_odd=7
        )
        self.assertTrue(k16_res["avoids_odd_le_target"])
        self.assertEqual(k16_res["v0_degrees"], [8, 4, 2, 1])
        self.assertEqual(k16_res["odd_girths"], [None, None, None, None])

        k17_z17 = solver.construct_k17_z17_coset_4coloring()
        res_c35 = solver.verify_edge_coloring(17, 4, k17_z17, max_forbidden_odd=5)
        self.assertTrue(res_c35["avoids_odd_le_target"])
        self.assertEqual(res_c35["v0_degrees"], [4, 4, 4, 4])
        self.assertEqual(res_c35["odd_girths"], [7, 7, 7, 7])

        res_c357 = solver.verify_edge_coloring(17, 4, k17_z17, max_forbidden_odd=7)
        self.assertFalse(res_c357["avoids_odd_le_target"])

        c9_edges = solver.construct_c9_blowup_deg6_extremal()
        self.assertEqual(len(c9_edges), 33)
        self.assertEqual(solver.exact_graph_odd_girth(17, c9_edges), 9)
        self.assertEqual(solver.exact_independence_number(17, c9_edges), 8)
        deg0 = sum(1 for u, _ in c9_edges if u == 0)
        self.assertEqual(deg0, 6)

    def test_03_cnf_sat_positive_controls_cadical(self) -> None:
        cadical = solver.find_binary("cadical", ["/usr/bin/cadical"])
        self.assertIsNotNone(cadical)

        # Control A: K_16 (8,4,2,1) {C_3, C_5, C_7}-free MUST BE SAT
        nv16, cls16, meta16 = solver.encode_profile_c357_cnf(
            16, 4, (8, 4, 2, 1), forbid_c7=True, add_degree_bound=True, add_block_lex=True
        )
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False, encoding="utf-8") as tf:
            tf.write(f"p cnf {nv16} {len(cls16)}\n")
            tf.writelines(" ".join(map(str, c)) + " 0\n" for c in cls16)
            fn16 = Path(tf.name)
        try:
            r16 = subprocess.run([cadical, "-q", str(fn16)], capture_output=True, text=True)
            self.assertEqual(r16.returncode, 10)
            true_vars = {
                int(tok)
                for ln in r16.stdout.splitlines()
                if ln.startswith("v ")
                for tok in ln.split()[1:]
                if int(tok) > 0
            }
            vA16 = meta16["vA"]
            col16 = {}
            for u in range(16):
                for v in range(u + 1, 16):
                    chosen = [c for c in range(4) if vA16(u, v, c) in true_vars]
                    self.assertEqual(len(chosen), 1)
                    col16[(u, v)] = chosen[0]
            ver16 = solver.verify_edge_coloring(16, 4, col16, max_forbidden_odd=7)
            self.assertTrue(ver16["avoids_odd_le_target"])
        finally:
            if fn16.exists():
                fn16.unlink()

        # Control B: K_17 (4,4,4,4) {C_3, C_5}-free (forbid_c7=False) MUST BE SAT
        nv17, cls17, meta17 = solver.encode_profile_c357_cnf(
            17, 4, (4, 4, 4, 4), forbid_c7=False, add_degree_bound=False, add_block_lex=True, add_targeted_c5=False
        )
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False, encoding="utf-8") as tf:
            tf.write(f"p cnf {nv17} {len(cls17)}\n")
            tf.writelines(" ".join(map(str, c)) + " 0\n" for c in cls17)
            fn17 = Path(tf.name)
        try:
            r17 = subprocess.run([cadical, "-q", str(fn17)], capture_output=True, text=True)
            self.assertEqual(r17.returncode, 10)
            true_vars17 = {
                int(tok)
                for ln in r17.stdout.splitlines()
                if ln.startswith("v ")
                for tok in ln.split()[1:]
                if int(tok) > 0
            }
            vA17 = meta17["vA"]
            col17 = {}
            for u in range(17):
                for v in range(u + 1, 17):
                    chosen = [c for c in range(4) if vA17(u, v, c) in true_vars17]
                    self.assertEqual(len(chosen), 1)
                    col17[(u, v)] = chosen[0]
            ver17 = solver.verify_edge_coloring(17, 4, col17, max_forbidden_odd=5)
            self.assertTrue(ver17["avoids_odd_le_target"])
        finally:
            if fn17.exists():
                fn17.unlink()

    def test_04_pure_rup_lrat_verifier_and_rat_rejection(self) -> None:
        clauses = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        valid_lrat = [
            "5 2 0 1 2 0",
            "6 0 5 3 4 0",
        ]
        st = solver.verify_pure_rup_lrat(2, clauses, valid_lrat)
        self.assertEqual(st["verified"], 1)
        self.assertEqual(st["rat_steps"], 0)
        self.assertEqual(st["rup_steps"], 2)

        with self.assertRaises(AssertionError):
            solver.verify_pure_rup_lrat(2, clauses, ["5 2 0 1 -2 0", "6 0 5 3 4 0"])

        with self.assertRaises(AssertionError):
            solver.verify_pure_rup_lrat(2, clauses, ["5 2 0 1 2 0"])

    def test_05_cohort_ge9_pure_rup_lrat_generation(self) -> None:
        eng = solver.K17LratTemplateEngine()
        for prof in ((16, 0, 0, 0), (9, 3, 2, 2)):
            nv, cls, lrat = solver.certify_eliminated_profile_lrat(prof, eng)
            st = solver.verify_pure_rup_lrat(nv, cls, lrat)
            self.assertEqual(st["verified"], 1)
            self.assertEqual(st["rat_steps"], 0)
            self.assertGreater(st["rup_steps"], 100)

    def test_06_zero_chr36_audit_across_deliverables(self) -> None:
        targets = [
            ROOT / "tools" / "erdos609_k17_c357_4color_solver.py",
            ROOT / "tests" / "test_erdos609_k17_c357_4color_solver.py",
            ROOT / "formal" / "Erdos609K17C357Soundness.lean",
        ]
        for path in targets:
            self.assertTrue(path.exists(), f"Missing deliverable: {path}")
            raw = path.read_bytes()
            self.assertNotIn(36, raw, f"Forbidden ASCII-36 byte found in {path}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
