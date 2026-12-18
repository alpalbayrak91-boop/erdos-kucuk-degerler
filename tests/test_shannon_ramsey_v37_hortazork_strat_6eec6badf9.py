#!/usr/bin/env python3
"""
Independent zero-dependency stdlib verifier & unittest suite for
STRAT-6EEC6BADF9 Colab Pro/Ultra v37_hortazork (hortazork / Gemini).
"""
from __future__ import annotations

import ast
import hashlib
import json
import pathlib
import unittest


ROOT = pathlib.Path(__file__).resolve().parent.parent
COMBINED_JSON = ROOT / "colab-tanik-20261218-v37-hortazork.json"
COMBINED_SHA = ROOT / "colab-tanik-20261218-v37-hortazork.json.sha256"
SH_JSON = ROOT / "data" / "verified_witnesses" / "strat_6eec6badf9_shannon_c7_5_v37_hortazork_colab_live.json"
SH_SHA = ROOT / "data" / "verified_witnesses" / "strat_6eec6badf9_shannon_c7_5_v37_hortazork_colab_live.json.sha256"
RM_JSON = ROOT / "data" / "verified_witnesses" / "strat_6eec6badf9_ramsey_r3_10_v37_hortazork_colab_live.json"
RM_SHA = ROOT / "data" / "verified_witnesses" / "strat_6eec6badf9_ramsey_r3_10_v37_hortazork_colab_live.json.sha256"

SCRIPTS = [
    ROOT / "tools" / "shannon_c7_5_v37_hortazork_strat_6eec6badf9.py",
    ROOT / "tools" / "ramsey_r3_10_v37_hortazork_strat_6eec6badf9.py",
    ROOT / "tools" / "run_colab_v37_hortazork_strat_6eec6badf9.py",
]

FORBIDDEN_DOLLAR = chr(36)


def independent_triangle_count(masks):
    n = len(masks)
    tri = 0
    for i in range(n):
        mi = masks[i]
        for j in range(i + 1, n):
            if (mi >> j) & 1:
                common = mi & masks[j]
                common &= ~((1 << (j + 1)) - 1)
                tri += common.bit_count()
    return tri


class TestStrat6eec6badf9ColabV37Hortazork(unittest.TestCase):
    def test_01_scripts_hygiene_and_ast(self):
        for p in SCRIPTS:
            self.assertTrue(p.is_file(), f"Missing script {p.name}")
            src = p.read_text(encoding="utf-8")
            self.assertNotIn(FORBIDDEN_DOLLAR, src, f"KURAL-3 violation in {p.name}")
            tree = ast.parse(src)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(asserts), 0, f"ast.Assert in {p.name}")

    def test_02_outputs_exist_and_sha256_match(self):
        for jpath, spath in ((COMBINED_JSON, COMBINED_SHA), (SH_JSON, SH_SHA), (RM_JSON, RM_SHA)):
            self.assertTrue(jpath.is_file(), f"Missing {jpath.name}")
            self.assertTrue(spath.is_file(), f"Missing {spath.name}")
            raw = jpath.read_bytes()
            expected = hashlib.sha256(raw).hexdigest()
            recorded = spath.read_text(encoding="utf-8").strip().split()[0]
            self.assertEqual(expected, recorded, f"SHA256 mismatch for {jpath.name}")
            txt = raw.decode("utf-8")
            self.assertNotIn(FORBIDDEN_DOLLAR, txt, f"KURAL-3 violation in {jpath.name}")
            self.assertNotIn("/home/", txt, f"Local path leak in {jpath.name}")

    def test_03_combined_telemetry_and_budget(self):
        comb = json.loads(COMBINED_JSON.read_text(encoding="utf-8"))
        self.assertEqual(comb.get("package_code"), "STRAT-6EEC6BADF9")
        self.assertEqual(comb.get("version"), "v37_hortazork")
        self.assertEqual(float(comb.get("net_billed_usd", -1.0)), 0.0)
        sh_sha = hashlib.sha256(SH_JSON.read_bytes()).hexdigest()
        rm_sha = hashlib.sha256(RM_JSON.read_bytes()).hexdigest()
        self.assertEqual(comb["sha256"]["shannon_live_json"], sh_sha)
        self.assertEqual(comb["sha256"]["ramsey_live_json"], rm_sha)

    def test_04_shannon_v37_stages(self):
        sh = json.loads(SH_JSON.read_text(encoding="utf-8"))
        self.assertEqual(sh.get("paket_kodu", sh.get("package_code")), "STRAT-6EEC6BADF9")
        self.assertTrue(sh["seed_367_verification"]["valid"])
        self.assertEqual(int(sh["seed_367_verification"]["count"]), 367)
        self.assertEqual(int(sh["seed_367_verification"]["conflicts"]), 0)

        s1 = sh["stage1_quotient_cpsat"]
        self.assertEqual(len(s1), 6)
        names = [r["name"] for r in s1]
        self.assertIn("Z4xZ7_order28_shift11112", names)
        self.assertIn("Z14_twist_swap_shift11002", names)
        for r in s1:
            self.assertTrue(r["verified_valid"])
            self.assertEqual(int(r["verified_conflicts"]), 0)

        s2 = sh["stage2_cpp_openmp_cavity_tabu"]
        self.assertTrue(s2["ok"])
        self.assertGreater(int(s2["total_iters"]), 0)
        self.assertTrue(s2["verified"]["valid"])
        self.assertGreaterEqual(int(s2["verified"]["count"]), 367)

    def test_05_ramsey_v37_stages_and_independent_triangle_check(self):
        rm = json.loads(RM_JSON.read_text(encoding="utf-8"))
        self.assertEqual(rm["paket_kodu"], "STRAT-6EEC6BADF9")
        s1 = rm["stage1_deg9_i3_independent_triple_cegar"]
        self.assertEqual(int(s1["triples_tested"]), 8)
        self.assertEqual(int(s1["infeasible_certified_count"]), 8)
        self.assertEqual(len(s1["runs"]), 8)
        for r in s1["runs"]:
            self.assertEqual(r["status"], "CERTIFIED_INFEASIBLE_LE_19")

        s2 = rm["stage2_cpp_2tri_swap_tabu"]
        self.assertGreater(int(s2["evaluations"]), 0)
        self.assertTrue(rm["best_deg9_verification"]["ok"])
        self.assertTrue(rm["best_unrestricted_verification"]["ok"])
        self.assertEqual(independent_triangle_count(rm["best_deg9_adj_masks"]), 0)
        self.assertEqual(independent_triangle_count(rm["best_unrestricted_adj_masks"]), 0)


if __name__ == "__main__":
    unittest.main()
