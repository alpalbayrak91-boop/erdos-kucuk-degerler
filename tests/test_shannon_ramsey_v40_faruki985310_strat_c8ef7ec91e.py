#!/usr/bin/env python3
"""
Unit tests for STRAT-C8EF7EC91E v40 (faruki985310@gmail.com / Carbon) in erdos-kucuk-degerler:
  - Notebook nbformat 4.5 schema & SHA-256 sidecars
  - KURAL-3 zero ASCII 36 & AST zero raw assert across all v40 tools/tests/Lean/artifacts
  - Independent COI=0 verification of Shannon C_7^5 (367 witness, 6 non-isomorphic basins,
    6/6 quotient closures, 6/6 multi-basin LNS closures)
  - Independent COI=0 verification of Ramsey R(3,10; 40) (deg<=9 I_10=20, unrestricted I_10=17,
    5/5 order-20 Bi-Cayley40 exhaustive exclusions across 43,212,596 graphs, 7/7 Incremental
    CaDiCaL195 6v/7v Hard-CEGAR closures including v39's open cegar_6v_rank1_6)
  - Four negative mutation rejection self-tests
"""
from __future__ import annotations

import ast
import importlib.util
import json
import pathlib
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
NB_DIR = REPO_ROOT / "notebooks"
LEAN_PATH = REPO_ROOT / "formal" / "ShannonV40MultiBasinAndRamseyBiCayley40Soundness20261218.lean"
VERIFIER_PATH = TOOLS_DIR / "verify_shannon_ramsey_v40_faruki985310_strat_c8ef7ec91e.py"


def _load_verifier():
    spec = importlib.util.spec_from_file_location("verify_v40", VERIFIER_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError("Cannot load verify_v40 module")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestShannonRamseyV40Faruki985310(unittest.TestCase):
    def test_01_code_and_lean_kural3_and_zero_assert(self) -> None:
        py_files = [
            TOOLS_DIR / "shannon_c7_5_v40_faruki985310_strat_c8ef7ec91e.py",
            TOOLS_DIR / "ramsey_r3_10_v40_faruki985310_strat_c8ef7ec91e.py",
            TOOLS_DIR / "run_colab_v40_faruki985310_strat_c8ef7ec91e.py",
            TOOLS_DIR / "build_colab_notebooks_v40_faruki985310_strat_c8ef7ec91e.py",
            VERIFIER_PATH,
            pathlib.Path(__file__).resolve(),
        ]
        for p in py_files:
            self.assertTrue(p.exists(), f"Missing script: {p}")
            src = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, f"Forbidden ASCII 36 in {p.name}")
            tree = ast.parse(src)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(asserts), 0, f"Raw assert found in {p.name}")
        self.assertTrue(LEAN_PATH.exists())
        lean_txt = LEAN_PATH.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), lean_txt)
        self.assertNotIn("sorry", lean_txt.split("/-!")[1].split("-/")[1])

    def test_02_notebooks_nbformat_4_5_valid(self) -> None:
        for nb_name in (
            "colab_shannon_c7_5_v40_faruki985310_strat_c8ef7ec91e.ipynb",
            "colab_ramsey_r3_10_v40_faruki985310_strat_c8ef7ec91e.ipynb",
        ):
            nb_p = NB_DIR / nb_name
            self.assertTrue(nb_p.exists(), f"Missing notebook: {nb_p}")
            nb = json.loads(nb_p.read_text(encoding="utf-8"))
            self.assertEqual(nb["nbformat"], 4)
            self.assertEqual(nb["nbformat_minor"], 5)
            self.assertGreaterEqual(len(nb["cells"]), 4)

    def test_03_full_independent_verifier_and_negative_mutations(self) -> None:
        mod = _load_verifier()
        rep = mod.verify_all()
        self.assertEqual(rep["status"], "PASS")
        self.assertEqual(rep["paket"], "STRAT-C8EF7EC91E")
        self.assertEqual(rep["shannon_verified"]["size"], 367)
        self.assertEqual(rep["shannon_verified"]["conflicts"], 0)
        self.assertEqual(rep["shannon_verified"]["clique_violations_out_of_16807"], 0)
        self.assertEqual(rep["shannon_stage1_proven_below_368"], 6)
        self.assertEqual(rep["shannon_stage2_multibasin_infeasible"], 6)
        self.assertEqual(rep["ramsey_bicayley40_groups_exhausted"], 5)
        self.assertEqual(rep["ramsey_bicayley40_total_graphs"], 43212596)
        self.assertEqual(rep["ramsey_inc_cadical_6v7v_closed"], 7)
        for k, v in rep["negative_self_tests"].items():
            self.assertEqual(v, "REJECTED_OK", f"Negative test failed: {k}")


if __name__ == "__main__":
    unittest.main()
