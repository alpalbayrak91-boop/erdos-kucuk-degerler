#!/usr/bin/env python3
"""Unit test suite for STRAT-4124FA3321: Universal Lean 4 formalization of b_2(A_k) and b_3(A_k)."""
from __future__ import annotations

import ast
import hashlib
import json
import pathlib
import re
import unittest

from tools import apollonian_b2_b3_verifier as verifier

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
LAKE_DIR = REPO_ROOT / "formal" / "apollonian_b2_lake"
LEAN_FILE = LAKE_DIR / "ApollonianB2UniversalLowerBound.lean"
LAKEFILE = LAKE_DIR / "lakefile.toml"
TOOLCHAIN = LAKE_DIR / "lean-toolchain"
BUILD_LOG = REPO_ROOT / "logs" / "strat_4124fa3321_lake_build.log"
RESULT_JSON = REPO_ROOT / "results" / "apollonian_b2_b3_universal_strat_4124fa3321.json"
VERIFIER_PY = REPO_ROOT / "tools" / "apollonian_b2_b3_verifier.py"


def _strip_lean_comments(src: str) -> str:
    """Strip nested /- ... -/ block comments, -- line comments, and string literals."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if src.startswith("/-!", i) or src.startswith("/--", i) or src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth > 0:
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            if j < 0:
                break
            out.append("\n")
            i = j + 1
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""')
            i = j + 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


class TestApollonianB2B3UniversalStrat4124(unittest.TestCase):
    """End-to-end verification of Lean 4 artifacts, build receipt, JSON summary, and Python solver."""

    def test_deliverable_files_and_sha256_digests(self) -> None:
        for path in (LAKEFILE, TOOLCHAIN, LEAN_FILE, BUILD_LOG, RESULT_JSON, VERIFIER_PY):
            self.assertTrue(path.is_file(), f"Missing required file: {path}")
            self.assertGreater(path.stat().st_size, 0, f"Empty deliverable file: {path}")

        self.assertEqual(TOOLCHAIN.read_text(encoding="utf-8").strip(), "leanprover/lean4:v4.36.0")
        lake_toml = LAKEFILE.read_text(encoding="utf-8")
        self.assertIn('name = "apollonian_b2_lake"', lake_toml)
        self.assertIn('name = "ApollonianB2UniversalLowerBound"', lake_toml)

        data = json.loads(RESULT_JSON.read_text(encoding="utf-8"))
        self.assertEqual(data["task_id"], "STRAT-4124FA3321")
        lean_sha = hashlib.sha256(LEAN_FILE.read_bytes()).hexdigest()
        log_sha = hashlib.sha256(BUILD_LOG.read_bytes()).hexdigest()
        verifier_sha = hashlib.sha256(VERIFIER_PY.read_bytes()).hexdigest()
        self.assertEqual(data["artifacts"]["lean_source"]["sha256"], lean_sha)
        self.assertEqual(data["artifacts"]["build_log"]["sha256"], log_sha)
        self.assertEqual(data["artifacts"]["python_verifier"]["sha256"], verifier_sha)

    def test_lean_source_zero_sorry_zero_axiom_zero_classical_choice(self) -> None:
        raw = LEAN_FILE.read_text(encoding="utf-8")
        code = _strip_lean_comments(raw)
        for forbidden_pat, label in (
            (r"\bsorry\b", "sorry"),
            (r"\badmit\b", "admit"),
            (r"\baxiom\b", "custom axiom"),
            (r"\bClassical\.choice\b", "Classical.choice"),
            (r"\bClassical\.em\b", "Classical.em"),
            (r"\bnative_decide\b", "native_decide"),
            (r"\bdecide\b", "decide"),
        ):
            self.assertIsNone(
                re.search(forbidden_pat, code),
                f"Forbidden token {label} found in executable Lean code",
            )

        required_theorems = (
            "b2LowerBound",
            "b3ExactBound",
            "apAdj_irrefl",
            "apAdj_symm",
            "vertexList_length_spec",
            "mem_vertexList",
            "vertexList_nodup",
            "b2_eq_a270059_all",
            "b2_eq_a080513_ge_one",
            "unburnedWitnessB2_spec",
            "apollonian_universal_lower_bound_all",
            "apollonian_upper_bound_all",
            "apollonian_b2_exact_universal",
            "unburnedWitnessB3_spec",
            "apollonian_b3_universal_lower_bound_all",
            "apollonian_b3_upper_bound_all",
            "apollonian_b3_exact_universal",
        )
        for name in required_theorems:
            self.assertIn(name, code, f"Missing required declaration {name}")

    def test_colab_lake_build_receipt_and_declaration_catalog(self) -> None:
        data = json.loads(RESULT_JSON.read_text(encoding="utf-8"))
        build = data["colab_lake_build"]
        self.assertEqual(build["lake_build_returncode"], 0)
        self.assertEqual(build["lean_strict_trust0_returncode"], 0)
        self.assertGreater(build["olean_bytes"], 100000)
        self.assertEqual(build["classical_choice_mentions"], 0)
        self.assertEqual(build["sorry_ax_mentions"], 0)

        log_txt = BUILD_LOG.read_text(encoding="utf-8")
        self.assertIn("lake build rc=0", log_txt)
        self.assertIn("lean strict check rc=0", log_txt)
        self.assertNotIn("Classical.choice", build["axioms_stdout"])
        self.assertNotIn("sorryAx", build["axioms_stdout"])

        catalog = data["declaration_catalog"]
        self.assertGreaterEqual(catalog["total"], 170)
        self.assertGreaterEqual(catalog["by_kind"].get("theorem", 0), 100)
        self.assertGreaterEqual(len(data["taslak_oneri_disk_audit"]), 5)

    def test_hygiene_zero_assert_zero_currency_symbol_zero_internal_paths(self) -> None:
        this_file = pathlib.Path(__file__).resolve()
        for py_path in (VERIFIER_PY, this_file):
            tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
            asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(len(asserts), 0, f"ast.Assert prohibited in {py_path.name}")

        for path in (LAKEFILE, TOOLCHAIN, LEAN_FILE, BUILD_LOG, RESULT_JSON, VERIFIER_PY, this_file):
            txt = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"ASCII-36 currency symbol found in {path.name}")
            self.assertNotIn("/" + "home/" + "alp", txt, f"Internal path leak in {path.name}")

    def test_independent_python_mathematical_verification(self) -> None:
        report = verifier.run_verification(with_cpsat=False, include_b3_k4_bitmask=False)
        self.assertEqual(report["status"], "PASS")
        b2_vals = [row["b2_exact"] for row in report["b2_bitmask"]]
        self.assertEqual(b2_vals, [3, 3, 3, 4, 4])
        b3_vals = [row["b3_exact"] for row in report["b3_bitmask"]]
        self.assertEqual(b3_vals, [3, 4, 5, 6])
        self.assertGreaterEqual(report["adversarial_trials_passed"], 1000)


if __name__ == "__main__":
    unittest.main()
