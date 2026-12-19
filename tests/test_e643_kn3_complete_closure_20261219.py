#!/usr/bin/env python3
"""Unittest discovery wrapper for Erdos #643 (t = 3) k = n - 3 complete closure
and n = 6..18 / n = 6..22 OEIS candidate verification (FLEX-202612132345-BE37A3).

Zero ast.Assert, zero ASCII-36.
"""

from __future__ import annotations

import ast
import importlib.util
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOL_PATH = REPO_ROOT / "tools" / "e643_kn3_complete_closure_and_n18_census_20261219.py"
LEAN_PATH = REPO_ROOT / "e643" / "Erdos643DoubleGapKn3CompleteClosure20261219.lean"

_SPEC = importlib.util.spec_from_file_location("e643_kn3_complete_closure_20261219", TOOL_PATH)
if _SPEC is None or _SPEC.loader is None:
    raise RuntimeError(f"Unable to load verifier module from {TOOL_PATH}")
_MOD = importlib.util.module_from_spec(_SPEC)
sys.modules[_SPEC.name] = _MOD
_SPEC.loader.exec_module(_MOD)

TestErdos643Kn3CompleteClosure = _MOD.TestErdos643Kn3CompleteClosure


class TestErdos643Kn3LeanAndRepoAudit(unittest.TestCase):
    def test_lean_artifact_hygiene_and_theorems(self) -> None:
        if not LEAN_PATH.is_file():
            raise RuntimeError(f"Missing Lean 4 artifact: {LEAN_PATH}")
        raw = LEAN_PATH.read_text(encoding="utf-8")
        if raw.count(chr(36)) != 0:
            raise RuntimeError("ASCII-36 forbidden character in Lean 4 artifact")
        for forbidden in ("sorry", "admit", "native_decide", "import Mathlib"):
            for line in raw.splitlines():
                stripped = line.strip()
                if stripped.startswith("--") or stripped.startswith("/-") or stripped.startswith("*"):
                    continue
                if forbidden in stripped:
                    raise RuntimeError(f"Forbidden token {forbidden!r} in Lean line: {stripped}")
        for req in (
            "theorem caseA_list_double_counting_bound",
            "theorem kn3_forbids_K4_minus",
            "theorem kn3_forbids_three_book",
            "theorem kn3_forbids_P3_path",
            "theorem kn3_forbids_2K2_orbit9_n10",
            "theorem kn3_localized_bad_budget_bound",
            "theorem kn3_caseB_vs_caseA_crossover",
            "theorem kn3_active_graph_closed_form_theorem",
            "theorem erdos643_kn3_unconditional_list_master_obstruction",
        ):
            if req not in raw:
                raise RuntimeError(f"Missing required theorem {req!r}")

    def test_wrapper_zero_assert_zero_chr36(self) -> None:
        raw = pathlib.Path(__file__).resolve().read_text(encoding="utf-8")
        if raw.count(chr(36)) != 0:
            raise RuntimeError("ASCII-36 forbidden character in test wrapper")
        tree = ast.parse(raw)
        if any(isinstance(n, ast.Assert) for n in ast.walk(tree)):
            raise RuntimeError("ast.Assert forbidden in test wrapper")


if __name__ == "__main__":
    unittest.main(verbosity=2)
