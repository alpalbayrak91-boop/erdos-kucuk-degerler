#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for OmHedefOnarim40b76cSoundness_20261220.lean and Erdos 160/642/1063 dual verifier."""
from __future__ import annotations

import ast
import importlib.util
import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
VERIFIER_PATH = REPO_ROOT / "verifiers" / "verify_erdos160_642_1063_om_invariants_20261220.py"
LEAN_PATH = REPO_ROOT / "formal" / "OmHedefOnarim40b76cSoundness_20261220.lean"


def _load_verifier():
    spec = importlib.util.spec_from_file_location("verify_erdos160_642_1063_om_invariants_20261220", VERIFIER_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError("Unable to load verifier")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestOmHedefOnarim40b76c20261220(unittest.TestCase):
    def test_01_pg23_levi_dual_26_chord_refutation(self) -> None:
        mod = _load_verifier()
        res = mod.verify_pg23_levi_dual()
        self.assertEqual(res["vertices"], 26)
        self.assertEqual(res["edges"], 52)
        self.assertEqual(res["hamiltonian_chords"], 26)
        self.assertFalse(res["is_erdos642_chord_sparse"])

    def test_02_erdos1063_dual_comb_vs_kummer(self) -> None:
        mod = _load_verifier()
        res = mod.verify_erdos1063_dual()
        self.assertEqual(res["t1_hits_k_le_100"], [(4, 1, 9), (6, 3, 75), (14, 9, 793)])
        self.assertEqual(res["prime_t2_valid_primes_lt_150"], [2, 3, 5])

    def test_03_erdos160_witnesses_and_lean_hygiene(self) -> None:
        mod = _load_verifier()
        lengths = mod.verify_erdos160_witnesses((
            [0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2],
            [0, 0, 2, 3, 1, 3, 0, 1, 0, 2, 2, 1, 3, 0, 1, 0, 2, 2, 1, 3, 0, 3],
        ))
        self.assertEqual(lengths, [12, 22])

        for path in (VERIFIER_PATH, pathlib.Path(__file__).resolve(), LEAN_PATH):
            txt = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
            if path.suffix == ".py":
                tree = ast.parse(txt)
                self.assertFalse(any(isinstance(n, ast.Assert) for n in ast.walk(tree)))

        lean_txt = LEAN_PATH.read_text(encoding="utf-8")
        code_lines = []
        in_blk = False
        for raw_ln in lean_txt.splitlines():
            ln = raw_ln.strip()
            if ln.startswith("/-!") or ln.startswith("/-"):
                in_blk = True
            if not in_blk and not ln.startswith("--"):
                code_lines.append(ln)
            if "-/" in ln:
                in_blk = False
        code_only = "\n".join(code_lines)
        for bad in ("sorry", "axiom", "decide", "native_decide"):
            self.assertIsNone(re.search(rf"\b{bad}\b", code_only))
        self.assertEqual(len(re.findall(r"(?m)^theorem\s+", code_only)), 12)


if __name__ == "__main__":
    unittest.main()
