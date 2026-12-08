# SPDX-License-Identifier: MIT
"""Unit tests for Kneser trichotomy, Twin-Collapse circulants, and Cubic parity b_2 suite."""
from __future__ import annotations

import importlib.util
import json
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOL_PATH = ROOT / "tools" / "b2_kneser_twin_cubic_suite_20261208.py"
JSON_PATH = ROOT / "results" / "b2_kneser_twin_cubic_20261208.json"
LEAN_PATH = ROOT / "formal" / "B2KneserTwinCubicSoundness.lean"


def _load_suite():
    spec = importlib.util.spec_from_file_location("b2_kneser_twin_cubic_suite", TOOL_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {TOOL_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestB2KneserTwinCubicSuite(unittest.TestCase):
    def test_kneser_and_odd_graph_o3(self) -> None:
        mod = _load_suite()
        res = mod.verify_kneser_suite()
        self.assertEqual(res["kg_n_2_exact_4_to_10"], [6, 5, 4, 4, 4, 4, 4])
        self.assertEqual(res["kg_n_3_exact_6_to_11"], [20, 9, 5, 5, 4, 4])
        self.assertEqual(res["odd_graph_O3_kg73_exact_b2"], 9)
        self.assertTrue(res["kg_12_4_two_seed_t5"])
        self.assertTrue(res["kg_13_4_two_seed_t4"])

    def test_twin_quotient_binom_law_and_drop(self) -> None:
        mod = _load_suite()
        for m in (3, 6, 7, 10, 11, 15, 16, 21, 22):
            t_ex, t_cf = mod.solve_twin_quotient_exact(m)
            self.assertEqual(t_ex, t_cf)
        b2_11, _ = mod.solve_b2_circulant_exact(11, 1, 5)
        b2_12, _ = mod.solve_b2_circulant_exact(12, 1, 5)
        self.assertEqual((b2_11, b2_12), (5, 4))

    def test_odd_cubic_achiever_family_and_antiprism_iso(self) -> None:
        mod = _load_suite()
        for m in range(1, 7):
            adj, seeds = mod.build_odd_cubic_achiever_family(m)
            ok, cnt = mod.verify_adj_witness(adj, seeds)
            self.assertTrue(ok)
            self.assertEqual(cnt, 4 * m + 2)
            self.assertEqual(len(seeds), m + 2)
        self.assertTrue(mod.verify_antiprism_isomorphism(12))

    def test_artifacts_and_opsec_clean(self) -> None:
        self.assertTrue(JSON_PATH.is_file())
        self.assertTrue(LEAN_PATH.is_file())
        data = json.loads(JSON_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["status"], "ALL_CHECKS_PASSED")
        self.assertEqual(
            data["coi0_sentez_V15_TUR_20261208212321_4F91E1"]["c_n_2_3_n7_to_34"],
            [4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8],
        )
        for path in (TOOL_PATH, JSON_PATH, LEAN_PATH):
            self.assertNotIn(chr(36), path.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
