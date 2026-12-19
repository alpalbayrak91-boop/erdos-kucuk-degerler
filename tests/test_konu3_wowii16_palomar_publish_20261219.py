#!/usr/bin/env python3
"""Unit test suite for KONU-3 WOWII Conjecture 16 Palomar v0.4 Release Candidate & Equality Census.

Safe under python3 -O: zero ast.Assert nodes and zero ASCII 36 bytes.
"""
from __future__ import annotations

import ast
import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
KONU3_DIR = REPO_ROOT / "konu3_leankapi"
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from konu3_leankapi import verify_wowii16_palomar_publish_and_census_20261219 as v16  # noqa: E402


class TestKonu3Wowii16PalomarPublish20261219(unittest.TestCase):
    """End-to-end verification tests for FLEX-202612132248-07828A deliverables."""

    def test_01_palomar_release_candidate_all_8_gates_and_3kernel(self) -> None:
        res = v16.verify_palomar_release_candidate()
        self.assertTrue(res["dalga20_passed"])
        self.assertIn(res["file_count"], (12, 13))
        self.assertEqual(
            res["identity_sha256"],
            "d6f8248b2c696d493ae57d464e1a6d9164ead489ef9c799c4332727cdc342c8a",
        )
        self.assertEqual(res["con_ron_declarations"], 11430)
        self.assertEqual(
            res["upstream_blob_sha1"],
            "67b8c486893e9125c3f3ebc07ac2aec2423b2fe4",
        )
        self.assertEqual(res["solution_decide_count"], 1)

    def test_02_companion_lean_module_zero_sorry_zero_decide_all_17_theorems(self) -> None:
        res = v16.verify_companion_lean_module()
        self.assertEqual(res["sorry_count"], 0)
        self.assertEqual(res["decide_count"], 0)
        self.assertGreaterEqual(res["theorem_count"], 17)
        self.assertEqual(res["bytes"], 31064)

    def test_03_pure_python_orbit_census_witnesses_and_polynomial_laws(self) -> None:
        res = v16.verify_censuses_and_closed_forms()
        self.assertEqual(res["pure_python_n2_to_6_totals"], [1, 2, 6, 21, 112])
        self.assertEqual(res["pure_python_n2_to_6_e16"], [0, 0, 2, 9, 58])
        self.assertEqual(res["graph6_witnesses_verified"], 22)
        self.assertEqual(res["bipartite_quartic_verified_up_to_n"], 20)
        self.assertEqual(res["tree_quadratic_verified_up_to_n"], 19)

    def test_04_quartic_bipartite_and_quadratic_tree_spot_values(self) -> None:
        expected_bip = [0, 0, 2, 3, 6, 11, 20, 34, 55, 85, 126, 181, 252, 343]
        got_bip = [v16.bip_eq_quartic_closed_form(n) for n in range(2, 16)]
        self.assertEqual(got_bip, expected_bip)

        expected_tree = [0, 0, 1, 1, 2, 3, 4, 6, 7, 10, 11, 15, 16, 21, 22, 28, 29, 36]
        got_tree = [v16.tree_eq_quadratic_closed_form(n) for n in range(2, 20)]
        self.assertEqual(got_tree, expected_tree)

    def test_05_oeis_candidates_metadata_and_hygiene(self) -> None:
        json_path = KONU3_DIR / "wowii16_census_and_preflight_20261219.json"
        data = json.loads(json_path.read_text(encoding="utf-8"))
        cands = data["oeis_candidates_zero_match"]
        self.assertEqual(len(cands), 4)
        for cand in cands:
            self.assertEqual(cand["local_oeis_matches"], 0)
            self.assertGreaterEqual(len(cand["terms"]), 6)

        hygiene = v16.verify_self_and_created_files_hygiene()
        self.assertGreaterEqual(hygiene["files_checked"], 4)

        self_raw = pathlib.Path(__file__).read_bytes()
        self.assertEqual(self_raw.count(36), 0)
        tree = ast.parse(self_raw.decode("utf-8"), filename="test_wowii16")
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
