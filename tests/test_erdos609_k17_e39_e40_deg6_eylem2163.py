#!/usr/bin/env python3
"""Unit tests for Erdos #609 (n=4, K_17) Delta<=6 & e>=39 DRAT extension (EYLEM-2163)."""

from __future__ import annotations

import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

import erdos609_k17_e39_e40_deg6_verifier as ext  # noqa: E402


class TestErdos609K17E39E40Deg6Extension(unittest.TestCase):
    def setUp(self) -> None:
        self.json_path = REPO_ROOT / "docs" / "erdos609_k17_e39_e40_deg6_extension_eylem2163.json"
        self.md_path = REPO_ROOT / "docs" / "erdos609_k17_e39_e40_deg6_extension_eylem2163.md"
        self.tool_path = REPO_ROOT / "tools" / "erdos609_k17_e39_e40_deg6_verifier.py"
        self.data = json.loads(self.json_path.read_text(encoding="utf-8"))

    def test_01_zero_chr36_hygiene(self) -> None:
        for p in (self.json_path, self.md_path, self.tool_path, pathlib.Path(__file__)):
            self.assertEqual(p.read_text(encoding="utf-8").count(chr(36)), 0, f"ASCII-36 in {p}")

    def test_02_orbits_ge_39_and_sharp_degree_ceiling(self) -> None:
        by_e = ext.enumerate_c9_orbits_ge_39()
        self.assertEqual(sorted(by_e.keys()), [39, 40, 41])
        self.assertEqual(len(by_e[41]), 3)
        self.assertEqual(len(by_e[40]), 1)
        self.assertEqual(len(by_e[39]), 1)
        self.assertEqual(by_e[40][0], ext.C9_ORBITS_GE_39["D40"])
        self.assertEqual(by_e[39][0], ext.C9_ORBITS_GE_39["E39"])
        self.assertEqual(ext.blowup_max_degree(ext.C9_ORBITS_GE_39["A41"]), 6)
        parts = ext.forced_star_partitions_deg_le_6()
        self.assertEqual(len(parts), 13)
        self.assertEqual([list(p) for p in parts], self.data["universal_degree_ceiling_theorem"]["forced_star_partitions_at_v"])

    def test_03_lovasz_theta_bar_c9_bounds(self) -> None:
        st = ext.lovasz_theta_bar_c9_stats()
        self.assertLess(st["theta_pow_3"], 9.0)
        self.assertGreater(st["theta_pow_4"], 17.0)

    def test_04_nine_new_e39_e40_drat_certificates_integrity(self) -> None:
        rows = self.data["new_unconditional_e39_e40_drat_certificates"]
        self.assertEqual(len(rows), 9)
        expected_pairs = [f"({a},{b})" for a, b in ext.NEW_E39_E40_PAIRS]
        self.assertEqual([r["pair"] for r in rows], expected_pairs)
        total = 0
        for r in rows:
            self.assertIs(r["sat"], False)
            self.assertIs(r["forbid_c7"], False)
            self.assertGreater(r["drat_steps"], 500000)
            self.assertEqual(len(r["drat_sha256"]), 64)
            total += r["drat_steps"]
        self.assertEqual(total, self.data["total_new_9_pair_drat_steps"])
        self.assertEqual(total + 7023888, self.data["combined_15_pair_e_ge_39_drat_steps"])


if __name__ == "__main__":
    unittest.main()
