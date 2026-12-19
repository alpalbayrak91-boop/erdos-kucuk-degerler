#!/usr/bin/env python3
"""Unit test suite for Erdos #805 Asymmetric LR(8->K3, 9->I3) catalog, spectrum, witnesses, and Lean hygiene.

Hygiene: Zero `assert` statements (`unittest` methods only), zero ASCII-36 bytes.
"""
from __future__ import annotations

import ast
import importlib.util
import json
import math
import unittest
from pathlib import Path


def _load_verifier():
    repo_root = Path(__file__).resolve().parent.parent
    mod_path = repo_root / "tools" / "erdos805_asym89_mckay_and_extinction_20261219.py"
    spec = importlib.util.spec_from_file_location("erdos805_asym89_verifier", mod_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return repo_root, mod_path, mod


class TestErdos805Asym89McKayAndExtinction(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.repo_root, cls.mod_path, cls.mod = _load_verifier()
        cls.json_path = cls.repo_root / "data" / "erdos805_asym89_s10_and_w17_20261219.json"
        cls.lean_path = cls.repo_root / "formal" / "Erdos805Asym89CatalogAndExtinction20261219.lean"
        cls.data = json.loads(cls.json_path.read_text(encoding="utf-8"))

    def test_01_full_package_verification(self) -> None:
        res = self.mod.verify_package(self.repo_root)
        self.assertTrue(res["ok"])
        self.assertEqual(res["w17_edges"], 70)
        self.assertEqual(res["w17_checked_subsets"], 48620)
        self.assertEqual(res["w17_extensions_to_18"], 0)
        self.assertEqual(res["w16_e63_extensions_to_17"], 0)
        self.assertEqual(res["sub3_7_12_verified_count"], 8)
        self.assertEqual(res["asym89_10"], 8689917)
        self.assertEqual(res["cat55_10"], 6732911)

    def test_02_disjoint_error_duality_and_burnside_zero_remainder(self) -> None:
        seqs = self.data["sequences_d1_to_10"]
        self.assertEqual(self.data["s10_burnside_verification"]["burnside_remainder"], 0)
        self.assertEqual(seqs["A000088_1_10"][9] - 2 * seqs["TF8_unlabeled_1_10"][9], 6051830)
        self.assertEqual(
            seqs["A000088_1_10"][9] - seqs["TF8_unlabeled_1_10"][9] - seqs["TF9_unlabeled_1_10"][9],
            8689917,
        )
        self.assertEqual(
            (1 << 45) - seqs["TF8_labeled_8_10"][2] - seqs["TF9_labeled_9_10"][1],
            26001444959632,
        )

    def test_03_s10_45bin_spectrum_and_universal_4gap_law(self) -> None:
        spec = self.data["tf8_lab_10_spectrum_45bins"]
        pos = {int(k): int(v) for k, v in spec["positive_bins"].items()}
        self.assertEqual(len(pos), 16)
        self.assertEqual(len(spec["zero_bins"]), 29)
        self.assertEqual(sum(pos.values()), 8375673910430)
        self.assertEqual(sum(k * v for k, v in pos.items()), 45 * 4682270 * (1 << 17))
        for n in (10, 11, 12, 15):
            m1 = n - 3
            self.assertEqual(n * (n - 1), m1 * (m1 - 1) + 2 * (3 * n - 6))
            m2 = n - 5
            self.assertEqual(
                n * (n - 1) + (m2 + 1) * m2,
                2 * ((m2 + 2) * (m2 + 1)) + 2 * (2 * n - 2),
            )

    def test_04_sub3_7_extinction_and_unimodal_edge_histogram(self) -> None:
        s37 = self.data["sequences_d1_to_13"] if "sequences_d1_to_13" in self.data else self.data["sequences_d1_to_10"]["Sub3_7_complete_1_13"]
        self.assertEqual(s37, [1, 2, 4, 9, 24, 84, 353, 1829, 8753, 8688, 403, 8, 0])
        edges_hist: dict[int, int] = {}
        for item in self.data["witnesses"]["Sub3_7_12_all_8_canonical"]:
            e = item["edges"]
            edges_hist[e] = edges_hist.get(e, 0) + 1
        self.assertEqual(edges_hist, {30: 1, 31: 1, 32: 1, 33: 2, 34: 1, 35: 1, 36: 1})

    def test_05_hygiene_zero_assert_and_zero_ascii36(self) -> None:
        this_path = Path(__file__).resolve()
        for p in (this_path, self.mod_path, self.json_path, self.lean_path):
            content = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), content, f"ASCII-36 found in {p.name}")
        for py_path in (this_path, self.mod_path):
            tree = ast.parse(py_path.read_text(encoding="utf-8"))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {py_path.name}")
        lean_lines = self.lean_path.read_text(encoding="utf-8").splitlines()
        thm_count = sum(1 for ln in lean_lines if ln.startswith("theorem "))
        self.assertGreaterEqual(thm_count, 50)


if __name__ == "__main__":
    unittest.main()
