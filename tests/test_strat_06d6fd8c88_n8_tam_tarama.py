# SPDX-License-Identifier: MIT
"""Verification tests for erdos-kucuk-degerler/n8_tam_tarama/ and FormalConjectures/Other/GTriClosedForm.lean."""
from __future__ import annotations

import csv
import json
import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


class TestStrat06D6FD8C88N8TamTarama(unittest.TestCase):
    def test_n8_tam_tarama_json_and_mismatch_file(self) -> None:
        out_dir = REPO_ROOT / "n8_tam_tarama"
        results_path = out_dir / "n8_11117_g_tri_results.json"
        mismatch_path = out_dir / "uyusmayan_graflar.json"
        self.assertTrue(results_path.is_file())
        self.assertTrue(mismatch_path.is_file())

        data = json.loads(results_path.read_text(encoding="utf-8"))
        self.assertEqual(data["n8_census_summary"]["total_connected_graphs"], 11117)
        self.assertEqual(data["n8_census_summary"]["singular_systems"], 0)
        self.assertEqual(data["n8_census_summary"]["h2_gt_h1_paradox_count"], 263)
        self.assertEqual(data["n8_census_summary"]["h2_gt_h0_count"], 0)
        self.assertEqual(data["g_tri_5_exact_witness"]["H0_exact"], "34/3")
        self.assertEqual(data["g_tri_5_exact_witness"]["H1_exact"], "27/4")
        self.assertEqual(data["g_tri_5_exact_witness"]["H2_exact"], "193/28")
        self.assertEqual(data["g_tri_5_exact_witness"]["H2_minus_H1_exact"], "1/7")
        self.assertTrue(data["g_tri_5_exact_witness"]["closed_form_match"])
        self.assertEqual(len(data["g_tri_closed_form_L4_20"]), 17)
        self.assertTrue(all(r["closed_form_match"] for r in data["g_tri_closed_form_L4_20"]))
        self.assertEqual(data["mismatch_count"], 0)

        mism = json.loads(mismatch_path.read_text(encoding="utf-8"))
        self.assertEqual(mism["mismatch_count"], 0)
        self.assertEqual(mism["mismatches"], [])

    def test_n8_tam_tarama_ozet_csv(self) -> None:
        csv_path = REPO_ROOT / "n8_tam_tarama" / "n8_11117_ozet.csv"
        self.assertTrue(csv_path.is_file())
        with csv_path.open("r", encoding="utf-8", newline="") as f:
            rows = list(csv.DictReader(f))
        self.assertGreaterEqual(len(rows), 25)
        self.assertTrue(all(r["status"] == "OK" for r in rows))

    def test_formal_conjectures_lean_file_hygiene(self) -> None:
        lean_path = REPO_ROOT / "FormalConjectures" / "Other" / "GTriClosedForm.lean"
        self.assertTrue(lean_path.is_file())
        src = lean_path.read_text(encoding="utf-8")
        self.assertIn("Copyright 2026 The Formal Conjectures Authors.", src)
        self.assertIn("public import FormalConjecturesUtil", src)
        self.assertIn("namespace GTriClosedForm", src)
        code_only = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
        code_only = re.sub(r"--.*", "", code_only)
        self.assertNotIn("sorry", code_only)
        self.assertNotIn("decide", code_only)


if __name__ == "__main__":
    unittest.main()
