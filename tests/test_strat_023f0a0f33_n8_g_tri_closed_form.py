"""Unit tests for STRAT-023F0A0F33: n=8 11,117-graph census, SHA-256 manifest,
and Lean 4.36.0 G_tri_L_closed_form build artifacts.
"""

import csv
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import strat_023f0a0f33_n8_g_tri_census_and_manifest as mod


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for ch in iter(lambda: f.read(65536), b""):
            h.update(ch)
    return h.hexdigest()


class TestStrat023f0a0f33N8GTriClosedForm(unittest.TestCase):
    def test_manifest_sha256_integrity(self):
        man_path = REPO_ROOT / "data" / "strat_023f0a0f33_n8_g_tri_manifest.json"
        self.assertTrue(man_path.is_file())
        manifest = json.loads(man_path.read_text(encoding="utf-8"))
        self.assertEqual(manifest["total_connected_graphs"], 11117)
        self.assertEqual(manifest["singular_systems"], 0)
        for rel, meta in manifest["files_sha256"].items():
            p = REPO_ROOT / rel
            self.assertTrue(p.is_file(), f"Missing {rel}")
            self.assertEqual(p.stat().st_size, meta["bytes"], f"Size mismatch: {rel}")
            self.assertEqual(_sha256(p), meta["sha256"], f"SHA-256 mismatch: {rel}")

    def test_csv_11117_rows_and_counts(self):
        csv_path = REPO_ROOT / "data" / "n8_connected_11117_g_tri_fifo2_census.csv"
        total = d2 = bi = h10 = h21 = h21_d2 = h21_bi = h20 = gtri5 = 0
        with csv_path.open("r", encoding="utf-8") as f:
            for row in csv.DictReader(f):
                total += 1
                if int(row["min_deg"]) >= 2:
                    d2 += 1
                if int(row["biconnected"]) == 1:
                    bi += 1
                if float(row["max_h1_minus_h0"]) > 1e-9:
                    h10 += 1
                if float(row["max_h2_minus_h1"]) > 1e-9:
                    h21 += 1
                    if int(row["min_deg"]) >= 2:
                        h21_d2 += 1
                    if int(row["biconnected"]) == 1:
                        h21_bi += 1
                if float(row["max_h2_minus_h0"]) > 1e-9:
                    h20 += 1
                if int(row["is_g_tri_5"]) == 1:
                    gtri5 += 1
                    self.assertEqual(row["g6"], "GCQ`eo")
        self.assertEqual((total, d2, bi, h10, h21, h21_d2, h21_bi, h20, gtri5),
                         (11117, 7442, 7123, 1, 263, 68, 39, 0, 1))

    def test_exact_rational_witnesses_and_closed_forms(self):
        # Unique n<=8 H_1 > H_0 witness: GCQRVg (4 -> 1)
        n, edges = mod.parse_g6("GCQRVg")
        self.assertEqual(mod.exact_hitting_time(n, edges, 0, 4, 1), Fraction(41, 11))
        self.assertEqual(mod.exact_hitting_time(n, edges, 1, 4, 1), Fraction(239, 64))
        self.assertEqual(mod.exact_hitting_time(n, edges, 2, 4, 1), Fraction(215, 64))
        # G_tri(5) = GCQ`eo (7 -> 4)
        n5, e5 = mod.parse_g6("GCQ`eo")
        self.assertEqual(mod.exact_hitting_time(n5, e5, 0, 7, 4), Fraction(34, 3))
        self.assertEqual(mod.exact_hitting_time(n5, e5, 1, 7, 4), Fraction(27, 4))
        self.assertEqual(mod.exact_hitting_time(n5, e5, 2, 7, 4), Fraction(193, 28))
        # Closed forms for L = 4..10
        for L in range(4, 11):
            nv, ev = mod.g_tri_family(L)
            self.assertEqual(mod.exact_hitting_time(nv, ev, 0, 0, 1), Fraction(4 * L + 14, 3))
            self.assertEqual(mod.exact_hitting_time(nv, ev, 1, 0, 1), Fraction(3 * L + 12, 4))
            self.assertEqual(mod.exact_hitting_time(nv, ev, 2, 0, 1), Fraction(24 * L + 73, 28))
            nl, el = mod.g_leaf_family(L)
            self.assertEqual(mod.exact_hitting_time(nl, el, 1, 0, 1), Fraction(4 * L + 11, 3))
            self.assertEqual(mod.exact_hitting_time(nl, el, 2, 0, 1), Fraction(4 * L + 8, 3))

    def test_lean_lakefile_and_build_log(self):
        lakefile = (REPO_ROOT / "lakefile.toml").read_text(encoding="utf-8")
        self.assertIn('name = "G_tri_L_closed_form"', lakefile)
        self.assertIn("[[lean_lib]]", lakefile)
        lean_src = (REPO_ROOT / "formal" / "G_tri_L_closed_form.lean").read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_src)
        self.assertNotIn("by decide", lean_src)
        log_txt = (REPO_ROOT / "logs" / "lake_build_G_tri_L_closed_form_strat_023f0a0f33.log").read_text(encoding="utf-8")
        self.assertIn("Build completed successfully (4 jobs).", log_txt)
        self.assertNotIn("sorryAx", log_txt)
        self.assertNotIn("Classical.choice", log_txt)


if __name__ == "__main__":
    unittest.main()
