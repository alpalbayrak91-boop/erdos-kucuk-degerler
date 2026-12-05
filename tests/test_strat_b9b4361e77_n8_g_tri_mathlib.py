"""Unit tests for STRAT-B9B4361E77: n=8 11,117-graph CSV + 263 exact Fraction
paradox certificates JSON + Mathlib Lean 4 symbolic proof over Q.
"""

import csv
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "tools"))

import strat_b9b4361e77_n8_g_tri_mathlib_pipeline as mod


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for ch in iter(lambda: f.read(65536), b""):
            h.update(ch)
    return h.hexdigest()


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/\s*", "", src, flags=re.DOTALL)
    return re.sub(r"--.*", "", no_block)


class TestStratB9b4361e77N8GTriMathlib(unittest.TestCase):
    def test_csv_11117_and_json_263_exact_certificates(self):
        csv_path = REPO_ROOT / "data" / "n8_connected_11117_g_tri_fifo2_census.csv"
        json_path = REPO_ROOT / "data" / "strat_b9b4361e77_n8_263_exact_and_gtri_manifest.json"
        self.assertTrue(csv_path.is_file())
        self.assertTrue(json_path.is_file())
        with csv_path.open("r", encoding="utf-8") as f:
            csv_rows = list(csv.DictReader(f))
        self.assertEqual(len(csv_rows), 11117)
        data = json.loads(json_path.read_text(encoding="utf-8"))
        self.assertEqual(data["total_connected_graphs"], 11117)
        for rel, meta in data["source_files_sha256"].items():
            p = REPO_ROOT / rel
            self.assertEqual(p.stat().st_size, meta["bytes"])
            self.assertEqual(_sha256(p), meta["sha256"])
        certs = data["paradox_263_exact_certificates"]
        self.assertEqual(len(certs), 263)
        by_gid = {row[0]: row for row in certs}
        self.assertEqual(by_gid[3115][10], "644063/3599331426")
        self.assertEqual(by_gid[1151][10], "33467/29059")
        self.assertEqual(by_gid[4691][1], "GCQ`eo")
        self.assertEqual(by_gid[4691][10], "1/7")
        self.assertLess(data["exact_263_h2_gt_h1_summary"]["max_float64_vs_fraction_abs_err"], 1e-11)

    def test_exact_g_tri_and_g_leaf_closed_forms(self):
        for L in range(4, 11):
            nv, ev = mod.g_tri_family(L)
            self.assertEqual(mod.exact_hitting_time(nv, ev, 0, 0, 1), Fraction(4 * L + 14, 3))
            self.assertEqual(mod.exact_hitting_time(nv, ev, 1, 0, 1), Fraction(3 * L + 12, 4))
            self.assertEqual(mod.exact_hitting_time(nv, ev, 2, 0, 1), Fraction(24 * L + 73, 28))
        for L in range(4, 9):
            nv, ev = mod.g_leaf_family(L)
            self.assertEqual(mod.exact_hitting_time(nv, ev, 1, 0, 1), Fraction(4 * L + 11, 3))
            self.assertEqual(mod.exact_hitting_time(nv, ev, 2, 0, 1), Fraction(4 * L + 8, 3))

    def test_lean_mathlib_source_and_build_log(self):
        lean_path = REPO_ROOT / "formal" / "G_tri_L_closed_form_mathlib.lean"
        log_path = REPO_ROOT / "logs" / "lean_mathlib_build_G_tri_L_closed_form_strat_b9b4361e77.log"
        src = lean_path.read_text(encoding="utf-8")
        code_only = _strip_lean_comments(src)
        self.assertIn("import Mathlib.Tactic", code_only)
        self.assertNotIn("sorry", code_only)
        self.assertNotIn("by decide", code_only)
        log = log_path.read_text(encoding="utf-8")
        self.assertIn("exit_code: 0", log)
        self.assertNotIn("sorryAx", log)


if __name__ == "__main__":
    unittest.main()
