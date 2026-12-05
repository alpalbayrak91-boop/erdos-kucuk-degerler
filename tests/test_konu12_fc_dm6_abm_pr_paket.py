"""Unit tests for KONU-12 Formal-Conjectures v4.33.1 PR bundle & verifier."""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools import konu12_fc_dm6_abm_pr_paket as pkg


class TestKonu12FcDm6AbmPrPaket(unittest.TestCase):
    def test_even_dm6_pfaffian_spectrum_and_f7_threshold(self) -> None:
        out = pkg.verify_even_dm6_pfaffian_spectrum()
        self.assertEqual(out["c1_feasible_even"], 25)
        self.assertEqual(out["c2_feasible_even"], 25)
        self.assertEqual(out["f7_feasible_even"], 27)
        self.assertEqual(out["f7_gauge_fixed_witness_counts"][2], 0)
        self.assertEqual(out["f7_gauge_fixed_witness_counts"][3], 0)
        self.assertEqual(out["f7_gauge_fixed_witness_counts"][5], 0)

    def test_abm_cover_edge_and_dummy_extension_n0_to_4(self) -> None:
        out = pkg.verify_abm_cover_and_dummy_extension()
        self.assertEqual(out["dedekind_0_to_4"], [2, 3, 6, 20, 168])
        self.assertEqual(out["abm_0_to_4"], [2, 2, 4, 11, 72])

    def test_patch_bundle_integrity_and_zero_chr36(self) -> None:
        patch_dir = ROOT / "formal_conjectures_patches" / "konu12_dm6_abm_v4331"
        info = pkg.audit_patch_bundle(patch_dir)
        self.assertGreater(info["patch_bytes"], 10000)
        self.assertEqual(len(info["patch_sha256"]), 64)
        for py_path in [
            ROOT / "tools" / "konu12_fc_dm6_abm_pr_paket.py",
            pathlib.Path(__file__).resolve(),
        ]:
            self.assertNotIn(chr(36), py_path.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
