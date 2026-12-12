#!/usr/bin/env python3
from __future__ import annotations

import importlib.util
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
VERIFIER_PY = REPO_ROOT / "tools" / "verify_carbon_OEIS_20700_1DB13F.py"
VERIFIER_CPP = REPO_ROOT / "tools" / "verify_carbon_OEIS_20700_1DB13F.cpp"
ADAY_DIR = REPO_ROOT / "adaylar" / "oeis_20700_1db13f_selfpow_admissible"

spec = importlib.util.spec_from_file_location("verify_carbon_OEIS_20700_1DB13F", VERIFIER_PY)
mod = importlib.util.module_from_spec(spec)
assert spec is not None and spec.loader is not None
spec.loader.exec_module(mod)


class TestRepoCarbonOeis20700(mod.TestCarbonOeis20700CleanRoom):
    def test_7_cpp_verifier_and_bfiles_integrity(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_bin = Path(td) / "v_cpp"
            subprocess.run(["g++", "-O2", "-std=c++17", str(VERIFIER_CPP), "-o", str(out_bin)], check=True)
            proc = subprocess.run([str(out_bin)], check=True, capture_output=True, text=True)
            self.assertIn("CPP_BIGUINT_VERIFIED_OK s18=18 d64=43 d500=230", proc.stdout)
        b1 = [ln for ln in (ADAY_DIR / "b_OEIS_20700_1DB13F_1_selfpow.txt").read_text(encoding="utf-8").splitlines() if ln and not ln.startswith("#")]
        b2 = [ln for ln in (ADAY_DIR / "b_OEIS_20700_1DB13F_2_dadmissible.txt").read_text(encoding="utf-8").splitlines() if ln and not ln.startswith("#")]
        b3 = [ln for ln in (ADAY_DIR / "b_dmin_base_2_to_200.txt").read_text(encoding="utf-8").splitlines() if ln and not ln.startswith("#")]
        self.assertEqual(len(b1), 67)
        self.assertEqual(len(b2), 1000)
        self.assertEqual(len(b3), 199)
        self.assertEqual(b1[17], "18 1792160394037")
        self.assertEqual(b2[26], "27 37")
        self.assertEqual(b3[8], "10 17")
        draft_txt = (ADAY_DIR / "OEIS_IKILI_ONAYLI_GONDERIM_TASLAKLARI.md").read_text(encoding="utf-8")
        self.assertNotIn(chr(36), draft_txt)


if __name__ == "__main__":
    unittest.main()
