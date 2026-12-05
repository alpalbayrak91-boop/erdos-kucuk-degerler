#!/usr/bin/env python3
"""
test_lean4checker_k3_replay_verifier.py
Konu: KONU-3-LEAN4-META-DENETIM | Paket: STRAT-042AB1635D
"""

from __future__ import annotations

import pathlib
import shutil
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import lean4checker_k3_replay_verifier as verifier


class TestLean4CheckerK3ReplayVerifier(unittest.TestCase):
    def test_expected_sha256_constants_format(self) -> None:
        self.assertEqual(len(verifier.EXPECTED_LEAN436_CHECKER_SHA256), 64)
        self.assertEqual(len(verifier.EXPECTED_LEAN436_TARBALL_SHA256), 64)

    def test_build_lean_env_prepends_paths(self) -> None:
        env = verifier.build_lean_env([pathlib.Path("/tmp")])
        self.assertIn("/tmp", env["LEAN_PATH"].split(":"))

    def test_missing_binary_reports_fail_honestly(self) -> None:
        res = verifier.check_lean4checker_version("nonexistent_lean4checker_bin_xyz")
        self.assertFalse(res["available"])
        self.assertEqual(res["status"], "FAIL")

    def test_missing_module_replay_reports_fail(self) -> None:
        if not shutil.which("lean4checker"):
            self.skipTest("lean4checker not installed in this environment")
        with tempfile.TemporaryDirectory() as empty_dir:
            res = verifier.replay_module(
                "NonExistentModule_UnitTest_XYZ",
                lean_paths=[pathlib.Path(empty_dir)],
                fresh=True,
                timeout=20,
            )
        self.assertEqual(res["status"], "FAIL")
        self.assertNotEqual(res["returncode"], 0)
        self.assertIn("Could not find any oleans", res["stderr"])

    def test_installed_lean4checker_version_reports_436_and_sha256(self) -> None:
        if not shutil.which("lean4checker"):
            self.skipTest("lean4checker not installed in this environment")
        res = verifier.check_lean4checker_version("lean4checker")
        self.assertTrue(res["available"])
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["returncode"], 0)
        self.assertIn("4.36.0", res["stdout"])
        self.assertIn(verifier.EXPECTED_LEAN436_CHECKER_SHA256, res["stdout"])


if __name__ == "__main__":
    unittest.main()
