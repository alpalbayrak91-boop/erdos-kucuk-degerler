# SPDX-License-Identifier: MIT
"""Unit tests for STRAT-B8EC3912F5 Modal 1.7.0 3-engine witness verifier."""
from __future__ import annotations

import pathlib
import sys
import unittest

REPO_DIR = pathlib.Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_DIR / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import verify_strat_b8ec3912f5_modal_3engine as ver


class TestStratB8EC3912F5Artifact(unittest.TestCase):
    def test_self_test_passes(self) -> None:
        res = ver.run_self_test()
        self.assertTrue(res["self_test_passed"])

    def test_live_modal_artifact_integrity_and_witnesses(self) -> None:
        self.assertTrue(
            ver.DEFAULT_WITNESS_JSON.exists(),
            f"Missing live Modal witness JSON: {ver.DEFAULT_WITNESS_JSON}",
        )
        res = ver.verify_artifact(ver.DEFAULT_WITNESS_JSON)
        self.assertTrue(res["sha256_sidecar_match"])
        self.assertTrue(res["kural3_ok"])
        self.assertTrue(res["meta_ok"])
        self.assertTrue(res["all_checks_passed"])


if __name__ == "__main__":
    unittest.main()
