#!/usr/bin/env python3
"""Unit tests for STRAT-304E88E842 lean4checker/20261205 replay artifacts."""

from __future__ import annotations

import json
import pathlib
import re
import unittest


ROOT = pathlib.Path(__file__).resolve().parent.parent
ART_DIR = ROOT / "lean4checker" / "20261205"
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


class TestLean4Checker20261205Replay(unittest.TestCase):
    def test_binary_manifest_valid(self) -> None:
        manifest_path = ART_DIR / "binary_manifest.json"
        self.assertTrue(manifest_path.is_file(), f"Missing {manifest_path}")
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
        self.assertEqual(data["paket_kodu"], "STRAT-304E88E842")
        self.assertEqual(data["lean4checker_in_path"], "/usr/local/bin/lean4checker")
        self.assertEqual(data["version_returncode"], 0)
        self.assertRegex(data["wrapper_sha256"], HEX64_RE)
        toolchains = {t["toolchain"]: t for t in data["elan_toolchains"]}
        self.assertIn("leanprover--lean4---v4.36.0", toolchains)
        self.assertEqual(
            toolchains["leanprover--lean4---v4.36.0"]["sha256"],
            "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798",
        )

    def test_replay_summary_and_logs_consistent(self) -> None:
        summary_path = ART_DIR / "replay_summary.json"
        self.assertTrue(summary_path.is_file(), f"Missing {summary_path}")
        data = json.loads(summary_path.read_text(encoding="utf-8"))
        self.assertEqual(data["paket_kodu"], "STRAT-304E88E842")
        self.assertGreaterEqual(data["total_modules"], 3)
        self.assertGreaterEqual(data["kanitli_count"], 3)
        self.assertEqual(
            data["kanitli_count"] + data["taslak_oneri_count"],
            data["total_modules"],
        )
        self.assertEqual(
            data["leanchecker_bin_sha256"],
            "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798",
        )
        for row in data["results"]:
            self.assertRegex(row["olean_sha256"], HEX64_RE)
            expected_status = "KANITLI" if (row["gate_exit_code"] == 0 and row["gate_passed"]) else "TASLAK_ONERI"
            self.assertEqual(row["status"], expected_status)
            log_path = ROOT / row["log_file"]
            self.assertTrue(log_path.is_file(), f"Missing log file {log_path}")
            log_text = log_path.read_text(encoding="utf-8")
            self.assertIn(row["module"], log_text)
            self.assertIn(f"status: {row['status']}", log_text)

    def test_status_ledger_markdown_covers_all_modules(self) -> None:
        ledger_path = ART_DIR / "status_ledger.md"
        summary_path = ART_DIR / "replay_summary.json"
        self.assertTrue(ledger_path.is_file(), f"Missing {ledger_path}")
        ledger = ledger_path.read_text(encoding="utf-8")
        summary = json.loads(summary_path.read_text(encoding="utf-8"))
        for row in summary["results"]:
            self.assertIn(row["module"], ledger)
            self.assertIn(row["status"], ledger)


if __name__ == "__main__":
    unittest.main()
