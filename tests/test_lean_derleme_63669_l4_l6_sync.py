"""Tests for PAKET-E63669-L4L6-ISO-BUILD-20261205 isolated L4/L6 seals and formal/erdos272 sync."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_JSON = REPO_ROOT / "data" / "lean_derleme_63669_l4_l6_izole_katmanlar.json"
REPORT_MD = REPO_ROOT / "lean_derleme_63669_l4_l6_rapor.md"
ERDOS272_DIR = REPO_ROOT / "formal" / "erdos272"
README_MD = ERDOS272_DIR / "README.md"
L4_LEAN = ERDOS272_DIR / "Erdos272L4SharpDegreeTheorem.lean"
L6_LEAN = ERDOS272_DIR / "Erdos272L6Witness17Card134.lean"

SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
FORBIDDEN_CURRENCY_CHARS = ("\x24", "\u20ba", "\u20ac", "\u00a3")

EXPECTED_SOURCE_SHA = {
    "Erdos272L4SharpDegreeTheorem.lean": "147dddb096d70b2f745e53edee414683e318fcb07ccfebf362ced9ca6c3e0ec7",
    "Erdos272L6Witness17Card134.lean": "b4d406b6c1cb74df457f1345df3b5e8142e5d4ef400306d42fdad4f7f33b81b1",
}
EXPECTED_OLEAN_SHA = {
    "L4": "42800a302447bb8aeb9d4940db5f30e3031a984c4ee6053601d09c5e2537f719",
    "L6": "975e6ea4201b338c81cc48982e356790383a95c547f3cd216b26165a6e6bbaf7",
}


class TestLeanDerleme63669L4L6Sync(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.data_raw = DATA_JSON.read_text(encoding="utf-8")
        cls.data = json.loads(cls.data_raw)
        cls.report_text = REPORT_MD.read_text(encoding="utf-8")
        cls.readme_text = README_MD.read_text(encoding="utf-8")

    def test_synced_lean_files_exist_and_match_sha256(self) -> None:
        for fname, expected_sha in EXPECTED_SOURCE_SHA.items():
            fpath = ERDOS272_DIR / fname
            self.assertTrue(fpath.is_file(), f"Missing synced Lean file: {fpath}")
            actual_sha = hashlib.sha256(fpath.read_bytes()).hexdigest()
            self.assertEqual(actual_sha, expected_sha)
            self.assertIn(expected_sha, self.readme_text)
            self.assertIn(fname, self.readme_text)
            self.assertIn(expected_sha, self.report_text)

    def test_no_sorry_native_decide_or_extra_axioms_in_code(self) -> None:
        for fpath in (L4_LEAN, L6_LEAN):
            text = fpath.read_text(encoding="utf-8")
            self.assertIn("import FormalConjectures.ErdosProblems.«272»", text)
            self.assertIn("#print axioms", text)
            no_block = re.sub(r"(?s)/-.*?-/(?!/)", "", text)
            code_lines = [re.sub(r"--.*$", "", ln) for ln in no_block.splitlines()]
            code_only = "\n".join(code_lines)
            self.assertNotRegex(code_only, r"\bsorry\b")
            self.assertNotRegex(code_only, r"\bnative_decide\b")
            self.assertNotRegex(code_only, r"(?m)^\s*axiom\b")

    def test_json_and_report_seals_usd_and_opsec_compliance(self) -> None:
        for label, content in (("json", self.data_raw), ("report", self.report_text)):
            for ch in FORBIDDEN_CURRENCY_CHARS:
                self.assertNotIn(ch, content, f"Forbidden currency char {ch!r} in {label}")
            self.assertNotIn("/home/", content, f"Raw home path leaked in {label}")
        self.assertEqual(self.data["cost_usd"], "0.0000 USD")
        self.assertEqual(self.data["paket_kodu"], "PAKET-E63669-L4L6-ISO-BUILD-20261205")

        layers = {entry["layer_id"]: entry for entry in self.data["layers"]}
        for lid, expected_olean_sha in EXPECTED_OLEAN_SHA.items():
            self.assertIn(lid, layers)
            rec = layers[lid]
            self.assertEqual(rec["exit_code"], 0)
            self.assertTrue(rec["warning_as_error"])
            self.assertFalse(rec["has_sorry_ax"])
            self.assertEqual(rec["olean"]["nlink"], 1)
            self.assertRegex(rec["olean"]["sha256"], SHA256_RE)
            self.assertEqual(rec["olean"]["sha256"], expected_olean_sha)
            self.assertIn(expected_olean_sha, self.report_text)

        probe = self.data["trust0_import_probe"]
        self.assertEqual(probe["exit_code"], 0)
        self.assertTrue(probe["trust_zero"])
        self.assertTrue(probe["warning_as_error"])
        self.assertEqual(probe["stderr_lines"], [])


    def test_leanchecker_five_layer_replay_and_env_isolation(self) -> None:
        from tools.eylem_63669_izole_lean_kurtarma import build_isolated_leanchecker_env

        replay = self.data["leanchecker_independent_replay"]
        self.assertTrue(replay["all_passed"])
        self.assertFalse(replay["v436_leak_detected"])
        self.assertEqual(replay["layers_passed"], 5)
        self.assertEqual(replay["layers_total"], 5)
        by_layer = {m["layer"]: m for m in replay["modules"]}
        for lid in ("L1", "L2", "L3", "L4", "L6"):
            self.assertIn(lid, by_layer)
            rec = by_layer[lid]
            self.assertEqual(rec["leanchecker_returncode"], 0)
            self.assertEqual(rec["stderr"], "")
            self.assertEqual(rec["olean_st_nlink"], 1)
            self.assertRegex(rec["olean_sha256"], SHA256_RE)
            self.assertIn(rec["olean_sha256"], self.readme_text)

        env = build_isolated_leanchecker_env(
            isolated_build_lib=Path("/tmp/iso/build/lib/lean"),
            fc_root=Path("/tmp/fc"),
            toolchain_root=Path("/tmp/toolchains/leanprover--lean4---v4.33.1"),
            upstream_pkgs=("mathlib",),
        )
        self.assertEqual(env["ELAN_TOOLCHAIN"], "leanprover/lean4:v4.33.1")
        self.assertNotIn("v4.36.0", env["LEAN_PATH"])
        with self.assertRaises(ValueError):
            build_isolated_leanchecker_env(
                isolated_build_lib=Path("/tmp/iso/build/lib/lean"),
                fc_root=Path("/tmp/fc"),
                toolchain_root=Path("/tmp/toolchains/leanprover--lean4---v4.36.0"),
                upstream_pkgs=("mathlib",),
            )

if __name__ == "__main__":
    unittest.main()
