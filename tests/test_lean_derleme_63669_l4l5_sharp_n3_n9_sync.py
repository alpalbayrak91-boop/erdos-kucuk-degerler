"""Tests for L4 sharpness (N >= 3) and M_4(N) band (N >= 9) Lean 4.33.1 layer."""
from __future__ import annotations

import hashlib
import json
from math import comb
from pathlib import Path
import re
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_JSON = REPO_ROOT / "data" / "lean_derleme_63669_l4l5_sharp_n3_n9_katman.json"
FORMAL_SRC = REPO_ROOT / "formal" / "Erdos272L4L5SharpnessAllNGe3AndGe9.lean"
SYNCED_SRC = REPO_ROOT / "formal" / "erdos272" / "Erdos272L4L5SharpnessAllNGe3AndGe9.lean"
README_MD = REPO_ROOT / "formal" / "erdos272" / "README.md"

SHA256_RE = re.compile(r"^[0-9a-f]{64}\Z")
FORBIDDEN_CURRENCY_CHARS = tuple(chr(c) for c in (36, 8378, 8364, 163))


class TestLeanDerleme63669L4L5SharpN3N9Sync(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.data_raw = DATA_JSON.read_text(encoding="utf-8")
        cls.data = json.loads(cls.data_raw)
        cls.readme_text = README_MD.read_text(encoding="utf-8")
        cls.formal_bytes = FORMAL_SRC.read_bytes()
        cls.synced_bytes = SYNCED_SRC.read_bytes()
        cls.src_text = cls.synced_bytes.decode("utf-8")

    def test_layer_synced_clean_and_sealed(self) -> None:
        self.assertTrue(FORMAL_SRC.is_file())
        self.assertTrue(SYNCED_SRC.is_file())
        src_sha = hashlib.sha256(self.formal_bytes).hexdigest()
        dst_sha = hashlib.sha256(self.synced_bytes).hexdigest()
        self.assertEqual(src_sha, dst_sha)
        self.assertEqual(src_sha, self.data["layer"]["source_sha256"])
        self.assertIn(src_sha, self.readme_text)
        self.assertIn("Erdos272L4L5SharpnessAllNGe3AndGe9.lean", self.readme_text)

        self.assertIn("import FormalConjectures.ErdosProblems.«272»", self.src_text)
        self.assertIn("import Erdos272L5FourAvoidersTheorem", self.src_text)
        for thm_name in (
            "theorem exists_one_avoider_family_card_choose_two_sub_one_all_ge_3",
            "theorem exists_avoider_family_9_5_card_33",
            "theorem exists_four_avoider_family_card_choose_two_sub_three_all_ge_9",
            "theorem four_avoider_band_all_ge_9",
        ):
            self.assertIn(thm_name, self.src_text)

        no_block = re.sub(r"(?s)/-.*?-/", "", self.src_text)
        code_only = "\n".join(ln.split("--", 1)[0] for ln in no_block.splitlines())
        self.assertNotIn("sorry", code_only.lower())
        self.assertNotIn("native_decide", code_only)
        self.assertNotRegex(code_only, r"(?m)^\s*axiom\b")

        for label, content in (("json", self.data_raw), ("lean", self.src_text)):
            for ch in FORBIDDEN_CURRENCY_CHARS:
                self.assertNotIn(ch, content, f"Forbidden currency char {ch!r} in {label}")
        self.assertNotIn("/" + "home/", self.data_raw)
        self.assertEqual(self.data["cost_usd"], "0.0000 USD")

    def test_olean_trust0_and_leanchecker_seals(self) -> None:
        layer = self.data["layer"]
        self.assertEqual(layer["exit_code"], 0)
        self.assertTrue(layer["warning_as_error"])
        self.assertFalse(layer["has_sorry_ax"])
        self.assertEqual(layer["olean"]["nlink"], 1)
        olean_sha = layer["olean"]["sha256"]
        self.assertRegex(olean_sha, SHA256_RE)
        self.assertIn(olean_sha, self.readme_text)

        probe = self.data["trust0_import_probe"]
        self.assertEqual(probe["exit_code"], 0)
        self.assertTrue(probe["trust_zero"])
        self.assertTrue(probe["warning_as_error"])
        self.assertEqual(probe["stderr_lines"], [])

        lc = self.data["leanchecker_independent_replay"]
        self.assertEqual(lc["leanchecker_returncode"], 0)
        self.assertEqual(lc["stderr"], "")
        self.assertEqual(lc["olean_st_nlink"], 1)
        self.assertEqual(lc["olean_sha256"], olean_sha)

        sync_res = self.data["sync_result"]
        self.assertTrue(sync_res["byte_identical"])
        self.assertEqual(sync_res["target_nlink"], 1)
        self.assertEqual(sync_res["olean_sha256"], olean_sha)

    def test_base_witness_cardinalities(self) -> None:
        self.assertEqual(comb(3, 2) - 1, 2)
        self.assertEqual(comb(9, 2) - 3, 33)


if __name__ == "__main__":
    unittest.main()
