"""Tests for Layer L8 (N <= 16 c >= 4 upper bound, exact M_4(9..16) and M_5(13..16) sharpness, and N >= 9 phase transition)."""
from __future__ import annotations

import hashlib
import json
from math import comb
from pathlib import Path
import re
import unittest

REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_JSON = REPO_ROOT / "data" / "lean_derleme_63669_l8_sub17_sharpness_katman.json"
FORMAL_L5T = REPO_ROOT / "formal" / "Erdos272L5ThresholdNLe16Theorem.lean"
SYNCED_L5T = REPO_ROOT / "formal" / "erdos272" / "Erdos272L5ThresholdNLe16Theorem.lean"
FORMAL_L8 = REPO_ROOT / "formal" / "Erdos272L8Sub17SharpnessAll9LeNLe16.lean"
SYNCED_L8 = REPO_ROOT / "formal" / "erdos272" / "Erdos272L8Sub17SharpnessAll9LeNLe16.lean"
README_MD = REPO_ROOT / "formal" / "erdos272" / "README.md"

SHA256_RE = re.compile(r"^[0-9a-f]{64}\Z")
FORBIDDEN_CURRENCY_CHARS = tuple(chr(c) for c in (36, 8378, 8364, 163))


def _strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"(?s)/-.*?-/(?!/)", "", text)
    return "\n".join(ln.split("--", 1)[0] for ln in no_block.splitlines())


class TestLeanDerleme63669L8Sub17SharpnessSync(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.data_raw = DATA_JSON.read_text(encoding="utf-8")
        cls.data = json.loads(cls.data_raw)
        cls.readme_text = README_MD.read_text(encoding="utf-8")
        cls.l5t_formal = FORMAL_L5T.read_bytes()
        cls.l5t_synced = SYNCED_L5T.read_bytes()
        cls.l8_formal = FORMAL_L8.read_bytes()
        cls.l8_synced = SYNCED_L8.read_bytes()
        cls.l5t_text = cls.l5t_synced.decode("utf-8")
        cls.l8_text = cls.l8_synced.decode("utf-8")

    def test_l5t_and_l8_synced_clean_and_recorded(self) -> None:
        for src_b, dst_b, key, fname in (
            (self.l5t_formal, self.l5t_synced, "layer_l5_threshold_nle16", "Erdos272L5ThresholdNLe16Theorem.lean"),
            (self.l8_formal, self.l8_synced, "layer_l8_sub17_sharpness", "Erdos272L8Sub17SharpnessAll9LeNLe16.lean"),
        ):
            src_sha = hashlib.sha256(src_b).hexdigest()
            dst_sha = hashlib.sha256(dst_b).hexdigest()
            self.assertEqual(src_sha, dst_sha)
            self.assertEqual(src_sha, self.data[key]["source_sha256"])
            self.assertIn(src_sha, self.readme_text)
            self.assertIn(fname, self.readme_text)

        self.assertIn("import FormalConjectures.ErdosProblems.«272»", self.l5t_text)
        self.assertIn("import FormalConjectures.ErdosProblems.«272»", self.l8_text)
        self.assertIn("import Erdos272L5ThresholdNLe16Theorem", self.l8_text)
        self.assertIn("import Erdos272L7Sub17AndFiveAvoidersSharpness", self.l8_text)
        self.assertIn("import Erdos272L5L6SharpnessAllNGe17", self.l8_text)

        for thm in (
            "theorem card_le_choose_two_sub_three_of_avoider_card_ge_four_le_sixteen",
            "theorem card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_four_le_sixteen",
            "theorem card_filter_mem_le_choose_two_sub_three_of_avoider_mem_le_sixteen",
            "theorem card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_four_five_to_sixteen",
        ):
            self.assertIn(thm, self.l5t_text)

        for thm in (
            "theorem four_avoider_sharp_extremal_all_9_to_16",
            "theorem four_avoider_complete_phase_transition_all_ge_9",
            "theorem five_avoider_sharp_extremal_all_13_to_16",
            "theorem five_avoider_degree_le_choose_two_sub_three_le_sixteen",
        ):
            self.assertIn(thm, self.l8_text)

        for label, txt in (("l5t", self.l5t_text), ("l8", self.l8_text)):
            code = _strip_lean_comments(txt)
            self.assertNotIn("sorry", code.lower(), f"sorry found in {label}")
            self.assertNotIn("native_decide", code, f"native_decide found in {label}")
            self.assertNotRegex(code, r"(?m)^\s*axiom\b", f"axiom found in {label}")

        # L8 bridge module is 100% structural (zero decide calls in code)
        self.assertNotIn("decide", _strip_lean_comments(self.l8_text))

        for label, content in (
            ("json", self.data_raw),
            ("l5t", self.l5t_text),
            ("l8", self.l8_text),
            ("readme", self.readme_text),
        ):
            for ch in FORBIDDEN_CURRENCY_CHARS:
                self.assertNotIn(ch, content, f"Forbidden currency char {ch!r} in {label}")
        self.assertNotIn("/" + "home/", self.data_raw)
        self.assertEqual(self.data["cost_usd"], "0.0000 USD")
        self.assertEqual(self.data["paket_kodu"], "PAKET-E272-L8-SUB17-UPPER-LEAN-20261208")

    def test_olean_leanchecker_trust0_and_plateau_values(self) -> None:
        for key in ("layer_l5_threshold_nle16", "layer_l8_sub17_sharpness"):
            layer = self.data[key]
            self.assertTrue(layer["warning_as_error"])
            self.assertFalse(layer["has_sorry_ax"])
            olean_sha = layer["olean"]["sha256"]
            self.assertRegex(olean_sha, SHA256_RE)
            self.assertEqual(layer["olean"]["nlink"], 1)
            self.assertIn(olean_sha, self.readme_text)
            lc = layer["leanchecker_independent_replay"]
            self.assertEqual(lc["leanchecker_returncode"], 0)
            self.assertEqual(lc["stderr"], "")
            self.assertEqual(lc["olean_sha256"], olean_sha)

        probe = self.data["trust0_import_probe"]
        self.assertEqual(probe["exit_code"], 0)
        self.assertTrue(probe["trust_zero"])
        self.assertTrue(probe["warning_as_error"])
        self.assertEqual(probe["theorems_verified"], 8)
        self.assertEqual(probe["stderr_lines"], [])

        self.assertEqual(
            self.data["sub17_plateau_exact_values"]["m4_n9_to_16"],
            [comb(n, 2) - 3 for n in range(9, 17)],
        )
        self.assertEqual(
            self.data["sub17_plateau_exact_values"]["m5_n13_to_16"],
            [comb(n, 2) - 3 for n in range(13, 17)],
        )


if __name__ == "__main__":
    unittest.main()
