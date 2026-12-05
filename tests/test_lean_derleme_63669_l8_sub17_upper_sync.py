"""Tests for Layer L8 (sub-17 c>=4 upper bound 5<=N<=16 and exact plateau 9<=N<=16)."""
from __future__ import annotations

import hashlib
import json
from math import comb
from pathlib import Path
import re
import unittest

from tools.eylem_63669_izole_lean_kurtarma import (
    audit_erdos272_l5_strict_base_loss_sub17,
    peel_and_solve_avoider_clique_exact,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_JSON = REPO_ROOT / "data" / "lean_derleme_63669_l8_sub17_upper_katman.json"
FORMAL_THRESH = REPO_ROOT / "formal" / "Erdos272L5ThresholdNLe16Theorem.lean"
SYNCED_THRESH = REPO_ROOT / "formal" / "erdos272" / "Erdos272L5ThresholdNLe16Theorem.lean"
FORMAL_L8 = REPO_ROOT / "formal" / "Erdos272L8Sub17FourAvoidersExactPlateau.lean"
SYNCED_L8 = REPO_ROOT / "formal" / "erdos272" / "Erdos272L8Sub17FourAvoidersExactPlateau.lean"
README_MD = REPO_ROOT / "formal" / "erdos272" / "README.md"

SHA256_RE = re.compile(r"^[0-9a-f]{64}\Z")
FORBIDDEN_CURRENCY_CHARS = tuple(chr(c) for c in (36, 8378, 8364, 163))


class TestLeanDerleme63669L8Sub17UpperSync(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.data_raw = DATA_JSON.read_text(encoding="utf-8")
        cls.data = json.loads(cls.data_raw)
        cls.readme_text = README_MD.read_text(encoding="utf-8")
        cls.thresh_text = SYNCED_THRESH.read_text(encoding="utf-8")
        cls.l8_text = SYNCED_L8.read_text(encoding="utf-8")

    def test_l8_files_synced_clean_and_axiom_free(self) -> None:
        for formal_p, synced_p, key in (
            (FORMAL_THRESH, SYNCED_THRESH, "layer_l8_threshold"),
            (FORMAL_L8, SYNCED_L8, "layer_l8_plateau_bridge"),
        ):
            self.assertTrue(formal_p.is_file())
            self.assertTrue(synced_p.is_file())
            src_sha = hashlib.sha256(formal_p.read_bytes()).hexdigest()
            dst_sha = hashlib.sha256(synced_p.read_bytes()).hexdigest()
            self.assertEqual(src_sha, dst_sha)
            self.assertEqual(src_sha, self.data[key]["source_sha256"])
            self.assertIn(src_sha, self.readme_text)
            self.assertIn(formal_p.name, self.readme_text)

            text = synced_p.read_text(encoding="utf-8")
            self.assertIn("import FormalConjectures.ErdosProblems.«272»", text)
            no_block = re.sub(r"(?s)/-.*?-/(?!$)", "", re.sub(r"(?s)/-.*?-/", "", text))
            code_only = "\n".join(ln.split("--", 1)[0] for ln in no_block.splitlines())
            self.assertNotIn("sorry", code_only.lower())
            self.assertNotIn("native_decide", code_only)
            self.assertNotRegex(code_only, r"(?m)^\s*axiom\b")

        for thm_name in (
            "theorem card_le_choose_two_sub_three_of_avoider_card_ge_four_le_sixteen",
            "theorem card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_four_le_sixteen",
            "theorem card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_four_five_to_sixteen",
            "theorem card_filter_mem_le_choose_two_sub_three_of_avoider_mem_le_sixteen",
        ):
            self.assertIn(thm_name, self.thresh_text)

        for thm_name in (
            "theorem four_avoider_upper_bound_five_to_sixteen",
            "theorem four_avoider_sharp_extremal_nine_to_sixteen",
            "theorem four_avoider_phase_transition_all_ge_nine",
        ):
            self.assertIn(thm_name, self.l8_text)

        for label, content in (
            ("json", self.data_raw),
            ("readme", self.readme_text),
            ("thresh", self.thresh_text),
            ("l8", self.l8_text),
        ):
            for ch in FORBIDDEN_CURRENCY_CHARS:
                self.assertNotIn(ch, content, f"Forbidden currency char {ch!r} in {label}")
        self.assertNotIn("/" + "home/", self.data_raw)
        self.assertEqual(self.data["cost_usd"], "0.0000 USD")
        self.assertEqual(self.data["paket_kodu"], "PAKET-E272-L8-SUB17-UPPER-LEAN-20261208")

    def test_l8_olean_leanchecker_and_trust0_seals(self) -> None:
        for key in ("layer_l8_threshold", "layer_l8_plateau_bridge"):
            layer = self.data[key]
            self.assertEqual(layer["exit_code"], 0)
            self.assertTrue(layer["warning_as_error"])
            self.assertEqual(layer["olean"]["nlink"], 1)
            olean_sha = layer["olean"]["sha256"]
            self.assertRegex(olean_sha, SHA256_RE)
            self.assertIn(olean_sha, self.readme_text)

            lc = layer["leanchecker"]
            self.assertEqual(lc["returncode"], 0)
            self.assertEqual(lc["stderr"], "")

            probe = layer["trust0_probe"]
            self.assertEqual(probe["exit_code"], 0)
            self.assertTrue(probe["trust_zero"])
            self.assertTrue(probe["warning_as_error"])
            self.assertEqual(probe["stderr_lines"], [])
            for line in probe["stdout_lines"]:
                self.assertNotIn("sorryAx", line)
                self.assertIn("depends on axioms: [propext, Classical.choice, Quot.sound]", line)

    def test_sub17_numerical_consistency(self) -> None:
        r9 = peel_and_solve_avoider_clique_exact(9, 5, [-4, -3, -1, 2])
        self.assertEqual(r9["max_family_card"], comb(9, 2) - 3)
        audit11 = audit_erdos272_l5_strict_base_loss_sub17(11)
        self.assertTrue(audit11["all_strictly_below_choose_two_minus_two"])
        self.assertEqual(audit11["min_deficit_from_choose_two"], 3)


if __name__ == "__main__":
    unittest.main()
