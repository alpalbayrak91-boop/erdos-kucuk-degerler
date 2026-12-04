"""Tests for PAKET-E63669-L5-FOUR-AVOIDERS-20261206 isolated L5 build, 6/6 leanchecker replay, and formal/erdos272 sync."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import unittest

from tools.eylem_63669_izole_lean_kurtarma import (
    erdos272_l5_loss_lb_filter,
    verify_erdos272_l5_four_avoiders_small_n,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_JSON = REPO_ROOT / "data" / "lean_derleme_63669_l5_izole_katman.json"
REPORT_MD = REPO_ROOT / "lean_derleme_63669_l5_rapor.md"
FORMAL_L5 = REPO_ROOT / "formal" / "Erdos272L5FourAvoidersTheorem.lean"
ERDOS272_DIR = REPO_ROOT / "formal" / "erdos272"
SYNCED_L5 = ERDOS272_DIR / "Erdos272L5FourAvoidersTheorem.lean"
README_MD = ERDOS272_DIR / "README.md"
SOUNDNESS_LEAN = REPO_ROOT / "formal" / "Erdos272IsolatedBuildAdmissionSoundness.lean"

SHA256_RE = re.compile(r"^[0-9a-f]{64}\Z")
FORBIDDEN_CURRENCY_CHARS = tuple(chr(c) for c in (36, 8378, 8364, 163))


class TestLeanDerleme63669L5Sync(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.data_raw = DATA_JSON.read_text(encoding="utf-8")
        cls.data = json.loads(cls.data_raw)
        cls.report_text = REPORT_MD.read_text(encoding="utf-8")
        cls.readme_text = README_MD.read_text(encoding="utf-8")
        cls.formal_l5_bytes = FORMAL_L5.read_bytes()
        cls.synced_l5_bytes = SYNCED_L5.read_bytes()
        cls.l5_text = cls.synced_l5_bytes.decode("utf-8")
        cls.soundness_text = SOUNDNESS_LEAN.read_text(encoding="utf-8")

    def test_l5_source_and_synced_erdos272_identical_and_clean(self) -> None:
        self.assertTrue(FORMAL_L5.is_file())
        self.assertTrue(SYNCED_L5.is_file())
        src_sha = hashlib.sha256(self.formal_l5_bytes).hexdigest()
        dst_sha = hashlib.sha256(self.synced_l5_bytes).hexdigest()
        self.assertEqual(src_sha, dst_sha)
        self.assertIn(src_sha, self.readme_text)
        self.assertIn("Erdos272L5FourAvoidersTheorem.lean", self.readme_text)
        self.assertIn(src_sha, self.report_text)

        self.assertIn("import FormalConjectures.ErdosProblems.«272»", self.l5_text)
        for thm_name in (
            "theorem card_le_choose_two_sub_two_of_avoider_card_ge_four",
            "theorem card_le_choose_two_sub_two_of_sdiff_avoider_card_ge_four",
            "theorem card_filter_mem_le_choose_two_sub_two_of_avoider_mem",
            "theorem card_le_134_of_avoider_17_9",
            "theorem exists_step_extension_avoider_family",
            "theorem exists_avoider_family_preserving_deficit_ge",
        ):
            self.assertIn(thm_name, self.l5_text)

        self.assertNotIn("sorry", self.l5_text.lower())
        self.assertNotIn("native_decide", self.l5_text)
        no_block = re.sub(r"(?s)/-.*?-/(?!/)", "", self.l5_text)
        code_only = "\n".join(ln.split("--", 1)[0] for ln in no_block.splitlines())
        self.assertNotRegex(code_only, r"(?m)^\s*axiom\b")

    def test_l5_olean_seal_trust0_probe_and_six_layer_leanchecker(self) -> None:
        for label, content in (
            ("json", self.data_raw),
            ("report", self.report_text),
            ("l5_lean", self.l5_text),
            ("readme", self.readme_text),
            ("soundness", self.soundness_text),
        ):
            for ch in FORBIDDEN_CURRENCY_CHARS:
                self.assertNotIn(ch, content, f"Forbidden currency char {ch!r} in {label}")
        for label, content in (("json", self.data_raw), ("report", self.report_text)):
            self.assertNotIn("/" + "home/", content, f"Raw home path leaked in {label}")

        self.assertEqual(self.data["cost_usd"], "0.0000 USD")
        self.assertEqual(self.data["paket_kodu"], "PAKET-E63669-L5-FOUR-AVOIDERS-20261206")

        layers = {entry["layer_id"]: entry for entry in self.data["layers"]}
        self.assertIn("L5", layers)
        rec = layers["L5"]
        self.assertEqual(rec["exit_code"], 0)
        self.assertTrue(rec["warning_as_error"])
        self.assertFalse(rec["has_sorry_ax"])
        self.assertEqual(rec["olean"]["nlink"], 1)
        olean_sha = rec["olean"]["sha256"]
        self.assertRegex(olean_sha, SHA256_RE)
        self.assertIn(olean_sha, self.readme_text)
        self.assertIn(olean_sha, self.report_text)

        sync_res = self.data["sync_result"]
        self.assertTrue(sync_res["byte_identical"])
        self.assertEqual(sync_res["target_nlink"], 1)
        self.assertEqual(sync_res["olean_sha256"], olean_sha)

        probe = self.data["trust0_import_probe"]
        self.assertEqual(probe["exit_code"], 0)
        self.assertTrue(probe["trust_zero"])
        self.assertTrue(probe["warning_as_error"])
        self.assertEqual(probe["stderr_lines"], [])
        joined_probe = " ".join(probe["stdout_lines"])
        self.assertNotIn("sorryAx", joined_probe)
        for qname in (
            "Erdos272.card_le_choose_two_sub_two_of_avoider_card_ge_four",
            "Erdos272.card_le_choose_two_sub_two_of_sdiff_avoider_card_ge_four",
            "Erdos272.card_filter_mem_le_choose_two_sub_two_of_avoider_mem",
            "Erdos272.card_le_134_of_avoider_17_9",
            "Erdos272.exists_step_extension_avoider_family",
            "Erdos272.exists_avoider_family_preserving_deficit_ge",
        ):
            self.assertIn(qname, joined_probe)

        replay = self.data["leanchecker_independent_replay"]
        self.assertTrue(replay["all_passed"])
        self.assertFalse(replay["v436_leak_detected"])
        self.assertEqual(replay["layers_total"], 6)
        self.assertEqual(replay["layers_passed"], 6)
        by_layer = {m["layer"]: m for m in replay["modules"]}
        for lid in ("L1", "L2", "L3", "L4", "L5", "L6"):
            self.assertIn(lid, by_layer)
            mrec = by_layer[lid]
            self.assertEqual(mrec["leanchecker_returncode"], 0)
            self.assertEqual(mrec["stderr"], "")
            self.assertEqual(mrec["olean_st_nlink"], 1)
            self.assertRegex(mrec["olean_sha256"], SHA256_RE)
            self.assertIn(mrec["olean_sha256"], self.readme_text)

    def test_l5_loss_lb_pruning_operator_and_small_n_verifier(self) -> None:
        small = verify_erdos272_l5_four_avoiders_small_n(7)
        self.assertTrue(small["all_within_choose_two_minus_two"])
        self.assertEqual(small["checked_z_q_pairs"], 207)
        self.assertEqual(small["per_n_max_card"], {"5": 0, "6": 9, "7": 17})

        for n_sub12 in (5, 8, 9, 12):
            flt = erdos272_l5_loss_lb_filter(n_sub12)
            self.assertEqual(flt["certified_survivor_count"], 0)

        flt13 = erdos272_l5_loss_lb_filter(13)
        self.assertEqual(flt13["max_wide_step_d"], 3)
        self.assertEqual(flt13["certified_survivor_count"], 2)
        cz_set_13 = {tuple(x["cz"]) for x in flt13["certified_survivors"]}
        self.assertEqual(cz_set_13, {(-6, -2, 2, 3), (-3, -2, 2, 6)})

        flt17 = erdos272_l5_loss_lb_filter(17)
        self.assertEqual(flt17["max_wide_step_d"], 4)
        zigzag_hits = [
            x for x in flt17["certified_survivors"]
            if x["z"] == 9 and x["cz"] == [-8, -2, 1, 4]
        ]
        self.assertEqual(len(zigzag_hits), 1)
        self.assertTrue(zigzag_hits[0]["is_neg2_zigzag"])
        self.assertEqual(zigzag_hits[0]["certified_loss_lb"], 2)

    def test_pure_init_l5_soundness_theorems_present(self) -> None:
        self.assertNotIn("sorry", self.soundness_text.lower())
        for thm in (
            "theorem sequential_six_layer_peak_bounded",
            "theorem sequential_six_layer_peak_le_sum",
            "theorem l5_wide_step_four_mul_bound",
            "theorem l5_sub17_max_three_wide_steps",
            "theorem l5_three_case_deficit_two_sound",
            "theorem l5_sub16_deficit_three_sound",
            "theorem l5_step_extension_deficit_invariant",
        ):
            self.assertIn(thm, self.soundness_text)


if __name__ == "__main__":
    unittest.main()
