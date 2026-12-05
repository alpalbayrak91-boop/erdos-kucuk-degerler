"""Tests for Layer L7 (sub-17 c=4 plateau, c=5 N>=13 regime, lossless peeling operator, and M_5 sequence)."""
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
    verify_erdos272_l7_witnesses_source,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_JSON = REPO_ROOT / "data" / "lean_derleme_63669_l7_sub17_m5_katman.json"
REPORT_MD = REPO_ROOT / "lean_derleme_63669_l7_sub17_m5_rapor.md"
FORMAL_L7 = REPO_ROOT / "formal" / "Erdos272L7Sub17AndFiveAvoidersSharpness.lean"
SYNCED_L7 = REPO_ROOT / "formal" / "erdos272" / "Erdos272L7Sub17AndFiveAvoidersSharpness.lean"
README_MD = REPO_ROOT / "formal" / "erdos272" / "README.md"
SOUNDNESS_LEAN = REPO_ROOT / "formal" / "Erdos272IsolatedBuildAdmissionSoundness.lean"

SHA256_RE = re.compile(r"^[0-9a-f]{64}\Z")
FORBIDDEN_CURRENCY_CHARS = tuple(chr(c) for c in (36, 8378, 8364, 163))


class TestLeanDerleme63669L7Sub17M5Sync(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.data_raw = DATA_JSON.read_text(encoding="utf-8")
        cls.data = json.loads(cls.data_raw)
        cls.report_text = REPORT_MD.read_text(encoding="utf-8")
        cls.readme_text = README_MD.read_text(encoding="utf-8")
        cls.formal_bytes = FORMAL_L7.read_bytes()
        cls.synced_bytes = SYNCED_L7.read_bytes()
        cls.l7_text = cls.synced_bytes.decode("utf-8")
        cls.soundness_text = SOUNDNESS_LEAN.read_text(encoding="utf-8")

    def test_l7_layer_synced_clean_and_sealed(self) -> None:
        self.assertTrue(FORMAL_L7.is_file())
        self.assertTrue(SYNCED_L7.is_file())
        src_sha = hashlib.sha256(self.formal_bytes).hexdigest()
        dst_sha = hashlib.sha256(self.synced_bytes).hexdigest()
        self.assertEqual(src_sha, dst_sha)
        self.assertEqual(src_sha, self.data["layer_l7"]["source_sha256"])
        self.assertIn(src_sha, self.readme_text)
        self.assertIn(src_sha, self.report_text)
        self.assertIn("Erdos272L7Sub17AndFiveAvoidersSharpness.lean", self.readme_text)

        self.assertIn("import FormalConjectures.ErdosProblems.«272»", self.l7_text)
        self.assertIn("import Erdos272L5FourAvoidersTheorem", self.l7_text)
        for thm_name in (
            "theorem exists_avoider_family_9_5_card_33",
            "theorem exists_four_avoider_family_card_choose_two_sub_three_all_ge_9",
            "theorem exists_avoider_family_13_7_card_75",
            "theorem exists_five_avoider_family_card_choose_two_sub_three_all_ge_13",
            "theorem five_avoider_bounds_all_ge_13",
        ):
            self.assertIn(thm_name, self.l7_text)

        self.assertNotIn("sorry", self.l7_text.lower())
        self.assertNotIn("native_decide", self.l7_text)
        no_block = re.sub(r"(?s)/-.*?-/(?!/)", "", self.l7_text)
        code_only = "\n".join(ln.split("--", 1)[0] for ln in no_block.splitlines())
        self.assertNotRegex(code_only, r"(?m)^\s*axiom\b")

        for label, content in (
            ("json", self.data_raw),
            ("report", self.report_text),
            ("l7_lean", self.l7_text),
            ("readme", self.readme_text),
            ("soundness", self.soundness_text),
        ):
            for ch in FORBIDDEN_CURRENCY_CHARS:
                self.assertNotIn(ch, content, f"Forbidden currency char {ch!r} in {label}")
        for label, content in (("json", self.data_raw), ("report", self.report_text)):
            self.assertNotIn("/" + "home/", content, f"Raw home path leaked in {label}")

        self.assertEqual(self.data["cost_usd"], "0.0000 USD")
        self.assertEqual(self.data["paket_kodu"], "PAKET-E63669-L5-FOUR-AVOIDERS-20261206")

    def test_l7_olean_trust0_and_leanchecker_seals(self) -> None:
        layer = self.data["layer_l7"]
        self.assertEqual(layer["exit_code"], 0)
        self.assertTrue(layer["warning_as_error"])
        self.assertFalse(layer["has_sorry_ax"])
        self.assertEqual(layer["olean"]["nlink"], 1)
        olean_sha = layer["olean"]["sha256"]
        self.assertRegex(olean_sha, SHA256_RE)
        self.assertIn(olean_sha, self.readme_text)
        self.assertIn(olean_sha, self.report_text)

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

    def test_l7_witness_parser_peeling_solver_and_sub17_audit(self) -> None:
        parsed = verify_erdos272_l7_witnesses_source(self.l7_text)
        self.assertTrue(parsed["n9_z5"]["valid"])
        self.assertEqual(parsed["n9_z5"]["card_g"], 33)
        self.assertEqual(parsed["n9_z5"]["deficit"], 3)
        self.assertTrue(parsed["n13_z7"]["valid"])
        self.assertEqual(parsed["n13_z7"]["card_g"], 75)
        self.assertEqual(parsed["n13_z7"]["deficit"], 3)

        r9 = peel_and_solve_avoider_clique_exact(9, 5, [-4, -3, -1, 2])
        self.assertEqual(r9["max_family_card"], 33)
        self.assertEqual(r9["peeled_z_candidates"], 18)

        r13 = peel_and_solve_avoider_clique_exact(13, 7, [-4, -3, -1, 2, 3])
        self.assertEqual(r13["max_family_card"], 75)
        self.assertEqual(r13["peeled_z_candidates"], 31)

        r17 = peel_and_solve_avoider_clique_exact(17, 9, [-8, -2, 1, 4])
        self.assertEqual(r17["max_family_card"], 134)
        self.assertEqual(r17["peeled_z_candidates"], 16)

        audit11 = audit_erdos272_l5_strict_base_loss_sub17(11)
        self.assertTrue(audit11["all_strictly_below_choose_two_minus_two"])
        self.assertEqual(audit11["min_deficit_from_choose_two"], 3)
        self.assertEqual(audit11["checked_base_loss_le_two_full_pairs"], 52)
        self.assertEqual(audit11["non_zigzag_gp0_pairs_previously_unverified"], 52)

    def test_m5_sequence_and_pure_init_peeling_soundness(self) -> None:
        seq = self.data["m5_exact_sequence_n6_to_22"]["values"]
        self.assertEqual(len(seq), 17)
        self.assertEqual(seq[:7], [0, 13, 22, 32, 41, 51, 62])
        for idx, n in enumerate(range(13, 23), start=7):
            self.assertEqual(seq[idx], comb(n, 2) - 3)

        for thm in (
            "theorem sequential_eight_layer_peak_bounded",
            "theorem private_bad_pair_peel_preserves_net_gain",
            "theorem c5_deficit_three_step_extension_invariant",
            "theorem l7_witness_9_and_13_identities",
        ):
            self.assertIn(thm, self.soundness_text)


if __name__ == "__main__":
    unittest.main()
