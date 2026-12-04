# SPDX-License-Identifier: MIT
"""Unit tests for Erdos #272 BOSLUK 1, 2, 3 Modal Parallel SAT Runner, JSON Witnesses & Pure-Init Lean 4.36.0 file (STRAT-A8CB688B9C)."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import pathlib
import re
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
RUNNER_PATH = ROOT / "tools" / "erdos272_bosluk123_modal_sat_runner.py"
JSON_PATH = ROOT / "data" / "erdos272_bosluk123_modal_sat_results.json"
LEAN_PATH = ROOT / "formal" / "Erdos272TwoStarBosluk3LargeMyAnd3BClosure.lean"


def _load_runner_module():
    spec = importlib.util.spec_from_file_location("erdos272_bosluk123_modal_sat_runner", RUNNER_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


class TestErdos272Bosluk123ModalSatRunner(unittest.TestCase):
    def test_files_exist_and_usd_discipline(self) -> None:
        for p in (RUNNER_PATH, JSON_PATH, LEAN_PATH):
            self.assertTrue(p.is_file(), f"Missing artifact: {p}")
            text = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Forbidden currency symbol in {p}")
            self.assertNotIn("/home/" + "alp", text, f"Forbidden host path in {p}")

    def test_three_separate_modal_functions_and_n_ranges(self) -> None:
        src = RUNNER_PATH.read_text(encoding="utf-8")
        self.assertIn("def modal_sat_bosluk_1(", src)
        self.assertIn("def modal_sat_bosluk_2(", src)
        self.assertIn("def modal_sat_bosluk_3(", src)
        mod = _load_runner_module()
        self.assertEqual(mod.BOSLUK_N_RANGES["BOSLUK_1"], [4, 36])
        self.assertEqual(mod.BOSLUK_N_RANGES["BOSLUK_2"], [5, 20])
        self.assertEqual(
            mod.BOSLUK_N_RANGES["BOSLUK_3"],
            {
                "alt_rejim_3A_Q0_in_Fy": [5, 16],
                "alt_rejim_3B_Q0_notin_Fy_Ty_bos": [4, 14],
            },
        )

    def test_json_schema_bulundu_bulunmadi_and_yok_sentinel(self) -> None:
        data = json.loads(JSON_PATH.read_text(encoding="utf-8"))
        self.assertEqual(data["paket_kodu"], "STRAT-A8CB688B9C")
        self.assertEqual(data["para_birimi"], "USD")
        self.assertEqual(data["modal_havuz_ve_maliyet"]["modal_kullanim_usd"], 0.0)
        self.assertEqual(data["modal_havuz_ve_maliyet"]["alp_bulut_cpu_arama_saniye"], 0.0)

        tbl = data["bosluk_karsi_ornek_tablosu"]
        for gap_key in ("BOSLUK_1", "BOSLUK_2", "BOSLUK_3"):
            self.assertIn(gap_key, tbl)
            main_t = tbl[gap_key]["ana_hedef_sinir"]
            self.assertEqual(main_t["durum"], "bulunmadi")
            self.assertEqual(main_t["tanik"], "yok")
            sub_t = tbl[gap_key]["naif_alt_lemma_karsi_ornek"]
            self.assertEqual(sub_t["durum"], "bulundu")
            self.assertIsInstance(sub_t["tanik"], dict)

        seq33 = tbl["BOSLUK_1"]["kesin_dizi_N4_to_N36"]["max_C_star_ab"]
        self.assertEqual(len(seq33), 33)
        self.assertEqual(
            seq33,
            [
                0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 5, 6, 6, 6,
                8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10,
                12, 12, 12, 12, 12, 12,
            ],
        )

    def test_first_principles_witness_verification_and_modal_preflight(self) -> None:
        mod = _load_runner_module()
        rep_auto = mod.dispatch_bosluk123_modal_sat(mode="verify-disk", json_path=JSON_PATH)
        self.assertEqual(rep_auto["status"], "OK")
        self.assertEqual(rep_auto["modal_kullanim_usd"], 0.0)
        self.assertEqual(
            rep_auto["results_json_sha256"],
            hashlib.sha256(JSON_PATH.read_bytes()).hexdigest(),
        )

        preflight_empty = mod.check_modal_token_preflight(home_dir="/nonexistent", environ={})
        self.assertFalse(preflight_empty["ready"])
        self.assertEqual(preflight_empty["status"], "ALP_GEREKLI")

    def test_lean_theorems_and_transparency(self) -> None:
        lean_txt = LEAN_PATH.read_text(encoding="utf-8")
        code_only = strip_lean_comments(lean_txt)
        self.assertIsNone(re.search(r"\bsorry\b", code_only))
        self.assertIsNone(re.search(r"\bnative_decide\b", code_only))
        expected_theorems = (
            "choose2_pascal",
            "bosluk1_d12_n31_outer_extension_unlock_arithmetic",
            "bosluk1_n31_d12_size12_witness_valid_by_decide",
            "bosluk2_strict_intermediate_band_two_width_threshold",
            "bosluk3a_large_my_d1_prefix_suffix_unconditional",
            "bosluk3a_large_my_quadratic_qfy_domination",
            "bosluk3b_ty_empty_missing_pair_lower_bound",
            "bosluk3b_two_center_swap_closure",
            "bosluk3a_N16_naive_hgap3_counterexample_valid_by_decide",
        )
        for thm in expected_theorems:
            self.assertIn(f"theorem {thm}", code_only)


if __name__ == "__main__":
    unittest.main()
