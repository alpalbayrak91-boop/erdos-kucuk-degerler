#!/usr/bin/env python3
"""
Birim Test Paketi - FLEX-OM-DERIN-38A8F707
Erdos Problem 272 (KONU-E272-K6-PSI-MERDIVENI) Dalga 27 (V15-TUR-20261214081312-8C9621)
COI=0 Bagimsiz Yeniden Uretim, Kapsam Boslugu ve Kanonik Finset Kopru Testleri.
Denetci : faruki985310 (Model: Carbon)
Hijyen  : python3 -O uyumlu (0 ast.Assert), chr(36) == 0 (yalniz USD).
"""
from __future__ import annotations

import ast
import importlib.util
import os
import unittest
from pathlib import Path


def _load_repro_module():
    here = Path(__file__).resolve()
    candidates = [
        here.parent.parent / "e272" / "denetim_flex_om_derin_38a8f707" / "repro_audit_dalga27_8c9621.py",
        here.parent.parent / "tools" / "repro_audit_dalga27_8c9621.py",
        Path("/home/alp/workspace/agent-hub/projects/e272/denetim_flex_om_derin_38a8f707/repro_audit_dalga27_8c9621.py"),
    ]
    for p in candidates:
        if p.is_file():
            spec = importlib.util.spec_from_file_location("repro_audit_dalga27_8c9621", str(p))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(mod)
                return mod, p
    raise FileNotFoundError("repro_audit_dalga27_8c9621.py bulunamadi")


class TestFlexOmDerin38A8F707Dalga27Repro(unittest.TestCase):
    def test_01_zero_assert_and_zero_chr36_hygiene(self) -> None:
        self_src = Path(__file__).read_text(encoding="utf-8")
        self_tree = ast.parse(self_src)
        self.assertEqual(
            sum(1 for n in ast.walk(self_tree) if isinstance(n, ast.Assert)), 0
        )
        self.assertEqual(sum(1 for ch in self_src if ord(ch) == 36), 0)

        mod, mod_path = _load_repro_module()
        hyg = mod.check_self_hygiene(mod_path.read_text(encoding="utf-8"))
        self.assertEqual(hyg["ast_assert_count"], 0)
        self.assertEqual(hyg["chr36_count"], 0)

    def test_02_full_forensic_reproduction_and_len13_upgrade(self) -> None:
        mod, _ = _load_repro_module()
        ws_default = "/home/alp/workspace/agent-hub/projects"
        ws = ws_default if os.path.isdir(os.path.join(ws_default, "e272")) else None
        res = mod.run_full_audit(ws)

        if ws is not None:
            self.assertTrue(res["manifest_report"]["checked"])
            self.assertEqual(res["manifest_report"]["changed_author_files"], 0)
            scans = res["lean_lexical_scans"]
            d27b = scans[
                "e272/lean/Erdos272_CepheA1_K6_Dalga27B_ExtendedRayAllLe9_C44Closure_Ultra5_20261214.lean"
            ]
            d27a = scans[
                "e272/lean/Erdos272_CepheA1_K6_Dalga27A_MantelK4Free_C45_Zone2Le11_Ultra5_20261214.lean"
            ]
            self.assertEqual(d27b["theorem_count"], 112)
            self.assertEqual(d27b["sorry_tokens"], 0)
            self.assertEqual(d27b["native_decide_tokens"], 0)
            self.assertEqual(d27b["decide_tokens"], 79)
            self.assertEqual(d27a["theorem_count"], 185)
            self.assertEqual(d27a["sorry_tokens"], 0)
            self.assertEqual(d27a["native_decide_tokens"], 0)
            self.assertEqual(d27a["decide_tokens"], 49)

            fin_rel = "e272/denetim_flex_om_derin_38a8f707/Erdos272_Denetim_Dalga27_CanonicalFinsetBridge_MantelAndRaySigma_20261219.lean"
            if fin_rel in scans:
                self.assertEqual(scans[fin_rel]["theorem_count"], 23)
                self.assertEqual(scans[fin_rel]["sorry_tokens"], 0)
                self.assertEqual(scans[fin_rel]["decide_tokens"], 0)
                self.assertEqual(scans[fin_rel]["chr36_count"], 0)

        s1 = res["s1_coupled_k4_and_phi"]
        self.assertEqual(s1["thresholds_r2_r3_r4_legal"], [4, 7, 19])
        self.assertEqual(s1["n_le_18_pairs_checked"], 755820)
        self.assertEqual(s1["n_eq_19_pairs_checked"], 406980)
        self.assertEqual(s1["n_6_to_19_total_pairs_checked"], 1162800)
        self.assertEqual(s1["n_le_18_coupled_k4_hits"], 0)
        self.assertEqual(s1["n_eq_19_coupled_k4_hits"], 18)
        self.assertEqual(s1["n_eq_19_all_ap_extensible_hits"], 18)
        self.assertEqual(s1["famC45_phi"], 89)
        self.assertEqual(s1["min_all_ap_n19_witness"]["phi"], 84)
        self.assertEqual(s1["non_contiguous_legal_u15_witness"]["u_card"], 15)
        self.assertEqual(s1["non_contiguous_legal_u15_witness"]["phi"], 46)

        s2 = res["s2_mantel_and_oeis_a213434"]
        self.assertEqual(s2["oeis_a213434_n1_to_7"], [1, 2, 7, 41, 388, 5789, 133501])
        self.assertEqual(s2["sum_n1_to_6_python_cleanroom"], 6228)
        self.assertEqual(s2["sum_n1_to_7_cpp_full"], 139729)
        self.assertEqual(s2["tier1_du_le_mu_plus_2_failures"], 0)
        self.assertEqual(s2["tier2_du_ge_5_le_mu_plus_1_failures"], 0)
        self.assertEqual(s2["tier3_du_ge_6_le_mu_failures"], 0)
        self.assertEqual(s2["s0_empty_violations"], 0)

        s3 = res["s3_extended_rays_and_mixed_sigma"]
        self.assertEqual(s3["total_canonical_rays_7region_checked"], 13056)
        self.assertEqual(s3["total_canonical_rays_15region_len13_checked"], 23520)
        self.assertEqual(
            s3["len10_exact_four_omissions_7region"],
            [[2, 8], [4, 6], [6, 4], [8, 2]],
        )
        self.assertEqual(s3["len13_shapes_covered_15region"], 98)
        self.assertEqual(
            s3["len14_exact_six_omissions_15region"],
            [[2, 12], [4, 10], [6, 8], [8, 6], [10, 4], [12, 2]],
        )
        self.assertEqual(s3["mixed_sigma_failures"], 0)
        self.assertEqual(s3["scalefree_coprime_matching_le40"]["shapes_matched"], 854)


if __name__ == "__main__":
    unittest.main()
