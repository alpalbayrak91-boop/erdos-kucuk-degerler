"""Regression and adversarial tamper tests for zarankiewicz_14x20_w134_mir_mbf_verifier.py.

Covers full ov_certs range verification (including ov in {7, 8, 9} across 89/96 records,
206 certificates total), exact ov_certs key-set equality, c2c1 / s_in / s_out tag
aliases, 3-column K_{3,3}-freeness check, witness subbounds, and stdlib/hygiene invariants.
"""

from __future__ import annotations

import ast
import copy
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import zarankiewicz_14x20_w134_mir_mbf_verifier as mod  # noqa: E402


class TestZarankiewicz14x20W134MirMbfVerifier(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.data = mod.load_bundle(mod.DEFAULT_BUNDLE)
        cls.certs = cls.data["certificates"]
        cls.open_profiles = cls.data["open_profiles"]
        cls.profs = mod.enum_kst(20, 134, 14, 728)
        cls.p_by_k = {mod.format_pkey(p): p for p in cls.profs}

    def test_01_census_partition_and_witnesses(self) -> None:
        self.assertEqual(len(self.profs), 1857)
        self.assertEqual(len(self.certs), 1769)
        self.assertEqual(len(self.open_profiles), 88)
        self.assertTrue(set(self.certs.keys()).isdisjoint(set(self.open_profiles)))
        self.assertEqual(set(self.certs.keys()) | set(self.open_profiles), set(self.p_by_k.keys()))
        sub_info = mod.verify_subbounds_and_witnesses(self.data["witnesses"])
        self.assertEqual(sub_info["global_sin_lb"], 1152)

    def test_02_stage2_ov_certs_regression_all_96_and_206_ge7(self) -> None:
        ov_keys = [
            pk
            for pk, rec in self.certs.items()
            if rec.get("stage") == "stage2_2col_empty_pair" and "ov_certs" in rec
        ]
        self.assertEqual(len(ov_keys), 96)
        ge7_records = 0
        ge7_certs = 0
        max_ov_seen = 0
        for pk in ov_keys:
            rec = self.certs[pk]
            d1, d2 = [int(x) for x in rec["pair"]]
            lo = max(0, d1 + d2 - 14)
            hi = min(d1, d2)
            if hi >= 7:
                ge7_records += 1
            for k_str in rec["ov_certs"]:
                kv = int(k_str)
                if kv >= 7:
                    ge7_certs += 1
                if kv > max_ov_seen:
                    max_ov_seen = kv
            self.assertEqual(set(rec["ov_certs"].keys()), {str(ov) for ov in range(lo, hi + 1)})
            stage = mod.verify_profile_record(self.p_by_k[pk], rec)
            self.assertEqual(stage, "stage2_2col_empty_pair")
        self.assertEqual(ge7_records, 89)
        self.assertEqual(ge7_certs, 206)
        self.assertEqual(max_ov_seen, 9)

    def test_03_stage3_3col_and_mbf_records(self) -> None:
        s3_keys = [
            pk
            for pk, rec in self.certs.items()
            if rec.get("stage") in ("stage3_3col_empty", "stage3_3col_venn_plus_mbf")
        ]
        self.assertEqual(len(s3_keys), 7)
        for pk in s3_keys:
            stage = mod.verify_profile_record(self.p_by_k[pk], self.certs[pk])
            self.assertIn(stage, ("stage3_3col_empty", "stage3_3col_venn_plus_mbf"))

    def test_04_c2c1_s_in_s_out_tag_aliases(self) -> None:
        cells = [(3, 3), (1, 5), (2, 4), (0, 2)]
        fixed_degs = [8, 7]
        tail = {7: 10, 6: 6, 5: 2}
        col_vecs, col_degs = mod.enum_valid_venn_cols(tuple(fixed_degs), tuple(cells), (5, 6, 7), None)
        r_c21, rhs_c21 = mod.eval_venn_tag(["c21", 1, 2], col_vecs, col_degs, fixed_degs, cells, tail)
        r_c2c1, rhs_c2c1 = mod.eval_venn_tag(["c2c1", 1, 2], col_vecs, col_degs, fixed_degs, cells, tail)
        self.assertEqual((r_c21, rhs_c21), (r_c2c1, rhs_c2c1))
        self.assertEqual(
            mod.eval_venn_tag(["in", 0], col_vecs, col_degs, fixed_degs, cells, tail),
            mod.eval_venn_tag(["s_in", 0], col_vecs, col_degs, fixed_degs, cells, tail),
        )
        self.assertEqual(
            mod.eval_venn_tag(["out", 0], col_vecs, col_degs, fixed_degs, cells, tail),
            mod.eval_venn_tag(["s_out", 0], col_vecs, col_degs, fixed_degs, cells, tail),
        )

    def test_05_adversarial_tamper_low_ov_and_3col_rejected(self) -> None:
        pk = "7:17,5:3"
        rec = copy.deepcopy(self.certs[pk])
        self.assertEqual(rec["stage"], "stage2_2col_empty_pair")
        self.assertIn("ov_certs", rec)
        first_ov = next(iter(rec["ov_certs"].keys()))
        del rec["ov_certs"][first_ov]
        with self.assertRaises(mod.VerificationError):
            mod.verify_profile_record(self.p_by_k[pk], rec)

        rec2 = copy.deepcopy(self.certs[pk])
        cert0 = rec2["ov_certs"][first_ov]
        if "rhs_num" in cert0:
            cert0["rhs_num"] = int(cert0["rhs_num"]) + 100000
        else:
            cert0["kind"] = "invalid_kind"
        with self.assertRaises(mod.VerificationError):
            mod.verify_profile_record(self.p_by_k[pk], rec2)

        with self.assertRaises(mod.VerificationError):
            mod.enum_valid_venn_cols((7, 7, 7), ((7, 3), (1, 4), (2, 4), (4, 3)), (6,), None)

    def test_06_adversarial_tamper_ov7_on_pair_7_10_rejected(self) -> None:
        pk = "10:1,7:10,6:9"
        rec = copy.deepcopy(self.certs[pk])
        self.assertIn("7", rec["ov_certs"])
        cert7 = rec["ov_certs"]["7"]
        if "rhs_num" in cert7:
            cert7["rhs_num"] = int(cert7["rhs_num"]) + 100000
        else:
            cert7["kind"] = "tampered_ov7_kind"
        with self.assertRaises(mod.VerificationError):
            mod.verify_profile_record(self.p_by_k[pk], rec)

        rec_del = copy.deepcopy(self.certs[pk])
        del rec_del["ov_certs"]["7"]
        with self.assertRaises(mod.VerificationError):
            mod.verify_profile_record(self.p_by_k[pk], rec_del)

    def test_07_adversarial_tamper_ov9_rejected(self) -> None:
        pk9 = next(
            pk
            for pk, r in self.certs.items()
            if r.get("stage") == "stage2_2col_empty_pair" and "ov_certs" in r and "9" in r["ov_certs"]
        )
        rec9 = copy.deepcopy(self.certs[pk9])
        cert9 = rec9["ov_certs"]["9"]
        if "rhs_num" in cert9:
            cert9["rhs_num"] = int(cert9["rhs_num"]) + 100000
        else:
            cert9["kind"] = "tampered_ov9_kind"
        with self.assertRaises(mod.VerificationError):
            mod.verify_profile_record(self.p_by_k[pk9], rec9)

    def test_08_adversarial_extra_ov_certs_key_rejected(self) -> None:
        pk = "7:17,5:3"
        rec = copy.deepcopy(self.certs[pk])
        first_ov = next(iter(rec["ov_certs"].keys()))
        rec["ov_certs"]["99"] = copy.deepcopy(rec["ov_certs"][first_ov])
        with self.assertRaises(mod.VerificationError):
            mod.verify_profile_record(self.p_by_k[pk], rec)

    def test_09_hygiene_zero_ascii36_zero_assert_stdlib_only(self) -> None:
        targets = [
            TOOLS_DIR / "zarankiewicz_14x20_w134_mir_mbf_verifier.py",
            Path(__file__).resolve(),
        ]
        stdlib = set(sys.stdlib_module_names)
        allowed = stdlib | {"zarankiewicz_14x20_w134_mir_mbf_verifier"}
        for fp in targets:
            raw = fp.read_bytes()
            self.assertEqual(raw.count(36), 0, f"ASCII-36 found in {fp.name}")
            tree = ast.parse(raw.decode("utf-8"))
            self.assertEqual(sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert)), 0)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertIn(alias.name.split(".")[0], allowed)
                elif isinstance(node, ast.ImportFrom) and node.module:
                    self.assertIn(node.module.split(".")[0], allowed)


if __name__ == "__main__":
    unittest.main()
