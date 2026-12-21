"""Regression and adversarial tamper tests for zarankiewicz_14x20_w134_mir_mbf_verifier.py.

Covers the ov_certs (stage2_2col_empty_pair without pair_certs), c2c1 / s_in / s_out tag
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

    def test_census_partition_and_witnesses(self) -> None:
        self.assertEqual(len(self.profs), 1857)
        self.assertEqual(len(self.certs), 1769)
        self.assertEqual(len(self.open_profiles), 88)
        self.assertTrue(set(self.certs.keys()).isdisjoint(set(self.open_profiles)))
        self.assertEqual(set(self.certs.keys()) | set(self.open_profiles), set(self.p_by_k.keys()))
        sub_info = mod.verify_subbounds_and_witnesses(self.data["witnesses"])
        self.assertEqual(sub_info["global_sin_lb"], 1152)

    def test_stage2_ov_certs_regression_all_96(self) -> None:
        ov_keys = [
            pk
            for pk, rec in self.certs.items()
            if rec.get("stage") == "stage2_2col_empty_pair" and "ov_certs" in rec
        ]
        self.assertEqual(len(ov_keys), 96)
        for pk in ov_keys:
            stage = mod.verify_profile_record(self.p_by_k[pk], self.certs[pk])
            self.assertEqual(stage, "stage2_2col_empty_pair")

    def test_stage3_3col_and_mbf_records(self) -> None:
        s3_keys = [
            pk
            for pk, rec in self.certs.items()
            if rec.get("stage") in ("stage3_3col_empty", "stage3_3col_venn_plus_mbf")
        ]
        self.assertEqual(len(s3_keys), 7)
        for pk in s3_keys:
            stage = mod.verify_profile_record(self.p_by_k[pk], self.certs[pk])
            self.assertIn(stage, ("stage3_3col_empty", "stage3_3col_venn_plus_mbf"))

    def test_c2c1_s_in_s_out_tag_aliases(self) -> None:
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

    def test_adversarial_tamper_rejected(self) -> None:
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

    def test_hygiene_zero_ascii36_zero_assert_stdlib_only(self) -> None:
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
