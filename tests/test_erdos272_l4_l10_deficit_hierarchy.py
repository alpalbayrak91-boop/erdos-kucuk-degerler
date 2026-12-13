# SPDX-License-Identifier: MIT
"""Unit tests for Erdos Problem 272 L4..L10 Deficit Hierarchy consolidation."""
from __future__ import annotations

import ast
import hashlib
import json
from math import comb
import pathlib
import re
import sys
import unittest

THIS_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import erdos272_l4_l10_deficit_hierarchy_verifier as ver

DATA_JSON = REPO_ROOT / "data" / "lean_derleme_63669_l9_l10_five_avoiders_katman.json"
README_MD = REPO_ROOT / "formal" / "erdos272" / "README.md"
L9_FORMAL = REPO_ROOT / "formal" / "Erdos272L9FiveAvoidersSharpnessAllNGe25.lean"
L9_SYNCED = REPO_ROOT / "formal" / "erdos272" / "Erdos272L9FiveAvoidersSharpnessAllNGe25.lean"
L10_FORMAL = REPO_ROOT / "formal" / "Erdos272L10FiveAvoidersSharpnessAll17LeNLe24.lean"
L10_SYNCED = REPO_ROOT / "formal" / "erdos272" / "Erdos272L10FiveAvoidersSharpnessAll17LeNLe24.lean"
PURE_INIT_LEAN = REPO_ROOT / "formal" / "Erdos272L4ToL10DeficitHierarchySoundness.lean"
VERIFIER_PY = REPO_ROOT / "tools" / "erdos272_l4_l10_deficit_hierarchy_verifier.py"

FORBIDDEN_CHARS = tuple(chr(code) for code in (36, 8378, 8364, 163))


def _strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"(?s)/-.*?-/(?!/)", "", text)
    return "\n".join(ln.split("--", 1)[0] for ln in no_block.splitlines())


class TestErdos272L4ToL10DeficitHierarchy(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report = ver.run_full_hierarchy_verification(max_exhaustive_n=7)
        cls.manifest_raw = DATA_JSON.read_text(encoding="utf-8")
        cls.manifest = json.loads(cls.manifest_raw)
        cls.readme_text = README_MD.read_text(encoding="utf-8")

    def test_zero_assert_and_zero_byte36_hygiene_on_python_modules(self) -> None:
        for py_path in (VERIFIER_PY, pathlib.Path(__file__).resolve()):
            audit = ver.self_audit_source(py_path)
            self.assertEqual(audit["byte36_count"], 0)
            self.assertEqual(audit["ast_assert_count"], 0)
            txt = py_path.read_text(encoding="utf-8")
            for ch in FORBIDDEN_CHARS:
                self.assertNotIn(ch, txt)
            self.assertEqual(len(ast.parse(txt).body) > 0, True)

    def test_complete_mc_deficit_hierarchy_c1_to_5_n5_to_28(self) -> None:
        m_mat = self.report["hierarchy"]["m_matrix_5_to_28"]
        d_mat = self.report["hierarchy"]["deficit_matrix_5_to_28"]

        self.assertEqual(d_mat[1], [1] * 24)
        self.assertEqual(d_mat[2], [1] * 24)
        self.assertEqual(d_mat[3], [4, 3, 2, 2] + [1] * 20)
        self.assertEqual(d_mat[4], [10, 6, 4, 4] + [3] * 8 + [2] * 12)
        self.assertEqual(d_mat[5], [10, 15, 8, 6, 4, 4, 4, 4] + [3] * 12 + [2] * 4)

        expected_m4 = [
            0, 9, 17, 24, 33, 42, 52, 63, 75, 88, 102, 117,
            134, 151, 169, 188, 208, 229, 251, 274, 298, 323, 349, 376,
        ]
        expected_m5 = [
            0, 0, 13, 22, 32, 41, 51, 62, 75, 88, 102, 117,
            133, 150, 168, 187, 207, 228, 250, 273, 298, 323, 349, 376,
        ]
        self.assertEqual(m_mat[4], expected_m4)
        self.assertEqual(m_mat[5], expected_m5)
        self.assertEqual(
            self.report["hierarchy"]["c5_deficit_6_to_26"],
            [15, 8, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2],
        )
        # L10 transition plateau (17 <= N <= 24) and L9 phase jump (24 -> 25)
        self.assertEqual(m_mat[5][12:20], [comb(n, 2) - 3 for n in range(17, 25)])
        self.assertEqual(m_mat[5][19], 273)
        self.assertEqual(m_mat[5][20], 298)
        self.assertEqual(m_mat[5][20] - m_mat[5][19], 25)
        self.assertEqual(self.report["hierarchy"]["l9_n33_card"], 526)

    def test_milestone_witnesses_l4_l6_l7_l9_and_small_n_exact(self) -> None:
        seeds = self.report["hierarchy"]["seed_certificates"]
        self.assertEqual(seeds["c1_N3"]["card"], 2)
        self.assertEqual(seeds["c2_N5"]["card"], 9)
        self.assertEqual(seeds["c3_N9"]["card"], 35)
        self.assertEqual(seeds["c4_N9"]["card"], 33)
        self.assertEqual(seeds["c4_N17"]["card"], 134)
        self.assertEqual(seeds["c4_N17"]["split_XYZ"], (12, 111, 11))
        self.assertEqual(seeds["c4_N17"]["pairs_checked"], comb(134, 2))
        self.assertEqual(seeds["c5_N13"]["card"], 75)
        self.assertEqual(seeds["c5_N13"]["split_XYZ"], (7, 43, 25))
        self.assertEqual(seeds["c5_N25"]["card"], 298)
        self.assertEqual(seeds["c5_N25"]["split_XYZ"], (19, 251, 28))
        self.assertEqual(seeds["c5_N25"]["pairs_checked"], comb(298, 2))

        l10_obs = self.report["l10_totient_and_wide4"]
        self.assertEqual(l10_obs["totient_exceptions_2_to_23"], [(2, 2), (4, 4), (6, 6)])
        for n_val in range(17, 25):
            self.assertEqual(l10_obs["wide4_le1_good_hits_17_to_25"][n_val], 0)
        self.assertEqual(l10_obs["wide4_le1_good_hits_17_to_25"][25], 8)

        small = self.report["small_n_exhaustive"]
        self.assertEqual(small[5], {1: 9, 2: 9, 3: 6, 4: 0, 5: 0})
        self.assertEqual(small[6], {1: 14, 2: 14, 3: 12, 4: 9, 5: 0})
        self.assertEqual(small[7], {1: 20, 2: 20, 3: 19, 4: 17, 5: 13})

    def test_synced_l9_l10_and_pure_init_lean_hygiene(self) -> None:
        for ch in FORBIDDEN_CHARS:
            self.assertNotIn(ch, self.manifest_raw)
            self.assertNotIn(ch, self.readme_text)

        for a_path, b_path, key in (
            (L9_FORMAL, L9_SYNCED, "layer_l9"),
            (L10_FORMAL, L10_SYNCED, "layer_l10"),
        ):
            ba = a_path.read_bytes()
            bb = b_path.read_bytes()
            self.assertEqual(ba, bb)
            sha = hashlib.sha256(ba).hexdigest()
            self.assertEqual(sha, self.manifest[key]["source_sha256"])
            self.assertIn(sha, self.readme_text)
            self.assertIn(a_path.name, self.readme_text)
            txt = ba.decode("utf-8")
            self.assertTrue(txt.splitlines()[0].startswith("import "))
            for ch in FORBIDDEN_CHARS:
                self.assertNotIn(ch, txt)
            code = _strip_lean_comments(txt)
            self.assertNotIn("sorry", code.lower())
            self.assertNotIn("native_decide", code)
            self.assertNotRegex(code, r"(?m)^\s*axiom\b")

        pure_bytes = PURE_INIT_LEAN.read_bytes()
        pure_sha = hashlib.sha256(pure_bytes).hexdigest()
        self.assertEqual(pure_sha, self.manifest["unified_pure_init_l4_to_l10"]["source_sha256"])
        pure_txt = pure_bytes.decode("utf-8")
        for ch in FORBIDDEN_CHARS:
            self.assertNotIn(ch, pure_txt)
        pure_code = _strip_lean_comments(pure_txt)
        self.assertNotIn("import ", pure_code)
        self.assertNotIn("sorry", pure_code.lower())
        self.assertNotIn("admit", pure_code.lower())
        self.assertNotIn("native_decide", pure_code)
        self.assertNotIn("#print", pure_code)
        self.assertNotRegex(pure_code, r"(?m)^\s*axiom\b")
        thms = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_]+)", pure_code)
        self.assertEqual(len(thms), 24)


if __name__ == "__main__":
    unittest.main()
