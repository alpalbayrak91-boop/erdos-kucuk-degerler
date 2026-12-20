#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""CI regression suite for the 15-assert repair and Erdos #614 (k=4) / OpenAlex sync.

Verifies:
1. Zero bare ast.Assert statements and zero forbidden currency characters across
   k4_erdos614_k4/verify_erdos614_k4.py, gundem/is_gundem_08_keremp309_20261210.py,
   and this test module itself.
2. Clean python3 -O execution and fail-closed negative rejection under python3 -O
   when invalid edges, forbidden 6-subsets, duplicate methods, or sub-30x ratios
   are injected.
3. Exact mathematical outputs for F_4 (32,768 -> 12,068 -> 445 -> 5 classes +
   Tang-Ma degree-2 endpoint equivalence), zero-dependency branch-and-bound on
   n=1..10 (--fast) plus n=11 exact witness & UNSAT slice, H_6..H_15 witnesses,
   and ERSS (1996) / Pikhurko-Thomason (2002) split-graph gap table.
4. Synchronized README, OpenAlex report, and Pure-Init Lean 4 hygiene (including
   100% #print axioms theorem coverage).
"""

from __future__ import annotations

import ast
import copy
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest


REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from gundem import is_gundem_08_keremp309_20261210 as oa_mod
from k4_erdos614_k4 import verify_erdos614_k4 as erdos_mod

ERDOS_PY = REPO_ROOT / "k4_erdos614_k4" / "verify_erdos614_k4.py"
ERDOS_README = REPO_ROOT / "k4_erdos614_k4" / "README.md"
ERDOS_LEAN_TURAN = REPO_ROOT / "k4_erdos614_k4" / "Erdos614K4TuransReduction.lean"
ERDOS_LEAN_DC = REPO_ROOT / "k4_erdos614_k4" / "Erdos614K4N12_14DoubleCounting20261219.lean"
OPENALEX_PY = REPO_ROOT / "gundem" / "is_gundem_08_keremp309_20261210.py"
OPENALEX_MD = REPO_ROOT / "gundem" / "is_gundem_08_keremp309_20261210.md"


def strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--.*", "", no_block)


class TestErdos614K4AndOpenAlexAssertRepair(unittest.TestCase):
    def test_01_ast_zero_assert_and_hygiene_all_targets(self) -> None:
        checked_files = (
            ERDOS_PY,
            OPENALEX_PY,
            Path(__file__).resolve(),
        )
        for path in checked_files:
            self.assertTrue(path.is_file(), f"Missing target file: {path}")
            raw = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw, f"Forbidden currency char in {path.name}")
            self.assertNotIn("/" + "home" + "/", raw, f"Host path leak in {path.name}")
            tree = ast.parse(raw, filename=str(path))
            assert_lines = [
                node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)
            ]
            self.assertEqual(
                assert_lines,
                [],
                f"Bare assert nodes remained in {path.name} at lines {assert_lines}",
            )

    def test_02_python_optimize_mode_execution_and_fail_closed_negatives(self) -> None:
        proc_erdos = subprocess.run(
            [sys.executable, "-O", str(ERDOS_PY), "--fast"],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(proc_erdos.returncode, 0, proc_erdos.stderr)
        data_erdos = json.loads(proc_erdos.stdout)
        self.assertTrue(data_erdos["hygiene"]["optimize_flag_active"])
        self.assertEqual(data_erdos["hygiene"]["bare_assert_count"], 0)
        self.assertTrue(data_erdos["all_checks_passed"])
        self.assertEqual(
            data_erdos["g_exact_1_to_11"],
            [0, 1, 3, 6, 10, 11, 12, 13, 15, 17, 18],
        )
        self.assertEqual(
            data_erdos["f_exact_1_to_11"],
            [0, 0, 0, 0, 0, 4, 9, 15, 21, 28, 37],
        )

        proc_oa = subprocess.run(
            [sys.executable, "-O", str(OPENALEX_PY)],
            capture_output=True,
            text=True,
            timeout=15,
            check=False,
        )
        self.assertEqual(proc_oa.returncode, 0, proc_oa.stderr)
        data_oa = json.loads(proc_oa.stdout)
        self.assertTrue(data_oa["hygiene"]["optimize_flag_active"])
        self.assertEqual(data_oa["hygiene"]["bare_assert_count"], 0)
        self.assertEqual(len(data_oa["verified_pairs"]), 5)

        # Negative test under python3 -O: corrupted 2K_3 graph on n=6 must still fail!
        neg_erdos_code = (
            "import sys\n"
            f"sys.path.insert(0, {str(REPO_ROOT)!r})\n"
            "from k4_erdos614_k4 import verify_erdos614_k4 as m\n"
            "bad_2k3 = [(0,1),(1,2),(0,2),(3,4),(4,5),(3,5)]\n"
            "try:\n"
            "    m.verify_witness(6, bad_2k3, expected_edges=6)\n"
            "except ValueError:\n"
            "    sys.exit(0)\n"
            "sys.exit(1)\n"
        )
        neg_e = subprocess.run(
            [sys.executable, "-O", "-c", neg_erdos_code],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        self.assertEqual(neg_e.returncode, 0, f"Failed to reject 2K_3 under -O: {neg_e.stderr}")

        # Negative test under python3 -O: sub-30x ratio in OpenAlex verifier must still fail!
        neg_oa_code = (
            "import copy, sys\n"
            f"sys.path.insert(0, {str(REPO_ROOT)!r})\n"
            "from gundem import is_gundem_08_keremp309_20261210 as m\n"
            "bad = copy.deepcopy(m.PAIRS)\n"
            "bad[2]['count_b_20261220'] = 1000\n"
            "try:\n"
            "    m.verify_pairs(bad)\n"
            "except ValueError:\n"
            "    sys.exit(0)\n"
            "sys.exit(1)\n"
        )
        neg_o = subprocess.run(
            [sys.executable, "-O", "-c", neg_oa_code],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        self.assertEqual(neg_o.returncode, 0, f"Failed to reject ratio<30 under -O: {neg_o.stderr}")

    def test_03_f4_witnesses_erss_and_openalex_provenance(self) -> None:
        f4, minimal_masks = erdos_mod.verify_f4_classification()
        self.assertEqual(f4["min_deg_ge_2_count"], 12068)
        self.assertEqual(f4["edge_minimal_count"], 445)
        self.assertEqual(f4["isomorphism_class_count"], 5)
        self.assertEqual(f4["tang_ma_deg2_endpoint_equivalence_verified"], 12068)

        total_subsets = 0
        for n in range(6, 16):
            res = erdos_mod.verify_witness(
                n, erdos_mod.WITNESSES[n], minimal_masks=minimal_masks
            )
            self.assertEqual(res["status"], "PASS")
            total_subsets += res["checked_6_subsets"]
        self.assertEqual(total_subsets, 11440)

        erss = erdos_mod.verify_erss_and_double_counting()
        self.assertEqual(erss["erss_gap_F0_minus_f"], [0, 0, 0, 1, 2, 2, 3, 4, 5])
        self.assertEqual(
            erss["double_counting_tightened_bounds"]["g13_ub_from_g12_20"],
            23,
        )

        rows = oa_mod.verify_pairs()
        self.assertEqual(
            rows[0]["top_doi_b"],
            "https://doi.org/10.5194/hess-27-1865-2023",
        )
        self.assertEqual(rows[3]["source_type_b"], "unrefereed_zenodo_preprint")
        self.assertEqual(
            rows[4]["top_doi_b"],
            "https://doi.org/10.1007/s00236-016-0278-x",
        )

        bad_dup = copy.deepcopy(oa_mod.PAIRS)
        bad_dup[0]["method"] = "Optimal Transport"
        with self.assertRaises(ValueError):
            oa_mod.verify_pairs(bad_dup)

    def test_04_readme_markdown_and_lean4_synchronization(self) -> None:
        for doc_path in (ERDOS_README, OPENALEX_MD):
            self.assertTrue(doc_path.is_file(), f"Missing markdown: {doc_path}")
            txt = doc_path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"Forbidden currency char in {doc_path.name}")
            self.assertNotIn("/" + "home" + "/", txt, f"Host path leak in {doc_path.name}")

        readme_txt = ERDOS_README.read_text(encoding="utf-8")
        for token in (
            "Quanyu Tang and Jie Ma",
            "Erdos, Reid, Schelp, and Staton",
            "Pikhurko and Thomason",
            "A400809",
            "A400627",
            "A400628",
            "python3 -O",
        ):
            self.assertIn(token, readme_txt, f"Missing synchronized token {token!r} in README")

        oa_txt = OPENALEX_MD.read_text(encoding="utf-8")
        for token in (
            "10.5194/hess-27-1865-2023",
            "unrefereed July 2026 Zenodo preprint",
            "10.1007/s00236-016-0278-x",
            "10.1126/science.aac7341",
        ):
            self.assertIn(token, oa_txt, f"Missing corrected provenance {token!r} in OpenAlex MD")

        for lean_path, forbid_decide in (
            (ERDOS_LEAN_TURAN, False),
            (ERDOS_LEAN_DC, True),
        ):
            self.assertTrue(lean_path.is_file(), f"Missing Lean 4 file: {lean_path}")
            raw_lean = lean_path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw_lean, f"Forbidden currency char in {lean_path.name}")
            code = strip_lean_comments(raw_lean)
            self.assertIsNone(re.search(r"\bsorry\b", code), f"sorry in {lean_path.name}")
            self.assertIsNone(re.search(r"\badmit\b", code), f"admit in {lean_path.name}")
            self.assertIsNone(
                re.search(r"\bnative_decide\b", code),
                f"native_decide in {lean_path.name}",
            )
            thms = set(re.findall(r"\btheorem\s+([A-Za-z0-9_']+)", code))
            printed = set(re.findall(r"#print\s+axioms\s+([A-Za-z0-9_']+)", code))
            self.assertEqual(
                thms,
                printed,
                f"#print axioms mismatch in {lean_path.name}: {thms ^ printed}",
            )
            if forbid_decide:
                self.assertIsNone(
                    re.search(r"\bdecide\b", code),
                    f"Unexpected decide in decide-free module {lean_path.name}",
                )


if __name__ == "__main__":
    unittest.main()
