#!/usr/bin/env python3
"""Unit tests for Erdos #609 K_17 LRAT-in-Lean 4 certification pipeline (STRAT-A0ACD06CFF)."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from erdos609_k17_lrat_to_lean import (  # noqa: E402
    build_k17_deg16_reduced_cnf,
    drat_to_trimmed_lrat,
    parse_dimacs_cnf,
    sha256_file,
    verify_pure_rup_lrat_text,
)


class TestErdos609K17LratToLean(unittest.TestCase):
    def test_k17_deg16_reduced_cnf_structure(self) -> None:
        nv, cls = build_k17_deg16_reduced_cnf()
        self.assertEqual(nv, 124)
        self.assertEqual(len(cls), 518)

    def test_stored_k17_deg16_core_lrat_verifies_independently(self) -> None:
        res_dir = REPO_ROOT / "results" / "erdos609_k17_lrat"
        cnf_p = res_dir / "k17_deg16_core.cnf"
        lrat_p = res_dir / "k17_deg16_core.lrat"
        self.assertTrue(cnf_p.exists())
        self.assertTrue(lrat_p.exists())
        rep = verify_pure_rup_lrat_text(
            cnf_p.read_text(encoding="ascii"),
            lrat_p.read_text(encoding="ascii"),
        )
        self.assertTrue(rep["verified"])
        self.assertEqual(rep["nvars"], 124)
        self.assertEqual(rep["orig_clauses"], 128)
        self.assertEqual(rep["rup_steps"], 66)
        self.assertEqual(rep["rat_steps"], 0)
        self.assertEqual(
            rep["cnf_sha256"],
            "4daa80aeb31b1a06b02ca3ff31955bc6b044b782d040c77c3a518ead46d6cc9a",
        )
        self.assertEqual(
            rep["lrat_sha256"],
            "4c80733ec837300ed52d3cacdb3ff3ef6bc0e76fe18e1fa2e4c51ddfefee99bf",
        )

    def test_core_clauses_are_exact_subset_of_full_k17_deg16_cnf(self) -> None:
        _, full_cls = build_k17_deg16_reduced_cnf()
        full_set = {tuple(c) for c in full_cls}
        cnf_p = REPO_ROOT / "results" / "erdos609_k17_lrat" / "k17_deg16_core.cnf"
        _, core_cls = parse_dimacs_cnf(cnf_p.read_text(encoding="ascii"))
        self.assertEqual(len(core_cls), 128)
        for c in core_cls:
            self.assertIn(tuple(c), full_set)

    def test_drat_to_trimmed_lrat_mini_refutation(self) -> None:
        orig = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        drat = ["2 0", "d 1 2 0", "0"]
        core_orig, steps = drat_to_trimmed_lrat(orig, drat)
        self.assertEqual(core_orig, [1, 2, 3, 4])
        self.assertEqual(len(steps), 2)
        cnf_txt = "p cnf 2 4\n" + "\n".join(" ".join(map(str, c)) + " 0" for c in orig) + "\n"
        lrat_txt = "\n".join(
            (f"{sid} {' '.join(map(str, cl))} 0 {' '.join(map(str, hs))} 0" if cl else f"{sid} 0 {' '.join(map(str, hs))} 0")
            for sid, cl, hs in steps
        ) + "\n"
        rep = verify_pure_rup_lrat_text(cnf_txt, lrat_txt)
        self.assertTrue(rep["verified"])
        self.assertEqual(rep["rat_steps"], 0)

    def test_lean_cert_and_manifest_sha256_match(self) -> None:
        lean_p = REPO_ROOT / "formal" / "Erdos609K17LratCert.lean"
        man_p = REPO_ROOT / "results" / "erdos609_k17_lrat" / "erdos609_k17_lrat_manifest.json"
        self.assertTrue(lean_p.exists())
        self.assertTrue(man_p.exists())
        lean_txt = lean_p.read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_txt)
        self.assertIn("Std.Tactic.BVDecide.LRAT.check_sound", lean_txt)
        self.assertIn("theorem erdos609_k17_deg16_core_unsat", lean_txt)
        man = json.loads(man_p.read_text(encoding="utf-8"))
        self.assertEqual(sha256_file(lean_p), man["lean_certificate"]["sha256"])


if __name__ == "__main__":
    unittest.main()
