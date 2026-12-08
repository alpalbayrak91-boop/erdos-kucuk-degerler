#!/usr/bin/env python3
'''Unit tests for tools/erdos609_k17_open5_cnc_lrat_20261208.py (zero chr(36), 0.0000 USD).'''

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

TESTS_DIR = Path(__file__).resolve().parent
PROJECTS_ROOT = TESTS_DIR.parent
TOOLS_DIR = PROJECTS_ROOT / 'tools'
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from erdos609_k17_c357_4color_solver import (  # noqa: E402
    enumerate_k17_vertex0_profiles,
    verify_pure_rup_lrat,
)
from erdos609_k17_open5_cnc_lrat_20261208 import (  # noqa: E402
    CLOSED_DELTA456_8,
    DEFAULT_OUT_DIR,
    LEAN_OPEN5_PATH,
    NL,
    OPEN_5_PROFILES,
    audit_zero_chr36,
    enumerate_canonical_g0_d6_roots,
    load_and_audit_manifest,
    stitch_cube_tree_to_monolithic_lrat,
    verify_cube_tree_tautology,
)


class TestErdos609K17Open5CncLrat20261208(unittest.TestCase):
    def test_exact_open5_after_59_census(self) -> None:
        cats = enumerate_k17_vertex0_profiles()
        self.assertEqual(len(cats['all']), 64)
        self.assertEqual(len(cats['eliminated_ge7']), 51)
        rem = [tuple(p) for p in cats['frontier_le6'] if tuple(p) not in CLOSED_DELTA456_8]
        self.assertEqual(tuple(rem), OPEN_5_PROFILES)
        for p in OPEN_5_PROFILES:
            self.assertEqual(sum(p), 16)
            self.assertIn(p[0], (5, 6))
            self.assertGreaterEqual(p[3], 2)

    def test_canonical_g0_d6_roots_census(self) -> None:
        res = enumerate_canonical_g0_d6_roots(cache_dir=DEFAULT_OUT_DIR)
        self.assertGreater(int(res['canonical_rooted_g0_orbits']), 0)
        self.assertEqual(
            int(res['canonical_rooted_g0_orbits']),
            int(res['orbits_le36']) + int(res['orbits_ge37']),
        )

    def test_cnc_binary_tree_pure_rup_lrat_stitcher(self) -> None:
        base_cls = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        tree = ('SPLIT', [], 1, ('LEAF', [1]), ('LEAF', [-1]))
        self.assertEqual(verify_cube_tree_tautology(tree), 2)
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            l_pos = td_p / 'pos.lrat'
            l_pos.write_text('6 0 5 2 4 0' + NL, encoding='ascii')
            l_neg = td_p / 'neg.lrat'
            l_neg.write_text('6 0 5 1 3 0' + NL, encoding='ascii')
            out_lrat = td_p / 'stitched.lrat'
            st = stitch_cube_tree_to_monolithic_lrat(
                2,
                base_cls,
                tree,
                {(1,): l_pos, (-1,): l_neg},
                out_lrat,
            )
            self.assertEqual(st['rat_steps'], 0)
            chk = verify_pure_rup_lrat(2, base_cls, out_lrat.read_text(encoding='ascii').splitlines())
            self.assertEqual(chk['verified'], 1)
            self.assertEqual(chk['rat_steps'], 0)

    def test_manifest_and_lrat_audit(self) -> None:
        rep = load_and_audit_manifest(DEFAULT_OUT_DIR)
        self.assertEqual(rep['prior_closed_profiles'], 59)
        self.assertEqual(rep['total_k17_profiles'], 64)
        self.assertEqual(rep['lemma_delta5_max36']['rat_steps'], 0)
        self.assertEqual(rep['lemma_k5_2color_c3c5']['rat_steps'], 0)
        self.assertEqual(len(rep['open5_profiles']), 5)
        for rec in rep['open5_profiles']:
            self.assertIn(rec['status'], ('UNSAT_LRAT_VERIFIED', 'SAT', 'OPEN_BUDGET_CAP'))
            if rec['status'] != 'SAT':
                self.assertEqual(rec['rat_steps'], 0)

    def test_zero_chr36_compliance(self) -> None:
        tool_p = TOOLS_DIR / 'erdos609_k17_open5_cnc_lrat_20261208.py'
        test_p = Path(__file__).resolve()
        manifest_p = DEFAULT_OUT_DIR / 'open5_cnc_manifest_20261208.json'
        res = audit_zero_chr36([tool_p, test_p, LEAN_OPEN5_PATH, manifest_p])
        self.assertTrue(all(v == 0 for v in res.values()))


if __name__ == '__main__':
    unittest.main()
