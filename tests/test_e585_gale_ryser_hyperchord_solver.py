#!/usr/bin/env python3
"""Unit tests for `tools/e585_gale_ryser_hyperchord_solver.py` and its Lean 4 proof."""

from __future__ import annotations

import re
import unittest
from pathlib import Path

from tools.e585_gale_ryser_hyperchord_solver import (
    build_type1_hyperchord_gp,
    check_common_hub_girth5,
    decode_graph6,
    encode_graph6,
    has_4reg_two_hub_gale_ryser,
    is_valid_four_regular_witness,
    two_hub_gale_ryser_realizable,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_FILE = REPO_ROOT / "formal" / "Erdos585TwoHubGaleRyserAndHyperChordSoundness.lean"


class TestErdos585GaleRyserHyperChordSolver(unittest.TestCase):
    def test_k5_and_k5_minus_edge_self_test(self) -> None:
        n1, e1 = decode_graph6("D~{")
        self.assertEqual((n1, len(e1)), (5, 10))
        has1, s1, h1 = has_4reg_two_hub_gale_ryser(n1, e1)
        self.assertTrue(has1)
        self.assertEqual(s1, [0, 1, 2, 3, 4])
        self.assertTrue(is_valid_four_regular_witness(n1, e1, s1, h1))

        n2, e2 = decode_graph6("D~w")
        self.assertEqual((n2, len(e2)), (5, 9))
        has2, s2, h2 = has_4reg_two_hub_gale_ryser(n2, e2)
        self.assertFalse(has2)
        self.assertEqual((s2, h2), ([], []))

    def test_octahedron_c4_obstruction_without_hub_edge(self) -> None:
        edges = [
            (0, 1), (1, 2), (2, 3), (0, 3),
            (0, 4), (1, 4), (2, 4), (3, 4),
            (0, 5), (1, 5), (2, 5), (3, 5),
        ]
        has4, sv, he = has_4reg_two_hub_gale_ryser(6, edges)
        self.assertTrue(has4)
        self.assertEqual(sv, [0, 1, 2, 3, 4, 5])
        self.assertTrue(is_valid_four_regular_witness(6, edges, sv, he))

    def test_live_witnesses_and_codec_roundtrip(self) -> None:
        exact_samples = [
            (12, 36, "KsP@OkWHN~~~"),
            (13, 39, "L?GX?dH`f_^~~~"),
            (15, 48, "N_?OY_GCLoSYXG~}~~w"),
            (16, 53, "O?c__\\S`aC[OIA?g~~~z~"),
        ]
        for exp_n, exp_m, g6 in exact_samples:
            n, es = decode_graph6(g6)
            self.assertEqual((n, len(es)), (exp_n, exp_m))
            self.assertEqual(encode_graph6(n, es), g6)
            has4, _, _ = has_4reg_two_hub_gale_ryser(n, es)
            self.assertFalse(has4, msg=f"Unexpected 4-regular subgraph on n={n}")

        for exp_n, exp_m, g6 in [
            (25, 94, "Xh?KI?PA?_o@e?Q?C_?AO@P?Q?@C_?@GA?o?OA???F~~~~~~~~|"),
            (37, 154, "d?AA@?OA?G?O_OOGCA?_OA@BG?BG?@c??X??BG??K_??X???X???K_??BG???X???@c???BG?C?B??A?@_??_?W??c?A??F~~~~~~~~~~~??@~~{"),
        ]:
            n, es = decode_graph6(g6)
            self.assertEqual((n, len(es)), (exp_n, exp_m))
            self.assertEqual(encode_graph6(n, es), g6)
            deg = [0] * n
            for u, v in es:
                deg[u] += 1
                deg[v] += 1
            top2 = sorted(range(n), key=lambda v: -deg[v])[:2]
            self.assertIsNone(check_common_hub_girth5(n, es, top2[0], top2[1]))

    def test_heterogeneous_two_hub_gale_ryser_equivalence(self) -> None:
        for k in (3, 4):
            for n2 in range(5):
                for a1 in range(5):
                    for a2 in range(5):
                        for a12 in range(9):
                            res = two_hub_gale_ryser_realizable(n2, a1, a2, a12, k)
                            brute = any(
                                s1 + s2 == a12 and n2 + a1 + s1 == k and n2 + a2 + s2 == k
                                for s1 in range(a12 + 1)
                                for s2 in range(a12 + 1)
                            )
                            self.assertEqual(res is not None, brute)

    def test_type1_hyperchord_edge_identity(self) -> None:
        n, es = build_type1_hyperchord_gp(
            m=7,
            k=2,
            blocks_a3=[(0, 3, 8), (1, 4, 10)],
            blocks_a2=[(2, 12)],
        )
        self.assertEqual(n, 2 + 1 + 14 + 3)
        self.assertEqual(len(es), 6 * 2 + 5 * 1 + 2 * 14 + 2 + 21)

    def test_lean_proof_integrity(self) -> None:
        self.assertTrue(LEAN_FILE.exists(), msg=f"Missing {LEAN_FILE}")
        content = LEAN_FILE.read_text(encoding="utf-8")
        stripped = re.sub(r"/-.*?-/", "", content, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        self.assertNotIn("sorry", stripped)
        self.assertNotIn("axiom ", stripped)
        self.assertNotIn("decide", stripped)
        for thm in (
            "theorem common_triangle_gives_four_reg_k5",
            "theorem common_c4_gives_four_reg_octahedron",
            "theorem no_four_reg_implies_common_hub_girth_five",
            "theorem two_hub_gale_ryser_iff",
            "theorem slack_pruning_soundness",
            "theorem degree_tightening_soundness",
            "theorem type1_hyperchord_edge_identity",
        ):
            self.assertIn(thm, content)


if __name__ == "__main__":
    unittest.main()
