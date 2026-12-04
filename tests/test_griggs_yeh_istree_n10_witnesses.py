"""Unit tests for Mathlib SimpleGraph.IsTree Griggs-Yeh & n=10 hidden obstruction witnesses."""

from __future__ import annotations

import json
import pathlib
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
WITNESS_PATH = REPO_ROOT / "data" / "griggs_yeh_istree_n10_verified_witnesses.json"
LEAN_PATH = REPO_ROOT / "formal" / "GriggsYehIsTreeLambdaUpperBoundAndN10.lean"


def is_valid_l21(adj: list[list[int]], colors: list[int], span: int) -> bool:
    n = len(adj)
    if len(colors) != n:
        return False
    for u in range(n):
        if not (0 <= colors[u] <= span):
            return False
        for v in adj[u]:
            if abs(colors[u] - colors[v]) < 2:
                return False
        nbs = [colors[v] for v in adj[u]]
        if len(nbs) != len(set(nbs)):
            return False
    return True


class TestGriggsYehIsTreeN10Witnesses(unittest.TestCase):
    def test_witness_json_and_t10_coloring(self) -> None:
        data = json.loads(WITNESS_PATH.read_text(encoding="utf-8"))
        t10 = data["t10_witness"]
        adj = t10["adj"]
        self.assertEqual(len(adj), 10)
        self.assertEqual(sum(len(nb) for nb in adj) // 2, 9)
        self.assertEqual(max(len(nb) for nb in adj), 3)
        self.assertTrue(
            is_valid_l21(adj, t10["lean_simulated_span5_coloring"], t10["exact_l21_span"])
        )
        # Verify hiddenness: no adjacent majors and no vertex with 3 major neighbors
        majors = set(t10["majors"])
        for u, nbs in enumerate(adj):
            if u in majors:
                self.assertTrue(all(v not in majors for v in nbs))
            self.assertLess(sum(1 for v in nbs if v in majors), 3)

    def test_lean_file_clean_and_contains_theorems(self) -> None:
        src = LEAN_PATH.read_text(encoding="utf-8")
        self.assertNotIn("sorry", src)
        self.assertNotIn("native_decide", src)
        for name in [
            "theorem griggs_yeh_isTree_upper_bound",
            "theorem griggs_yeh_isTree_lower_bound",
            "theorem griggs_yeh_tree_dichotomy",
            "theorem general_D_hidden_obstruction_forces_type2",
            "theorem T10_isTree",
            "theorem T10_delta_eq_three",
            "theorem n10_hidden_obstruction_no_span4",
            "theorem t10SimColoring_valid",
            "theorem T10_l21Span_eq_five",
            "theorem T10_avoids_local_obstructions",
        ]:
            self.assertIn(name, src)


if __name__ == "__main__":
    unittest.main()
