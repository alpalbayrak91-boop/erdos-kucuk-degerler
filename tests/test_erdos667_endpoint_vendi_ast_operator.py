"""Unit tests for Erdos #667 Endpoint Clique Extractor & Vendi AST-Operator Portfolio."""

from __future__ import annotations

import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

import erdos667_endpoint_vendi_ast_operator as mod


class TestErdos667EndpointVendiAstOperator(unittest.TestCase):
    def test_endpoint_q_values(self) -> None:
        self.assertEqual(mod.endpoint_q(2), 1)
        self.assertEqual(mod.endpoint_q(3), 2)
        self.assertEqual(mod.endpoint_q(4), 4)
        self.assertEqual(mod.endpoint_q(5), 7)
        with self.assertRaises(ValueError):
            mod.endpoint_q(1)

    def test_exact_local_density_and_complement_degree_bound(self) -> None:
        for p, n in [(2, 6), (3, 9), (4, 10)]:
            q = mod.endpoint_q(p)
            g = mod.Graph.complete_minus_locally_sparse_complement(n, p)
            self.assertTrue(g.is_locally_dense(p, q))
            self.assertLessEqual(g.max_complement_degree(), p - 2)
            clique = mod.greedy_clique_endpoint(g)
            self.assertTrue(g.is_clique(clique))
            self.assertGreaterEqual(len(clique), n // (p - 1))

    def test_complement_star_violates_local_density(self) -> None:
        # Removing K_{1, p-1} from K_p leaves C(p-1, 2) = q - 1 edges.
        for p in (3, 4, 5):
            edges = [
                (u, v)
                for u in range(1, p)
                for v in range(u + 1, p)
            ]
            g = mod.Graph.from_edges(p, edges)
            self.assertFalse(g.is_locally_dense(p, mod.endpoint_q(p)))

    def test_vendi_ast_portfolio_exceeds_threshold_and_clones_collapse(self) -> None:
        vendi = mod.compute_vendi_scores(mod.AST_OPERATOR_VARIANTS)
        self.assertEqual(vendi["count"], 6)
        self.assertGreaterEqual(vendi["vs1"], 3.0)
        self.assertGreaterEqual(vendi["vs2"], 2.5)
        clones = mod.compute_vendi_scores(
            {f"c{i}": mod.AST_OPERATOR_VARIANTS["op_01_incumbent_bitmask_peel"] for i in range(6)}
        )
        self.assertAlmostEqual(clones["vs1"], 1.0, places=5)

    def test_full_benchmark_passes_and_zero_chr36(self) -> None:
        report = mod.run_benchmark()
        self.assertTrue(report["vendi_gate_pass_ge_3_0"])
        self.assertAlmostEqual(report["clone_collapse_vs1"], 1.0, places=5)
        self.assertEqual(len(report["benchmark_cases"]), 4)
        for case in report["benchmark_cases"]:
            self.assertTrue(case["complement_degree_bound_ok"])
            self.assertGreaterEqual(case["min_variant_clique"], case["lean_lower_bound"])
        src_path = REPO_ROOT / "tools" / "erdos667_endpoint_vendi_ast_operator.py"
        self.assertEqual(src_path.read_bytes().count(36), 0)


if __name__ == "__main__":
    unittest.main()
