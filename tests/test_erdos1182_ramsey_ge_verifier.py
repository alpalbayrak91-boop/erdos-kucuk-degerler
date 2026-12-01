import unittest
from pathlib import Path

from tools.erdos1182_ramsey_ge_verifier import (
    build_bipartite_counterexample,
    complement_graph,
    connected_component_sizes,
    has_triangle,
    verify_ramsey_ge_witness,
)


class TestErdos1182RamseyGeVerifier(unittest.TestCase):
    def test_bipartite_witness_n1_to_n12(self) -> None:
        for n in range(1, 13):
            tri_free, max_lt_n, comps = verify_ramsey_ge_witness(n)
            self.assertTrue(tri_free, f"K3 found at n={n}")
            self.assertTrue(max_lt_n, f"Component >= n found at n={n}: {comps}")
            if n == 1:
                self.assertEqual(comps, [])
            else:
                self.assertEqual(comps, [n - 1, n - 1])

    def test_smaller_m_also_valid(self) -> None:
        for n in range(2, 8):
            for m in range(0, 2 * n - 1):
                c = build_bipartite_counterexample(n, m=m)
                self.assertFalse(has_triangle(c))
                comps = connected_component_sizes(complement_graph(c))
                self.assertTrue(all(sz < n for sz in comps))

    def test_invalid_inputs(self) -> None:
        with self.assertRaises(ValueError):
            build_bipartite_counterexample(0)
        with self.assertRaises(ValueError):
            build_bipartite_counterexample(4, m=7)

    def test_lean_artifact_hygiene(self) -> None:
        lean_path = Path(__file__).resolve().parents[1] / "formal" / "Erdos1182RamseyGe.lean"
        self.assertTrue(lean_path.exists())
        text = lean_path.read_text(encoding="utf-8")
        self.assertIn("theorem erdos_1182.variants.ramsey_ge", text)
        self.assertNotIn("sorry", text)
        self.assertNotIn("axiom ", text)
        self.assertNotIn(chr(36), text)


if __name__ == "__main__":
    unittest.main()
