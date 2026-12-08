"""Unit tests for Erdos #1032 extended backtrack mechanism and n=15..16 (delta >= 4) witnesses."""

import ast
import pathlib
import re
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools import erdos1032_backtrack_n15_n16_delta4 as mod


class TestErdos1032BacktrackN15N16Delta4(unittest.TestCase):
    def test_all_eight_n15_n16_delta4_witnesses_and_node_traces(self) -> None:
        expected_bt_fc = {
            "g15TriFreeZ5": (15, 30, 4, 4, 0, 153, 103),
            "g15Reg4": (15, 30, 4, 4, 5, 68, 52),
            "g15NonReg31": (15, 31, 4, 5, 5, 37, 29),
            "g15NonReg32": (15, 32, 4, 5, 6, 41, 32),
            "g16QuadZ4": (16, 32, 4, 4, 4, 111, 77),
            "g16Reg4Seed": (16, 32, 4, 4, 3, 100, 80),
            "g16NonReg33": (16, 33, 4, 5, 2, 117, 87),
            "g16NonReg34": (16, 34, 4, 6, 7, 35, 27),
        }
        self.assertEqual(set(mod.N15_N16_DELTA4_WITNESSES.keys()), set(expected_bt_fc.keys()))
        for name, (n, m_cnt, mind, maxd, tris, bt_n, fc_n) in expected_bt_fc.items():
            ver = mod.verify_lean_backtrack_spec(name, mod.N15_N16_DELTA4_WITNESSES[name])
            st = ver["stats"]
            self.assertEqual(st["n"], n)
            self.assertEqual(st["m"], m_cnt)
            self.assertEqual(st["min_deg"], mind)
            self.assertEqual(st["max_deg"], maxd)
            self.assertEqual(st["triangles"], tris)
            self.assertTrue(st["is_4_critical"])
            self.assertFalse(st["is_3_colorable"])
            self.assertEqual(ver["bt_nodes"], bt_n)
            self.assertEqual(ver["fc_nodes"], fc_n)
            self.assertLess(fc_n, bt_n)

    def test_full_suite_sequence_censuses_and_non_isomorphism(self) -> None:
        report = mod.run_verification_suite(include_bicirculant_n16=True)
        self.assertEqual(report["status"], "PASS")
        self.assertEqual(
            report["sequence_n4_to_n16_lower_bounds"],
            [3, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4],
        )
        self.assertEqual(report["pairwise_distinct_n15_classes"], 4)
        self.assertEqual(report["pairwise_distinct_n16_classes"], 4)
        self.assertEqual(
            report["bicirculant_2x8_n16_census"],
            {
                "total_delta_ge_4": 60848,
                "after_k4_twin_connected": 11344,
                "non_3_colorable": 9008,
                "four_critical": 0,
            },
        )
        for n_zero in (12, 14, 15, 16):
            self.assertEqual(report["circulant_census_n12_to_n16"][n_zero]["four_critical_jump_sets"], 0)
        self.assertEqual(report["circulant_census_n12_to_n16"][13]["four_critical_isomorphism_classes"], 1)

    def test_lean_source_1_to_1_parity_zero_sorry_zero_chr36_zero_assert(self) -> None:
        lean_path = ROOT / "formal" / "Erdos1032BacktrackN15N16Delta4Soundness.lean"
        py_path = ROOT / "tools" / "erdos1032_backtrack_n15_n16_delta4.py"
        test_path = pathlib.Path(__file__).resolve()

        for p in (lean_path, py_path, test_path):
            raw = p.read_bytes()
            self.assertEqual(raw.count(36), 0, f"ASCII-36 found in {p.name}")

        py_tree = ast.parse(py_path.read_text(encoding="utf-8"))
        assert_nodes = [nd for nd in ast.walk(py_tree) if isinstance(nd, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)

        lean_txt = lean_path.read_text(encoding="utf-8")
        stripped = re.sub(r"/\-.*?\-/", "", lean_txt, flags=re.S)
        stripped = "\n".join(ln.split("--")[0] for ln in stripped.splitlines())
        self.assertNotRegex(stripped, r"\bnative_decide\b")
        self.assertNotRegex(stripped, r"\bsorry\b")
        self.assertNotRegex(stripped, r"\badmit\b")
        self.assertNotRegex(stripped, r"\baxiom\b")
        code_lines = [ln for ln in stripped.splitlines() if ln.strip()]
        self.assertGreaterEqual(len(code_lines), 200)

        for name, spec in mod.N15_N16_DELTA4_WITNESSES.items():
            pat = rf"def {name} : SimpleGraph :=\s*\{{\s*n := (\d+),\s*edges := \[(.*?)\]\s*\}}"
            m = re.search(pat, stripped, flags=re.S)
            self.assertIsNotNone(m, f"Missing Lean graph definition for {name}")
            self.assertEqual(int(m.group(1)), spec["n"])
            lean_edges = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m.group(2))]
            self.assertEqual(mod.normalize_edges(lean_edges), mod.normalize_edges(spec["edges"]))

            ord_m = re.search(rf"def {name}Order : List Nat := \[(.*?)\]", stripped)
            self.assertIsNotNone(ord_m, f"Missing Lean order definition for {name}")
            lean_ord = [int(x.strip()) for x in ord_m.group(1).split(",") if x.strip()]
            self.assertEqual(lean_ord, list(spec["order"]))

            tr_m = re.search(
                rf"theorem {name}_node_trace_parity :.*?= \(false, (\d+)\) ∧.*?= \(false, (\d+)\)",
                stripped,
                flags=re.S,
            )
            self.assertIsNotNone(tr_m, f"Missing Lean node_trace_parity theorem for {name}")
            self.assertEqual(int(tr_m.group(1)), spec["expected_bt_nodes"])
            self.assertEqual(int(tr_m.group(2)), spec["expected_fc_nodes"])


if __name__ == "__main__":
    unittest.main()
