"""SpecMutate-Zero ve TasteRuler prototipi birim testleri (IS-AALPESS-652B08)."""

from pathlib import Path
import unittest

from tools.specmutate_zero_and_tasteruler_proto import (
    SPECMUTATE_KERNELS,
    kernel_collatz_single_step,
    kernel_sidon_small_ncard_trap,
    kernel_wichmann_isosegment_delta,
    scan_lean_source_specmutate,
    scan_upstream_targets,
    tasteruler_isosegment_witness_table,
)


class TestSpecMutateZeroAndTasteRulerProto(unittest.TestCase):
    def test_pure_kernels_co_names_empty(self) -> None:
        self.assertEqual(len(SPECMUTATE_KERNELS), 3)
        for fn in SPECMUTATE_KERNELS:
            self.assertEqual(fn.__code__.co_names, ())

    def test_tasteruler_isosegment_identity(self) -> None:
        rows = tasteruler_isosegment_witness_table(max_r=3, max_s=8)
        self.assertEqual(len(rows), 4 * 9)
        for row in rows:
            r_val = row["r"]
            s_val = row["s"]
            self.assertEqual(row["sum_r1_s"] - row["sum_r_s4"], 4 * s_val - 8 * r_val)
            if s_val > 2 * r_val:
                self.assertGreater(row["sum_r1_s"], row["sum_r_s4"])
            elif s_val < 2 * r_val:
                self.assertLess(row["sum_r1_s"], row["sum_r_s4"])
            else:
                self.assertEqual(row["sum_r1_s"], row["sum_r_s4"])

    def test_collatz_and_sidon_trap_kernels(self) -> None:
        self.assertEqual(kernel_collatz_single_step(6), 3)
        self.assertEqual(kernel_collatz_single_step(3), 10)
        self.assertEqual(kernel_sidon_small_ncard_trap(3), 1)
        self.assertEqual(kernel_sidon_small_ncard_trap(4), 0)
        self.assertEqual(kernel_wichmann_isosegment_delta(1, 5), 12)

    def test_scan_upstream_sparse_ruler_collatz_and_erdos(self) -> None:
        report = scan_upstream_targets()
        self.assertEqual(report["scanned_targets"], 4)
        self.assertGreaterEqual(report["findings_count"], 3)
        rule_ids = {item["rule_id"] for item in report["findings"]}
        self.assertIn("SMZ-01-ISOPTIMAL-OVERCONSTRAINED", rule_ids)
        self.assertIn("SMZ-04-COLLATZ-GUARD-AUDIT", rule_ids)
        self.assertEqual(report["budget_str"], "0.0000 USD")

    def test_synthetic_nat_monus_and_ncard_detection(self) -> None:
        sample = "theorem bad (a b : Nat) (h : a - b < 0) (h2 : A.ncard ≤ 3) : False := sorry"
        defects = scan_lean_source_specmutate(sample, "Synthetic.lean")
        rules = {d.rule_id for d in defects}
        self.assertIn("SMZ-05-NAT-MONUS-VACUOUS", rules)
        self.assertIn("SMZ-03-SMALL-NCARD-RESTRICTION", rules)

    def test_zero_dollar_char_hygiene(self) -> None:
        root = Path(__file__).resolve().parent.parent
        for rel in (
            "tools/specmutate_zero_and_tasteruler_proto.py",
            "tests/test_specmutate_zero_and_tasteruler_proto.py",
            "formal/SparseRulerWichmannTradeoffProof.lean",
        ):
            content = (root / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), content)


if __name__ == "__main__":
    unittest.main()
