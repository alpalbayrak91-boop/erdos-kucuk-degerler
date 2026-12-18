#!/usr/bin/env python3
"""
Unit test wrapper for FLEX-OM-DERIN-0A12364F (Erdos 272 K3 IB-1 Dal B kK_2 Multi-Divisor AP Closure).
Zero ast.Assert, zero ASCII-36, zero hardcoded host paths.
"""

import importlib.util
from pathlib import Path
import unittest


def _load_forensic_module():
    root = Path(__file__).resolve().parent.parent
    target = root / "e272" / "kod" / "om_derin_0a12364f_kk2_multidiv_forensic_verify_20261218.py"
    spec = importlib.util.spec_from_file_location("om_derin_0a12364f_forensic", target)
    if spec is None or spec.loader is None:
        raise RuntimeError("Cannot load forensic verifier module")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestE272K3kK2MultiDiv0A12364F(unittest.TestCase):
    def test_full_forensic_pipeline_and_lean_hashes(self):
        mod = _load_forensic_module()
        rep = mod.build_full_forensic_report()
        self.assertEqual(
            rep["gate1_tur13_repro"]["reproduced_report_sha256"],
            mod.EXPECTED_TUR13_REPORT_SHA256,
        )
        self.assertEqual(
            rep["gate2_single_m_counterexample_and_repair"]["simultaneous_single_M_count"],
            0,
        )
        self.assertEqual(
            rep["gate3_cut_point_and_crt_dual_engine"]["cut_point_grid_tuples"],
            1792,
        )
        self.assertEqual(len(rep["gate4_true_hpplegal_kk2_families"]), 6)
        hyg = rep["gate5_hygiene"]
        self.assertEqual(hyg["self_ast_asserts"], 0)
        self.assertEqual(hyg["self_ascii36"], 0)
        self.assertEqual(hyg.get("bridge_by_decide_count"), 0)


if __name__ == "__main__":
    unittest.main()
