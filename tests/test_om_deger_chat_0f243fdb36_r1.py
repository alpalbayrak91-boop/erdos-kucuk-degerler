#!/usr/bin/env python3
"""`-O`-safe unittest suite for OM-DEGER-chat-0f243fdb36-R1 (Erdos Problem 359 / A002048)."""

import importlib.util
import os
import unittest


def _load_verifier():
    here = os.path.dirname(os.path.abspath(__file__))
    candidates = [
        os.path.join(here, "verify_om_deger_chat_0f243fdb36_r1.py"),
        os.path.join(here, "..", "tools", "verify_om_deger_chat_0f243fdb36_r1.py"),
    ]
    for path in candidates:
        if os.path.isfile(path):
            spec = importlib.util.spec_from_file_location("verify_om_deger_chat_0f243fdb36_r1", path)
            if spec is not None and spec.loader is not None:
                module = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(module)
                return module
    raise FileNotFoundError("verify_om_deger_chat_0f243fdb36_r1.py not found")


mod = _load_verifier()


class TestOM91Erdos359R1Audit(unittest.TestCase):
    def test_01_a002048_checkpoints_and_bounds_10k(self) -> None:
        res = mod.compute_a002048_and_audit(10000, 10000)
        self.assertEqual(res["checkpoints"][100], (274, 4, 33, 8))
        self.assertEqual(res["checkpoints"][1000], (3165, 6, 1623, 16))
        self.assertEqual(res["checkpoints"][10000], (39129, 6, 1623, 28))
        self.assertEqual(res["multiplicity"][10000], (29129, 52040, 118654, 33307, 9, 21087))

    def test_02_hyperbolic_overflow_fixed_points(self) -> None:
        self.assertEqual(mod.solve_hyperbolic_overflow_alpha(1, 1), ("0.000000000000", "1.000000000000"))
        self.assertEqual(mod.solve_hyperbolic_overflow_alpha(4, 3), ("0.612718462446", "0.832768114370"))
        self.assertEqual(mod.solve_hyperbolic_overflow_alpha(3, 2), ("0.726229735210", "0.708885557545"))
        self.assertEqual(mod.solve_hyperbolic_overflow_alpha(1536, 1021)[1], "0.705575928179")
        self.assertEqual(mod.solve_hyperbolic_overflow_alpha(34560, 22783)[1], "0.696190391635")

    def test_03_m5_generalized_families_and_oeis_candidates(self) -> None:
        m5 = mod.verify_m5_families()
        self.assertEqual(m5["G3_1_30"], mod.G3_1_30)
        self.assertEqual(m5["B4_1_30"], mod.B4_1_30)
        self.assertEqual(m5["E3_1_25"], mod.E3_A394576_1_25)

    def test_04_m6_periodic_witnesses_and_banach_blocks(self) -> None:
        blocks = mod.verify_m6_periodic_and_blocks(10)
        self.assertEqual(blocks[0], (4, 5, 2))
        self.assertEqual(blocks[5], (122225581, 122326049, 100469))

    def test_05_erdos_867_exact_prefix_22(self) -> None:
        f22 = mod.solve_f867_exact_python(22)
        self.assertEqual(f22, mod.F_867_1_46[:22])
        self.assertEqual(f22[15], 9)


if __name__ == "__main__":
    unittest.main()
