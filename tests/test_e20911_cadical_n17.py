import pathlib
import shutil
import unittest

from tools.verify_e20911_cadical_n17 import partitions_min_part, verify_range


class TestE20911CadicalN17(unittest.TestCase):
    def test_01_partitions_ge5_counts(self) -> None:
        expected = {
            2: 0, 3: 0, 4: 0, 5: 0,
            6: 1, 7: 1, 8: 1, 9: 1, 10: 1,
            11: 2, 12: 2, 13: 3, 14: 3, 15: 4, 16: 5, 17: 6,
        }
        for n, cnt in expected.items():
            self.assertEqual(len(list(partitions_min_part(n - 1, min_part=5))), cnt, f"n={n}")

    def test_02_universal_4cycle_lean_file_present(self) -> None:
        p = pathlib.Path("formal/EqOrder5E20911Universal4CycleObstruction.lean")
        self.assertTrue(p.is_file())
        txt = p.read_text(encoding="utf-8")
        self.assertIn("theorem e20911_finite_no_4cycle", txt)
        self.assertIn("theorem e25087_finite_no_4cycle", txt)
        self.assertNotIn("sorry", txt.split("namespace EqOrder5E20911Universal4Cycle", 1)[1])

    @unittest.skipUnless(shutil.which("cadical") is not None, "cadical not installed")
    def test_03_cadical_unsat_n2_to_n16(self) -> None:
        res = verify_range(2, 16, min_part=5, timeout_sec=30)
        for n, rows in res.items():
            for r in rows:
                self.assertEqual(r.status, "UNSAT", f"Expected UNSAT for n={n} {r.partition}")


if __name__ == "__main__":
    unittest.main()
