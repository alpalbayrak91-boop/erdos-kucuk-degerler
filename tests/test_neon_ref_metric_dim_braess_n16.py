import csv
import io
import pathlib
import subprocess
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
C_SRC = ROOT / "tools" / "neon_ref_metric_dim_braess_n16_openmp.c"
LEAN_SRC = ROOT / "formal" / "NeonRefMetricDimBraessUpperAndWitnessSoundness.lean"

EXPECTED_N3_N12 = {
    3:  (1,     1,    1,   0,    0,    1,     0,   0,  1, 1),
    4:  (2,     6,    1,   1,    0,    3,     0,   0,  0, 1),
    5:  (3,    18,    1,   2,    1,    6,     6,   0, -1, 1),
    6:  (6,    60,    2,   4,    2,   11,    16,   0, -1, 1),
    7:  (11,  165,    6,   5,    5,   23,    47,   0, -1, 1),
    8:  (23,  483,   16,   7,   12,   48,   149,   0, -1, 1),
    9:  (47, 1316,   35,  12,   29,  113,   427,   9, -2, 1),
    10: (106, 3816,  84,  22,   70,  303,  1266,  30, -2, 1),
    11: (235, 10575, 194, 41,  171,  822,  3667, 139, -2, 1),
    12: (551, 30305, 468, 83,  424, 2375, 10852, 484, -2, 1),
}


class TestNeonRefMetricDimBraess(unittest.TestCase):
    def test_01_compile_and_verify_n3_to_n12(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            exe = pathlib.Path(td) / "neon_ref_braess"
            subprocess.run(
                ["gcc", "-O3", "-fopenmp", "-Wall", "-Wextra", "-o", str(exe), str(C_SRC)],
                check=True,
                capture_output=True,
                text=True,
            )
            res = subprocess.run([str(exe), "12"], check=True, capture_output=True, text=True)
            rows = list(csv.DictReader(io.StringIO(res.stdout)))
            self.assertEqual(len(rows), 10)
            for row in rows:
                n = int(row["n"])
                got = (
                    int(row["trees"]),
                    int(row["chords"]),
                    int(row["seq1_braess_trees"]),
                    int(row["seq2_immune_trees"]),
                    int(row["seq3_drop_trees"]),
                    int(row["seq4_braess_chords"]),
                    int(row["seq5_drop_chords"]),
                    int(row["seq6_drop2_chords"]),
                    int(row["min_d"]),
                    int(row["max_d"]),
                )
                self.assertEqual(got, EXPECTED_N3_N12[n], f"Mismatch at n={n}")
                self.assertEqual(got[2] + got[3], got[0], f"Partition violated at n={n}")

    def test_02_kural3_zero_chr36(self) -> None:
        for p in [C_SRC, LEAN_SRC, pathlib.Path(__file__)]:
            self.assertEqual(p.read_bytes().count(36), 0, f"chr(36) found in {p.name}")


if __name__ == "__main__":
    unittest.main()
