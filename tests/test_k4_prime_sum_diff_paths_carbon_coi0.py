#!/usr/bin/env python3
"""
Unit tests for k4_prime_sum_diff_paths_carbon_coi0.py,
k4_prime_sum_diff_mitm_n35.cpp, b_prime_sum_diff_undir_paths_n1_35.txt,
and Konu4PrimeSumDiffPathParityAndObstructions.lean.
"""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

try:
    import tools.k4_prime_sum_diff_paths_carbon_coi0 as psd
except ImportError:
    import k4_prime_sum_diff_paths_carbon_coi0 as psd  # type: ignore[no-redef]


class TestK4PrimeSumDiffPathsCarbonCoi0(unittest.TestCase):
    def test_four_oeis_calibrations(self) -> None:
        got_a228626 = tuple(psd.general_bitmask_dp_counts(n, psd.pred_prime_diff)[2] for n in range(1, 13))
        self.assertEqual(got_a228626, psd.OEIS_A228626_N1_TO_12)

        got_a103839 = tuple(psd.general_bitmask_dp_counts(n, psd.pred_prime_sum)[0] for n in range(1, 13))
        self.assertEqual(got_a103839, psd.OEIS_A103839_N1_TO_12)

        got_a367704 = tuple(psd.general_bitmask_dp_counts(n, psd.pred_prime_diff)[0] for n in range(1, 13))
        self.assertEqual(got_a367704, psd.OEIS_A367704_N1_TO_12)

        got_a227050 = tuple(psd.bipartite_mitm_counts(2 * k, split_delta=0)[2] for k in range(1, 13))
        self.assertEqual(got_a227050, psd.OEIS_A227050_K1_TO_17[:12])

    def test_four_engine_agreement_and_p23_table(self) -> None:
        report = psd.run_full_audit(max_mitm_n=23)
        self.assertEqual(tuple(report["undir_paths_n1_to_22"]), psd.UNDIR_PATHS_N1_TO_22)
        self.assertEqual(tuple(report["undir_paths_python_verified"]), psd.UNDIR_PATHS_N1_TO_35[:23])

    def test_structural_obstructions_and_five_dips(self) -> None:
        obs = psd.structural_obstruction_audit()
        n2_9 = obs["n2_to_9_obstructions"]
        if not isinstance(n2_9, dict):
            raise TypeError("Expected dict for n2_to_9_obstructions")
        for n in range(2, 8):
            self.assertGreaterEqual(len(n2_9[n]["isolated"]), 1)
        self.assertEqual(obs["G8_comp1467_cross_edges"], [])
        self.assertEqual(n2_9[8]["leaves"], [2, 3, 6, 7])
        self.assertEqual(n2_9[9]["leaves"], [3, 6, 7])
        self.assertEqual(n2_9[9]["even_leaves"], [6])
        self.assertEqual(obs["v19_neighbors_in_G21"], [12])
        self.assertEqual(obs["v31_neighbors_in_G35"], [12, 28])
        self.assertEqual(obs["v34_neighbors_in_G36"], [3, 27])

        expected_dips = [
            (13, 36, 28),
            (19, 4821, 337),
            (29, 47869631, 13278704),
            (31, 488201863, 169941986),
            (34, 11944675193, 3307900056),
            (35, 3307900056, 2262109166),
        ]
        self.assertEqual(obs["non_monotonic_dips_n11_to_35"], expected_dips)

    def test_bfile_n1_to_35_integrity(self) -> None:
        bfile = ROOT_DIR / "data" / "b_prime_sum_diff_undir_paths_n1_35.txt"
        self.assertTrue(bfile.exists(), msg=f"Missing b-file: {bfile}")
        parsed = []
        for raw in bfile.read_text(encoding="utf-8").splitlines():
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            self.assertEqual(len(parts), 2)
            parsed.append((int(parts[0]), int(parts[1])))
        self.assertEqual(len(parsed), 35)
        self.assertEqual([idx for idx, _ in parsed], list(range(1, 36)))
        self.assertEqual(tuple(val for _, val in parsed), psd.UNDIR_PATHS_N1_TO_35)

    def test_cpp_dual_engine_n35_solver_up_to_n28(self) -> None:
        cpp_file = ROOT_DIR / "tools" / "k4_prime_sum_diff_mitm_n35.cpp"
        gpp = shutil.which("g++")
        if gpp is not None and cpp_file.exists():
            with tempfile.TemporaryDirectory() as tmpd:
                bin_path = Path(tmpd) / "mitm_n35"
                comp = subprocess.run(
                    [gpp, "-O3", "-std=c++20", "-pthread", str(cpp_file), "-o", str(bin_path)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(comp.returncode, 0, msg=comp.stderr)
                run = subprocess.run(
                    [str(bin_path), "26", "both"],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(run.returncode, 0, msg=run.stderr)
                rows = [line.strip().split(",") for line in run.stdout.strip().splitlines() if line.strip()]
                got_paths = tuple(int(r[1]) for r in rows)
                got_even_cycles = tuple(int(rows[2 * k - 1][2]) for k in range(1, 14))
                self.assertEqual(got_paths, psd.UNDIR_PATHS_N1_TO_35[:26])
                self.assertEqual(got_even_cycles, psd.OEIS_A227050_K1_TO_17[:13])

    def test_zero_choice_lean_kernel_16_theorems(self) -> None:
        lean_file = ROOT_DIR / "formal" / "Konu4PrimeSumDiffPathParityAndObstructions.lean"
        self.assertTrue(lean_file.exists())
        lean_text = lean_file.read_text(encoding="utf-8")
        for line in lean_text.splitlines():
            self.assertFalse(line.strip().startswith("import "))

        lean_bin = shutil.which("lean")
        candidates = [Path(lean_bin)] if lean_bin else []
        candidates.append(Path.home() / ".elan" / "bin" / "lean")
        for cand in candidates:
            if cand.exists():
                proc = subprocess.run(
                    [str(cand), "--trust=0", "-DwarningAsError=true", str(lean_file)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self.assertEqual(proc.returncode, 0, msg=proc.stdout + "\n" + proc.stderr)
                self.assertNotIn("sorryAx", proc.stdout)
                self.assertNotIn("Classical.choice", proc.stdout)
                self.assertNotIn("Quot.sound", proc.stdout)
                self.assertNotIn("ofReduceBool", proc.stdout)
                print_lines = [ln for ln in proc.stdout.splitlines() if "depends on axioms" in ln or "does not depend on any axioms" in ln]
                self.assertEqual(len(print_lines), 16)
                break


if __name__ == "__main__":
    unittest.main(verbosity=2)
