import json
import re
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PAIRS_DIR = ROOT / "adaylar" / "s6_zarankiewicz_23x24_233" / "pairs_456"
SCRIPT = PAIRS_DIR / "verify_456_pairs.py"
LEAN_CLOSURE = ROOT / "formal" / "Zarankiewicz234AlgebraicClosure.lean"
LEAN_S4 = ROOT / "adaylar" / "s4_kasim2026_acik_problemler_paketi" / "lean" / "AlpLabWave2_2026.lean"

EXPECTED_15 = [
    "2,9", "2,10", "2,11", "2,12",
    "3,11", "3,12", "3,13", "3,14", "3,15",
    "4,12", "4,13", "4,14", "4,15",
    "5,14", "5,15",
]


class TestZarankiewicz456Certificate(unittest.TestCase):
    def test_all_456_pairs_closed_and_329_arith_match(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(SCRIPT)],
            capture_output=True,
            text=True,
            check=True,
        )
        summary = json.loads(proc.stdout)
        self.assertEqual(summary["total_pairs"], 456)
        self.assertEqual(summary["eliminated_total"], 456)
        self.assertEqual(summary["open_pairs"], 0)
        self.assertEqual(summary["referee_arithmetic_eliminated"], 329)
        self.assertEqual(summary["referee_15_survivors"], EXPECTED_15)

    def test_15_pair_output_files_and_cli_parity(self) -> None:
        for key in EXPECTED_15:
            a, b = key.split(",")
            out_file = PAIRS_DIR / "outputs" / f"pair_{a}_{b}.json"
            self.assertTrue(out_file.exists(), f"Missing {out_file}")
            data = json.loads(out_file.read_text(encoding="utf-8"))
            self.assertEqual(data["pair"], [int(a), int(b)])
            self.assertEqual(data["status"], "ELIMINATED")
            self.assertTrue(data["in_referee_15_survivors"])
            if key in ("2,9", "2,10"):
                sat_logs = data["verification"]["independent_sat_drat_logs"]
                self.assertGreaterEqual(len(sat_logs), 2)
                for item in sat_logs:
                    self.assertEqual(item["status"], "UNSATISFIABLE")
                    self.assertEqual(item["drat"], "s VERIFIED")

    def test_lean_files_clean_and_k33_predicate_fixed(self) -> None:
        closure_text = LEAN_CLOSURE.read_text(encoding="utf-8")
        s4_text = LEAN_S4.read_text(encoding="utf-8")
        self.assertNotIn("sorry", closure_text)
        self.assertIn("zarankiewicz_234_all_ab_closed", closure_text)
        self.assertIn("lemma_C_3_11_impossible", closure_text)
        self.assertIn("k33_rejected_by_isK33Free24", closure_text)
        self.assertNotIn("(m2 &&& (m2 - 1)) == 0", s4_text)
        self.assertIn("(m1 &&& (m1 - 1)) == 0", s4_text)

    def test_no_currency_symbol_or_internal_path_leaks(self) -> None:
        internal_prefix = "/" + "home" + "/" + "alp"
        dollar_digit = re.compile(r"\$\s*\d")
        for path in [SCRIPT, PAIRS_DIR / "CERTIFICATES_15_PAIRS.md", LEAN_CLOSURE]:
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(internal_prefix, text, str(path))
            self.assertIsNone(dollar_digit.search(text), str(path))


if __name__ == "__main__":
    unittest.main()
