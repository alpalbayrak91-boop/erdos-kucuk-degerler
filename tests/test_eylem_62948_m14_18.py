# SPDX-License-Identifier: Apache-2.0
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.eylem_62948_m14_18_verifier import (
    EXACT_NSYM_WITNESSES_M14_18,
    OEIS_A004132_KNOWN_M2_13,
    upper_bound_general_add,
    upper_bound_sym_diff,
    verify_json_bundle,
    verify_witness,
)


class TestEylem62948M14To18(unittest.TestCase):
    def test_exact_witnesses_m14_to_18(self) -> None:
        expected = {14: 80, 15: 90, 16: 105, 17: 112, 18: 130}
        for m, exp_n in expected.items():
            n_val, exp_shift, marks = EXACT_NSYM_WITNESSES_M14_18[m]
            self.assertEqual(n_val, exp_n)
            res = verify_witness(m, n_val, marks)
            self.assertTrue(res["all_ok"], f"Failed witness check for m={m}: {res}")
            self.assertEqual(res["reflection_shift"], exp_shift)
            self.assertLessEqual(n_val, upper_bound_sym_diff(m))
            self.assertLessEqual(n_val, upper_bound_general_add(m))

    def test_json_artifact_and_all_independent_witnesses(self) -> None:
        json_path = ROOT / "data" / "eylem_62948_m14_18_bounds_and_witnesses.json"
        self.assertTrue(json_path.exists(), f"Missing JSON artifact: {json_path}")
        checked = verify_json_bundle(json_path)
        self.assertEqual(sorted(checked.keys()), [14, 15, 16, 17, 18])

        payload = json.loads(json_path.read_text(encoding="utf-8"))
        self.assertEqual(payload["action_id"], "EYLEM-62948")
        self.assertEqual(payload["summary_m14_18"]["A004132_reverse_inequality_verdict"], "BOSLUK (ACIK)")

        for m in range(14, 19):
            entry = payload["results"][str(m)]
            n_star = entry["N_sym_diff_exact"]
            cp_sym = entry["cpsat_sym_at_N_star"]
            if cp_sym["status"] == "SAT":
                v_cp = verify_witness(m, n_star, cp_sym["witness"])
                self.assertTrue(v_cp["all_ok"])
            tabu = entry["cpp_tabu_scan"]
            v_ts = verify_witness(m, tabu["sym_sat_N"], tabu["sym_witness"])
            self.assertTrue(v_ts["all_ok"])
            if tabu["gen_witness"] is not None:
                v_tg = verify_witness(m, tabu["gen_sat_N"], tabu["gen_witness"])
                self.assertTrue(v_tg["all_ok"])
                self.assertTrue(tabu["gen_is_sym"])

    def test_oeis_known_prefix_monotonicity(self) -> None:
        self.assertEqual(OEIS_A004132_KNOWN_M2_13[13], 67)
        self.assertGreater(EXACT_NSYM_WITNESSES_M14_18[14][0], OEIS_A004132_KNOWN_M2_13[13])
        vals = [EXACT_NSYM_WITNESSES_M14_18[m][0] for m in range(14, 19)]
        self.assertEqual(vals, sorted(vals))


if __name__ == "__main__":
    unittest.main()
