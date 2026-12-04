import unittest
from pathlib import Path

from tools.erdos648_jump_thresholds_verifier import (
    EXPECTED_JUMPS_LT_33,
    compute_jumps_exact_dp,
    compute_jumps_patience,
    is_valid_chain,
    reconstruct_witness_chain,
    run_verification,
)


class TestErdos648JumpThresholds(unittest.TestCase):
    def test_method_a_vs_method_b_exact_parity(self) -> None:
        res_a = compute_jumps_patience(2500)
        jumps_le_b, _ = compute_jumps_exact_dp(2500)
        self.assertEqual(res_a["jumps_le"], jumps_le_b)
        self.assertEqual(res_a["jumps_lt"][:33], EXPECTED_JUMPS_LT_33)

    def test_constructive_witness_chains_1_to_40(self) -> None:
        res_a = compute_jumps_patience(3000)
        for t in range(1, 41):
            end_m = res_a["jumps_le"][t - 1]
            chain = reconstruct_witness_chain(end_m, res_a["prev_elem"])
            self.assertEqual(len(chain), t)
            self.assertEqual(chain[-1], end_m)
            self.assertTrue(is_valid_chain(chain, end_m + 1, res_a["gpf"]))

    def test_smoothness_milestones_and_cambie_window(self) -> None:
        out = run_verification(n_max=50000, dp_max=1500, witness_t_max=35)
        self.assertEqual(out["status"], "PASS")
        milestones = out["first_prime_milestones"]
        self.assertEqual(milestones["2"], {"t": 1, "J_le": 2, "J_lt": 3})
        self.assertEqual(milestones["3"], {"t": 6, "J_le": 48, "J_lt": 49})
        self.assertEqual(milestones["5"], {"t": 10, "J_le": 120, "J_lt": 121})
        self.assertEqual(milestones["7"], {"t": 31, "J_le": 1400, "J_lt": 1401})
        self.assertEqual(milestones["11"], {"t": 120, "J_le": 25344, "J_lt": 25345})
        self.assertEqual(milestones["13"], {"t": 130, "J_le": 33462, "J_lt": 33463})
        c_50k = out["cambie_checkpoints"]["50000"]["c_est"]
        self.assertGreater(c_50k, 2.0)
        self.assertLess(c_50k, 2.8285)

    def test_kural3_zero_chr36(self) -> None:
        root = Path(__file__).resolve().parents[1]
        for rel in (
            "tools/erdos648_jump_thresholds_verifier.py",
            "tests/test_erdos648_jump_thresholds.py",
            "formal/Erdos648PatienceSortAndJumpSoundness.lean",
        ):
            p = root / rel
            if p.exists():
                self.assertNotIn(36, p.read_bytes(), f"ASCII-36 in {rel}")


if __name__ == "__main__":
    unittest.main()
