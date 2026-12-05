from fractions import Fraction
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.erdos673_conv_pruning_and_pr7904_gate import (
    EXPECTED_PROPER_DIVISOR_CONV_60,
    EXPECTED_S3_SOLUTIONS_100M,
    certify_s3_solutions_100m,
    crt_minimal_interleaved_witness,
    evaluate_pr7904_dispatch_gate,
    exact_G_fraction,
    interleaved_closed_form,
    proper_divisor_conv,
    scan_integer_G_pruned,
    verify_patches_git_apply,
)

UPSTREAM_673_TAIL_TEMPLATE = "\n".join(
    ["-- preamble"] * 78
    + [
        "@[category textbook, AMS 11]",
        "theorem erdos_673.variants.tao (n m : ℕ) (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :",
        "    ((n / m).divisors.card : ℝ) / m ≤ G n ∧ G n ≤ n.divisors.card := by",
        "  sorry",
        "",
        "end Erdos673",
        "",
    ]
)


def _strip_lean_comments(text: str) -> str:
    no_block = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--.*", "", no_block)


class TestErdos673ConvPruningAndPr7904Gate(unittest.TestCase):
    def test_proper_divisor_self_convolution_identity_up_to_400(self) -> None:
        w60 = tuple(proper_divisor_conv(n) for n in range(1, 61))
        self.assertEqual(w60, EXPECTED_PROPER_DIVISOR_CONV_60)
        for n in range(1, 401):
            self.assertEqual(Fraction(proper_divisor_conv(n), n), exact_G_fraction(n))

    def test_pruned_scan_matches_brute_force_up_to_15000(self) -> None:
        limit = 15_000
        brute = [
            (n, proper_divisor_conv(n) // n)
            for n in range(1, limit + 1)
            if proper_divisor_conv(n) % n == 0
        ]
        pruned = scan_integer_G_pruned(limit)
        self.assertEqual(pruned["solutions"], brute)
        self.assertGreater(float(pruned["pruned_ratio"]), 0.65)

    def test_all_44_solutions_up_to_100m_certified(self) -> None:
        cert = certify_s3_solutions_100m()
        self.assertEqual(cert["total_100m"], 44)
        self.assertEqual(cert["new_above_10m_count"], 10)
        self.assertEqual(cert["new_above_10m"][0], (11595672, 57))
        self.assertEqual(cert["new_above_10m"][-1], (67108864, 13))

    def test_interleaved_family_iv_closed_form_and_crt(self) -> None:
        primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
        for q in (2, 3, 5, 7):
            for p in primes:
                if q < p < q * q:
                    for b in range(1, 16):
                        n = p * (q ** b)
                        self.assertEqual(exact_G_fraction(n), interleaved_closed_form(q, p, b))
                    b_min, period, g_val = crt_minimal_interleaved_witness(q, p)
                    self.assertEqual(b_min % p, 0)
                    self.assertEqual(((b_min - 1) * p + 2 * q) % (q * q), 0)
                    self.assertEqual(interleaved_closed_form(q, p, b_min), Fraction(g_val, 1))
                    self.assertEqual(period, p * q * q)

    def test_pr7904_gate_decisions_and_patches_git_apply(self) -> None:
        live_decision = evaluate_pr7904_dispatch_gate(
            pr7904_state="open",
            pr7904_merged=False,
            pr7904_changes_requested=False,
            open_upstream_pr_count=12,
        )
        self.assertEqual(live_decision["action"], "HOLD_WATCH_UNTIL_DEADLINE")
        self.assertFalse(live_decision["should_open_pr"])

        merged_decision = evaluate_pr7904_dispatch_gate("closed", True, False, 0)
        self.assertEqual(merged_decision["action"], "CLOSE_NO_DUPLICATE")

        slot_wait = evaluate_pr7904_dispatch_gate("closed", False, True, 2)
        self.assertEqual(slot_wait["action"], "STAGE_PATCH_WAIT_SINGLE_PR_SLOT")

        ready = evaluate_pr7904_dispatch_gate("closed", False, True, 0)
        self.assertEqual(ready["action"], "DISPATCH_UNDER50_INLINE_PATCH")
        self.assertTrue(ready["should_open_pr"])

        apply_rc = verify_patches_git_apply(ROOT, UPSTREAM_673_TAIL_TEMPLATE)
        self.assertEqual(apply_rc["erdos_673_tao_inline_under50.patch"], 0)
        self.assertEqual(apply_rc["erdos_673_tao_formal_proof_link.patch"], 0)

    def test_new_lean_and_files_hygiene(self) -> None:
        lean_file = ROOT / "formal" / "Erdos673BlockSplittingAndInterleavedPrimes.lean"
        tool_file = ROOT / "tools" / "erdos673_conv_pruning_and_pr7904_gate.py"
        patch_link = ROOT / "formal_conjectures_patches" / "erdos_673_tao_formal_proof_link.patch"
        for p in (lean_file, tool_file, patch_link, Path(__file__)):
            txt = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
        code_only = _strip_lean_comments(lean_file.read_text(encoding="utf-8"))
        self.assertNotIn("sorry", code_only)
        self.assertNotIn("native_decide", code_only)
        self.assertNotRegex(code_only, r"\bdecide\b")


if __name__ == "__main__":
    unittest.main()
