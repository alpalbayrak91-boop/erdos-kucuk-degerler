"""Unit tests for EYLEM-83599 / STRAT-AC59843C65:
KuramotoRingWindingConservation.lean integrity and numerical-vs-formal reconciliation.
"""

import hashlib
import math
import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_FILE = REPO_ROOT / "formal" / "KuramotoRingWindingConservation.lean"
BUILD_LOG = REPO_ROOT / "formal" / "KuramotoRingWindingConservation_build_log.md"
EXPECTED_LEAN_SHA256 = (
    "fc185c474758c0e97c444c6a8b772e38b4496c514123539c7162745b5536c0d0"
)
FORBIDDEN_CURRENCY_BYTE = bytes([36])

REPORTED_SIM_R = {
    0.0: 0.327915,
    0.5: 0.681504,
    1.0: 0.493196,
    1.5: 0.347340,
    2.0: 0.264531,
    2.5: 0.213023,
    3.0: 0.178144,
    4.0: 0.134072,
}


def wrap_pi(x: float) -> float:
    return (x + math.pi) % (2.0 * math.pi) - math.pi


def winding_number(phases: list[float]) -> float:
    n = len(phases)
    return sum(wrap_pi(phases[(i + 1) % n] - phases[i]) for i in range(n)) / (
        2.0 * math.pi
    )


def order_param(phases: list[float]) -> float:
    n = len(phases)
    re_part = sum(math.cos(p) for p in phases) / n
    im_part = sum(math.sin(p) for p in phases) / n
    return math.hypot(re_part, im_part)


def simulate_ring_kuramoto(
    n: int = 12,
    q: int = 1,
    coupling_k: float = 0.5,
    steps: int = 400,
    dt: float = 0.05,
    amp: float = 0.25,
) -> tuple[float, float, float, float]:
    omega = [amp * math.sin(2.0 * math.pi * i / n) for i in range(n)]
    theta = [2.0 * math.pi * q * i / n for i in range(n)]
    max_delta = 0.0
    max_step_inc = 0.0
    for _ in range(steps):
        new_theta = []
        for i in range(n):
            force = math.sin(theta[(i + 1) % n] - theta[i]) + math.sin(
                theta[(i - 1) % n] - theta[i]
            )
            new_theta.append(theta[i] + dt * (omega[i] + coupling_k * force))
        for i in range(n):
            d_old = wrap_pi(theta[(i + 1) % n] - theta[i])
            d_new = wrap_pi(new_theta[(i + 1) % n] - new_theta[i])
            inc = abs(
                (new_theta[(i + 1) % n] - new_theta[i])
                - (theta[(i + 1) % n] - theta[i])
            )
            max_delta = max(max_delta, abs(d_old), abs(d_new))
            max_step_inc = max(max_step_inc, inc)
        theta = new_theta
    return order_param(theta), winding_number(theta), max_delta, max_step_inc


class TestKuramotoRingWindingEylem83599(unittest.TestCase):
    def test_lean_file_exists_sha256_and_hygiene(self) -> None:
        self.assertTrue(LEAN_FILE.is_file(), f"Missing {LEAN_FILE}")
        self.assertTrue(BUILD_LOG.is_file(), f"Missing {BUILD_LOG}")
        raw = LEAN_FILE.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), EXPECTED_LEAN_SHA256)
        self.assertEqual(raw.count(FORBIDDEN_CURRENCY_BYTE), 0)
        self.assertEqual(BUILD_LOG.read_bytes().count(FORBIDDEN_CURRENCY_BYTE), 0)
        text = raw.decode("utf-8")
        no_block = re.sub(r"/-[\s\S]*?-/", "", text)
        no_comments = re.sub(r"--[^\n]*", "", no_block)
        self.assertNotIn("sorry", no_comments)
        self.assertNotIn("decide", no_comments)
        for thm in [
            "sum_ring_diff_eq_zero",
            "sum_ringCouplingForce_eq_zero",
            "windingNumber_eq_neg_sum_wraps",
            "windingNumber_conserved_of_no_slip",
            "winding_edge_gap_lower_bound",
            "twistedState_is_equilibrium",
            "twistedState_orderParam_eq_zero",
            "syncState_orderParam_norm_eq_one",
            "sinusoidal_freq_sum_zero",
            "eylem83599_n12_q1_summary",
        ]:
            self.assertIn(f"theorem {thm}", no_comments)

    def test_simulation_reproduction_and_formal_bounds(self) -> None:
        lower_bound = 2.0 * math.pi / 12.0  # Theorem 5: 2*pi*|q|/N
        for coupling_k, expected_r in REPORTED_SIM_R.items():
            r_val, q_val, max_d, max_inc = simulate_ring_kuramoto(
                coupling_k=coupling_k
            )
            self.assertAlmostEqual(r_val, expected_r, places=6)
            self.assertAlmostEqual(q_val, 1.0, places=9)
            self.assertGreaterEqual(max_d, lower_bound - 1e-12)
            no_slip_margin = 2.0 * math.pi - 2.0 * max_d - max_inc
            self.assertGreater(no_slip_margin, 0.0)

    def test_twisted_state_exact_identities_and_euler_instability(self) -> None:
        twisted = [2.0 * math.pi * i / 12.0 for i in range(12)]
        self.assertLess(order_param(twisted), 1e-15)
        self.assertAlmostEqual(winding_number(twisted), 1.0, places=12)
        freq_sum = sum(0.25 * math.sin(2.0 * math.pi * i / 12.0) for i in range(12))
        self.assertLess(abs(freq_sum), 1e-15)
        _, _, max_d_hi, max_inc_hi = simulate_ring_kuramoto(coupling_k=16.0)
        self.assertLess(2.0 * math.pi - 2.0 * max_d_hi - max_inc_hi, 0.0)


if __name__ == "__main__":
    unittest.main()
