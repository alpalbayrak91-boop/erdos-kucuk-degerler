"""IS-BLG-20E26BC1 (KONU-10-DISIPLINLERARASI-BILIM): COI=0 Referee Audit & Extension
of Minimal Circulant Jump-Set Size k_min(n) to Linearly Destabilize All Kuramoto
q-Twisted States on a Ring C_n (n = 5..50, plus dyadic n = 64, 128) and the
Quarter-Twist Obstruction Theorem (4 | n).

Pure Python stdlib (zero external dependencies, python3 -O safe, 0 ast.Assert, 0 chr(36)).
"""

from __future__ import annotations

import cmath
import json
import math
import random
import time
from itertools import combinations

EPS_STRICT: float = 1e-9
EPS_WEAK: float = -1e-9


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def cos_table(n: int) -> list[float]:
    require(n >= 3, f"Ring size n must be >= 3, got {n}")
    two_pi_over_n = 2.0 * math.pi / n
    return [math.cos(two_pi_over_n * k) for k in range(n)]


def max_eig_fourier(
    n: int,
    S: tuple[int, ...],
    q: int,
    ctab: list[float] | None = None,
) -> tuple[float, int]:
    C = ctab if ctab is not None else cos_table(n)
    half = n // 2
    is_even = (n % 2 == 0)
    weights_cqs = []
    for s in S:
        w = 0.5 if (is_even and s == half) else 1.0
        weights_cqs.append((-2.0 * w * C[(q * s) % n], s))

    best = -1e18
    best_m = -1
    for m in range(1, n):
        lam = 0.0
        for neg2w_cqs, s in weights_cqs:
            lam += neg2w_cqs * (1.0 - C[(m * s) % n])
        if lam > best:
            best = lam
            best_m = m
    return best, best_m


def build_explicit_jacobian(n: int, S: tuple[int, ...], q: int) -> list[list[float]]:
    C = cos_table(n)
    half = n // 2
    is_even = (n % 2 == 0)
    J = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for s in S:
            nbrs = [(i + s) % n] if (is_even and s == half) else [(i + s) % n, (i - s) % n]
            for j in nbrs:
                c = C[(q * ((j - i) % n)) % n]
                J[i][j] += c
                J[i][i] -= c
    return J


def verify_jacobian_spectrum_and_eigenpairs(
    n: int,
    S: tuple[int, ...],
    q: int,
    m: int,
    lam: float,
) -> dict[str, float]:
    C = cos_table(n)
    J = build_explicit_jacobian(n, S, q)
    v_cos = [math.cos(2.0 * math.pi * m * k / n) for k in range(n)]
    res_cos = max(
        abs(sum(J[i][j] * v_cos[j] for j in range(n)) - lam * v_cos[i])
        for i in range(n)
    )

    res_sin = 0.0
    if not (n % 2 == 0 and m == n // 2):
        v_sin = [math.sin(2.0 * math.pi * m * k / n) for k in range(n)]
        res_sin = max(
            abs(sum(J[i][j] * v_sin[j] for j in range(n)) - lam * v_sin[i])
            for i in range(n)
        )

    half = n // 2
    is_even = (n % 2 == 0)
    sum_lam = 0.0
    sum_lam2 = 0.0
    for r in range(1, n):
        lr = 0.0
        for s in S:
            w = 0.5 if (is_even and s == half) else 1.0
            lr += -2.0 * w * C[(q * s) % n] * (1.0 - C[(r * s) % n])
        sum_lam += lr
        sum_lam2 += lr * lr

    tr_j = sum(J[i][i] for i in range(n))
    frob_j = sum(J[i][j] * J[i][j] for i in range(n) for j in range(n))
    return {
        "cos_residual": res_cos,
        "sin_residual": res_sin,
        "trace_error": abs(tr_j - sum_lam),
        "frobenius_error": abs(frob_j - sum_lam2),
    }


def min_instab_margin(
    n: int,
    S: tuple[int, ...],
    ctab: list[float] | None = None,
    cutoff: float | None = None,
    exclude_q: int = 0,
) -> tuple[float, int, int]:
    C = ctab if ctab is not None else cos_table(n)
    worst = 1e18
    worst_q = -1
    worst_m = -1
    for q in range(1, n // 2 + 1):
        if q == exclude_q:
            continue
        lam, m = max_eig_fourier(n, S, q, C)
        if lam < worst:
            worst = lam
            worst_q = q
            worst_m = m
            if cutoff is not None and worst < cutoff:
                return worst, worst_q, worst_m
    return worst, worst_q, worst_m


def quarter_twist_exact_eigenvalue_mod4(
    n: int,
    S: tuple[int, ...],
    m: int,
) -> float:
    require(n % 4 == 0 and n >= 8, f"Quarter-twist theorem requires 4 | n and n >= 8, got {n}")
    half = n // 2
    acc = 0.0
    for s in S:
        r = s % 4
        if r == 1 or r == 3:
            continue
        w = 0.5 if s == half else 1.0
        c_qs = 1.0 if r == 0 else -1.0
        acc += -2.0 * w * c_qs * (1.0 - math.cos(2.0 * math.pi * m * s / n))
    return acc


def has_2mod4_element(S: tuple[int, ...]) -> bool:
    return any((s % 4) == 2 for s in S)


def solve_k_min_for_n(
    n: int,
    max_extra: int = 4,
    eps_strict: float = EPS_STRICT,
    eps_weak: float = EPS_WEAK,
) -> tuple[tuple[int, tuple[int, ...], float, int, int], tuple[int, tuple[int, ...], float, int, int]]:
    half = n // 2
    C = cos_table(n)
    found_s = None
    found_w = None
    for extra in range(0, max_extra + 1):
        for comb in combinations(range(2, half + 1), extra):
            S = (1,) + comb
            cutoff = eps_strict if found_w is not None else eps_weak
            margin, _, _ = min_instab_margin(n, S, C, cutoff=cutoff)
            if found_w is None and margin >= eps_weak:
                full_m, full_q, full_mode = min_instab_margin(n, S, C, cutoff=None)
                if full_m >= eps_weak:
                    found_w = (1 + extra, S, full_m, full_q, full_mode)
            if found_s is None and margin > eps_strict:
                full_m, full_q, full_mode = min_instab_margin(n, S, C, cutoff=None)
                if full_m > eps_strict:
                    found_s = (1 + extra, S, full_m, full_q, full_mode)
                    break
        if found_s is not None:
            break
    require(found_s is not None and found_w is not None, f"No witness up to 1+{max_extra} for n={n}")
    return found_s, found_w


def rk4_kuramoto(
    n: int,
    S: tuple[int, ...],
    theta0: list[float],
    dt: float = 0.05,
    steps: int = 5000,
    early_sync_stop: bool = True,
) -> tuple[float, float, list[float]]:
    offsets = []
    for s in S:
        offsets.append(s)
        if not (n % 2 == 0 and s == n // 2):
            offsets.append(-s)
    offs = tuple(off % n for off in offsets)
    theta = list(theta0)
    _sin = math.sin
    rng_n = range(n)
    half_dt = 0.5 * dt
    dt6 = dt / 6.0

    def rhs(th: list[float]) -> list[float]:
        th2 = th + th
        out = [0.0] * n
        for base in offs:
            for i in rng_n:
                out[i] += _sin(th2[i + base] - th[i])
        return out

    for step_idx in range(1, steps + 1):
        k1 = rhs(theta)
        t2 = [theta[i] + half_dt * k1[i] for i in rng_n]
        k2 = rhs(t2)
        t3 = [theta[i] + half_dt * k2[i] for i in rng_n]
        k3 = rhs(t3)
        t4 = [theta[i] + dt * k3[i] for i in rng_n]
        k4 = rhs(t4)
        theta = [theta[i] + dt6 * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]) for i in rng_n]
        if early_sync_stop and (step_idx % 100 == 0):
            order_r = abs(sum(cmath.exp(1j * t) for t in theta) / n)
            if order_r > 0.999999:
                break
    order_r = abs(sum(cmath.exp(1j * t) for t in theta) / n)
    max_grad = max(abs(x) for x in rhs(theta))
    return order_r, max_grad, theta


EXPECTED_STRICT_5_50: tuple[int, ...] = (
    2, 2, 2, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3, 3,
    4, 3, 3, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
)

EXPECTED_WEAK_5_50: tuple[int, ...] = (
    2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 3, 3,
    3, 3, 3, 4, 3, 3, 4, 4, 3, 4, 4, 4, 3, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4,
)


def run_full_audit(include_rk4: bool = True) -> dict[str, object]:
    t0 = time.perf_counter()
    seq_strict: list[int] = []
    seq_weak: list[int] = []
    strict_witnesses: dict[int, tuple[int, tuple[int, ...], float, int, int]] = {}
    weak_witnesses: dict[int, tuple[int, tuple[int, ...], float, int, int]] = {}

    for n in range(5, 51):
        fs, fw = solve_k_min_for_n(n, max_extra=3)
        seq_strict.append(fs[0])
        seq_weak.append(fw[0])
        strict_witnesses[n] = fs
        weak_witnesses[n] = fw

    require(tuple(seq_strict) == EXPECTED_STRICT_5_50, f"Strict sequence mismatch: {seq_strict}")
    require(tuple(seq_weak) == EXPECTED_WEAK_5_50, f"Weak sequence mismatch: {seq_weak}")

    quarter_twist_rows = []
    for n in range(8, 49, 4):
        ks, s_strict, ms, _, _ = strict_witnesses[n]
        kw, s_weak, mw, _, _ = weak_witnesses[n]
        require(has_2mod4_element(s_strict), f"Quarter-twist violation at n={n}")
        if kw < ks:
            require(not has_2mod4_element(s_weak), f"Weak witness at n={n} unexpectedly has 2 mod 4")
            m_excl, _, _ = min_instab_margin(n, s_weak, exclude_q=n // 4)
            require(m_excl > EPS_STRICT, f"Weak witness at n={n} failed q != n/4")
            for m in range(1, n):
                require(quarter_twist_exact_eigenvalue_mod4(n, s_weak, m) <= 0.0, f"Positive q=n/4 at n={n}")
        quarter_twist_rows.append({
            "n": n,
            "q_quarter": n // 4,
            "k_strict": ks,
            "S_strict": list(s_strict),
            "margin_strict": round(ms, 6),
            "k_weak": kw,
            "S_weak": list(s_weak),
            "margin_weak": round(mw, 12),
        })

    max_cos_res = 0.0
    max_sin_res = 0.0
    max_trace_err = 0.0
    max_frob_err = 0.0
    for n, (_, S, _, wq, _) in strict_witnesses.items():
        C = cos_table(n)
        q_list = list(range(1, n // 2 + 1)) if n <= 35 else sorted({1, wq, n // 4, n // 2})
        for q in range(1, n // 2 + 1):
            lam, m = max_eig_fourier(n, S, q, C)
            require(lam > EPS_STRICT, f"Witness failed strict instability at n={n}, q={q}")
            if q in q_list:
                spec = verify_jacobian_spectrum_and_eigenpairs(n, S, q, m, lam)
                max_cos_res = max(max_cos_res, spec["cos_residual"])
                max_sin_res = max(max_sin_res, spec["sin_residual"])
                max_trace_err = max(max_trace_err, spec["trace_error"])
                max_frob_err = max(max_frob_err, spec["frobenius_error"])

    require(max_cos_res < 1e-11 and max_sin_res < 1e-11, "Eigenvector residual too large")
    require(max_trace_err < 1e-10 and max_frob_err < 1e-9, "Spectral trace/Frobenius error too large")

    fs64, fw64 = solve_k_min_for_n(64, max_extra=3)
    require(fs64[0] == 4 and fs64[1] == (1, 3, 10, 29), f"Unexpected n=64 strict witness: {fs64}")
    require(fw64[0] == 4 and fw64[1] == (1, 3, 7, 20), f"Unexpected n=64 weak witness: {fw64}")

    s128_strict = (1, 2, 4, 13, 38)
    m128s, q128s, mode128s = min_instab_margin(128, s128_strict)
    spec128 = verify_jacobian_spectrum_and_eigenpairs(128, s128_strict, q128s, mode128s, m128s)
    require(m128s > 0.096 and has_2mod4_element(s128_strict) and spec128["cos_residual"] < 1e-11, "n=128 strict failed")

    s128_weak = (1, 4, 12, 40)
    m128w, q128w, _ = min_instab_margin(128, s128_weak)
    m128w_excl, _, _ = min_instab_margin(128, s128_weak, exclude_q=32)
    require(abs(m128w) < 1e-12 and q128w == 32 and m128w_excl > 0.017, "n=128 weak failed")

    rk4_summary: dict[str, object] = {}
    if include_rk4:
        rng = random.Random(42)
        escaped_twists = 0
        synced_twists = 0
        for q in range(1, 17):
            th0 = [2.0 * math.pi * q * k / 32.0 + rng.gauss(0.0, 1e-3) for k in range(32)]
            order_r, _, th_end = rk4_kuramoto(32, (1, 3, 10), th0, dt=0.05, steps=5000)
            r_q = abs(sum(cmath.exp(1j * (th_end[k] - 2.0 * math.pi * q * k / 32.0)) for k in range(32)) / 32.0)
            if r_q < 0.99:
                escaped_twists += 1
            if order_r > 0.9999:
                synced_twists += 1
        require(escaped_twists == 16 and synced_twists == 16, "RK4 C_32 failed")
        rk4_summary = {"steps": 5000, "horizon_T": 250.0, "escaped_twists": "16/16", "synced_twists": "16/16"}

    return {
        "task_id": "IS-BLG-20E26BC1",
        "n_range": [5, 50],
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "seq_strict_k_min_5_50": seq_strict,
        "seq_weak_k_min_5_50": seq_weak,
        "quarter_twist_4_div_n": quarter_twist_rows,
        "rk4_c32_1_3_10": rk4_summary,
    }


if __name__ == "__main__":
    print(json.dumps(run_full_audit(include_rk4=True), indent=2))
