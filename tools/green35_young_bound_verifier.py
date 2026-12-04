# SPDX-License-Identifier: MIT
"""Independent numerical and analytical verifier for Green's Open Problem 35.

Audits `Green35.variants.c_inf_lower_young : (c 2) ^ 2 <= c infty` and the
`IsUnitIntervalDensity` / `c` definitions from
`google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/35.lean`).

Implemented with Python standard library only so it runs identically on both
host Python and isolated `hub_sandbox_python` containers.
"""

from __future__ import annotations

import json
import math
from typing import Any, Dict, List, Sequence, Tuple


def beta_function(a: float, b: float) -> float:
    """Compute Euler's Beta function B(a, b) = Gamma(a)*Gamma(b)/Gamma(a+b)."""
    return math.exp(math.lgamma(a) + math.lgamma(b) - math.lgamma(a + b))


def gauss_legendre(order: int) -> Tuple[List[float], List[float]]:
    """Compute Gauss-Legendre nodes and weights on [-1, 1] in pure stdlib."""
    if order <= 0:
        raise ValueError("order must be positive")
    nodes = [0.0] * order
    weights = [0.0] * order
    half = (order + 1) // 2
    for i in range(half):
        x = math.cos(math.pi * (i + 0.75) / (order + 0.5))
        for _ in range(12):
            p0 = 1.0
            p1 = x
            for k in range(2, order + 1):
                p2 = ((2.0 * k - 1.0) * x * p1 - (k - 1.0) * p0) / k
                p0, p1 = p1, p2
            dp = order * (x * p1 - p0) / (x * x - 1.0)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        w = 2.0 / ((1.0 - x * x) * dp * dp)
        nodes[i] = -x
        nodes[order - 1 - i] = x
        weights[i] = w
        weights[order - 1 - i] = w
    return nodes, weights


def _trapezoid(ys: Sequence[float], xs: Sequence[float]) -> float:
    total = 0.0
    for i in range(len(xs) - 1):
        total += 0.5 * (ys[i] + ys[i + 1]) * (xs[i + 1] - xs[i])
    return total


def uniform_autoconvolution(x: float) -> float:
    """Exact self-convolution (1_{[0,1]} * 1_{[0,1]})(x) = min(x, 2 - x) on [0, 2]."""
    if x <= 0.0 or x >= 2.0:
        return 0.0
    return min(x, 2.0 - x)


def verify_uniform_closed_form(num_samples: int = 1001) -> Dict[str, Any]:
    """Verify the exact closed form for the uniform density 1_{[0,1]}."""
    xs = [2.0 * i / (num_samples - 1) for i in range(num_samples)]
    vals = [uniform_autoconvolution(x) for x in xs]
    l1_num = _trapezoid(vals, xs)
    l2_sq_num = _trapezoid([v * v for v in vals], xs)
    linf_num = max(vals)

    l1_exact = 1.0
    l2_sq_exact = 2.0 / 3.0
    l2_exact = math.sqrt(l2_sq_exact)
    linf_exact = 1.0

    return {
        "name": "uniform_1_[0,1]",
        "l1_exact": l1_exact,
        "l1_numeric": l1_num,
        "l2_sq_exact": l2_sq_exact,
        "l2_sq_numeric": l2_sq_num,
        "l2_exact": l2_exact,
        "linf_exact": linf_exact,
        "linf_numeric": linf_num,
        "young_ratio_l2sq_over_linf": l2_sq_exact / linf_exact,
        "young_holds": l2_sq_exact <= l1_exact * linf_exact,
        "l1_is_one": abs(l1_exact - 1.0) < 1e-12 and abs(l1_num - 1.0) < 1e-5,
    }


def step_density_exact_norms(name: str, weights: Sequence[float]) -> Dict[str, Any]:
    """Compute exact L1, L2, and Linf norms of f * f for a piecewise-constant density.

    Given nonnegative weights on N equal subintervals of [0, 1], normalizes
    heights a_i so that integral_0^1 f(x) dx = (1/N) * sum(a_i) = 1.
    The autoconvolution f * f is continuous and piecewise linear on [0, 2]
    with knots at k/N (k = 0, ..., 2N), allowing exact closed-form norms.
    """
    vals = [float(w) for w in weights]
    if not vals:
        raise ValueError("weights must be a non-empty 1D sequence")
    if any(v < 0.0 for v in vals):
        raise ValueError("weights must be nonnegative")
    total = sum(vals)
    if total <= 0.0:
        raise ValueError("weights must have positive sum")

    n = len(vals)
    h = 1.0 / n
    scale = n / total
    heights = [v * scale for v in vals]

    # Knot values y_k = (f * f)(k * h) for k = 0, ..., 2n
    knots = [0.0] * (2 * n + 1)
    for i in range(n):
        hi = heights[i]
        for j in range(n):
            knots[i + j + 1] += hi * heights[j] * h

    # Exact L1 and L2^2 for continuous piecewise-linear function on [0, 2]
    l1_exact = 0.0
    l2_sq_exact = 0.0
    for k in range(2 * n):
        yl = knots[k]
        yr = knots[k + 1]
        l1_exact += 0.5 * h * (yl + yr)
        l2_sq_exact += (h / 3.0) * (yl * yl + yl * yr + yr * yr)
    l2_exact = math.sqrt(l2_sq_exact)
    linf_exact = max(knots)

    return {
        "name": name,
        "num_pieces": n,
        "l1": l1_exact,
        "l2_sq": l2_sq_exact,
        "l2": l2_exact,
        "linf": linf_exact,
        "young_ratio_l2sq_over_linf": l2_sq_exact / (l1_exact * linf_exact),
        "young_holds": l2_sq_exact <= l1_exact * linf_exact + 1e-12,
        "l1_is_one": abs(l1_exact - 1.0) < 1e-12,
    }


def power_law_autoconv_upper(
    x: float, alpha: float, gl_nodes: Sequence[float], gl_weights: Sequence[float]
) -> float:
    """Evaluate (f_alpha * f_alpha)(x) for x in (1, 2) via symmetric Gauss-Legendre quadrature.

    By symmetry of t^(-alpha) * (x - t)^(-alpha) around t = x / 2:
      integral_{x-1}^1 t^(-alpha) * (x - t)^(-alpha) dt
        = 2 * integral_{x-1}^{x/2} t^(-alpha) * (x - t)^(-alpha) dt.
    Using t = (x - 1) + (1 - x/2) * s^4 resolves the near-zero boundary layer
    when x is arbitrarily close to 1.
    """
    if x <= 1.0 or x >= 2.0:
        return 0.0
    a = x - 1.0
    span = 0.5 * x - a  # = 1 - x/2 > 0
    acc = 0.0
    for node, weight in zip(gl_nodes, gl_weights):
        s = 0.5 * (node + 1.0)
        ws = 0.5 * weight
        s3 = s * s * s
        t = a + span * (s3 * s)
        dt_ds = 4.0 * span * s3
        acc += ws * (t ** (-alpha)) * ((x - t) ** (-alpha)) * dt_ds
    return 2.0 * ((1.0 - alpha) ** 2) * acc


def verify_power_law_density(alpha: float, gl_order: int = 64) -> Dict[str, Any]:
    """Analyze singular power-law density f_alpha(x) = (1 - alpha) * x^(-alpha) on (0, 1].

    Exact behavior on (0, 1]:
      (f_alpha * f_alpha)(x) = C_alpha * x^(1 - 2*alpha),
      where C_alpha = (1 - alpha)^2 * B(1 - alpha, 1 - alpha).
    Regime thresholds:
      - f_alpha in L^2               iff alpha < 0.5
      - f_alpha * f_alpha in L^infty iff alpha <= 0.5
      - f_alpha * f_alpha in L^2     iff alpha < 0.75
    """
    if not (0.0 < alpha < 1.0):
        raise ValueError("alpha must lie strictly in (0, 1)")

    c_alpha = ((1.0 - alpha) ** 2) * beta_function(1.0 - alpha, 1.0 - alpha)
    exponent = 1.0 - 2.0 * alpha

    # Exact integral on [0, 1]
    l1_lower = c_alpha / (2.0 - 2.0 * alpha)

    # Gauss-Legendre integration on [1, 2] with substitution x = 1 + u^4
    nodes, weights = gauss_legendre(gl_order)
    g_upper: List[float] = []
    l1_upper = 0.0
    l2_sq_upper = 0.0
    for node, weight in zip(nodes, weights):
        u = 0.5 * (node + 1.0)
        wu = 0.5 * weight
        u3 = u * u * u
        xv = 1.0 + u3 * u
        jac = 4.0 * u3
        gv = power_law_autoconv_upper(xv, alpha, nodes, weights)
        g_upper.append(gv)
        l1_upper += wu * gv * jac
        l2_sq_upper += wu * (gv * gv) * jac
    l1_total = l1_lower + l1_upper

    f_in_l2 = alpha < 0.5
    conv_in_linf = alpha <= 0.5
    conv_in_l2 = alpha < 0.75

    if conv_in_linf:
        linf_val = max(c_alpha, max(g_upper))
    else:
        linf_val = math.inf

    if conv_in_linf and abs(alpha - 0.5) < 1e-12:
        linf_val = math.pi / 4.0

    if conv_in_l2:
        l2_sq_lower = (c_alpha ** 2) / (3.0 - 4.0 * alpha)
        l2_sq_total = l2_sq_lower + l2_sq_upper
        l2_total = math.sqrt(l2_sq_total)
    else:
        l2_sq_total = math.inf
        l2_total = math.inf

    # In ENNReal, x <= infty holds for all x (including x = infty).
    young_holds = True if math.isinf(linf_val) else (l2_sq_total <= l1_total * linf_val + 1e-10)

    return {
        "name": f"power_law_alpha_{alpha:.2f}",
        "alpha": alpha,
        "conv_exponent_near_zero": exponent,
        "c_alpha": c_alpha,
        "f_in_l2": f_in_l2,
        "conv_in_linf": conv_in_linf,
        "conv_in_l2": conv_in_l2,
        "l1": l1_total,
        "l2_sq": l2_sq_total,
        "l2": l2_total,
        "linf": linf_val,
        "young_holds": young_holds,
        "l1_is_one": abs(l1_total - 1.0) < 1e-9,
    }


def preset_step_densities() -> List[Dict[str, Any]]:
    """Evaluate representative piecewise-constant unit-interval densities."""
    decay16 = [((i + 0.35) ** -0.50) for i in range(16)]
    presets = [
        ("step_1_uniform", [1.0]),
        ("step_2_asymmetric", [1.5, 0.5]),
        ("step_2_skewed", [0.2, 1.8]),
        ("step_4_symmetric_l2_improved", [1.45, 0.55, 0.55, 1.45]),
        (
            "step_8_symmetric_l2_improved",
            [1.85, 0.70, 0.70, 0.75, 0.75, 0.70, 0.70, 1.85],
        ),
        ("step_4_decaying_mv_style", [1.80, 1.05, 0.70, 0.45]),
        ("step_16_decaying_cs_style", decay16),
    ]
    return [step_density_exact_norms(name, w) for name, w in presets]


def c2_reference_bounds(step_results: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Compare c(2) reference bounds against 1/sqrt(3) and step-function upper bounds."""
    inv_sqrt3 = 1.0 / math.sqrt(3.0)
    cauchy_schwarz_lb = 1.0 / math.sqrt(2.0)
    green_2001_lb = math.sqrt(4.0 / 7.0)
    uniform_ub = math.sqrt(2.0 / 3.0)
    best_step_l2 = min(item["l2"] for item in step_results)
    best_step_linf = min(item["linf"] for item in step_results)
    return {
        "one_over_sqrt3": inv_sqrt3,
        "cauchy_schwarz_c2_lower": cauchy_schwarz_lb,
        "green_2001_c2_lower_sqrt_4_7": green_2001_lb,
        "best_step_c2_upper": best_step_l2,
        "uniform_c2_upper_sqrt_2_3": uniform_ub,
        "best_step_cinf_upper": best_step_linf,
        "c2_strictly_above_one_over_sqrt3": green_2001_lb > inv_sqrt3 and cauchy_schwarz_lb > inv_sqrt3,
    }


def run_all_verifications() -> Dict[str, Any]:
    """Run all uniform, step-function, and singular power-law verifications."""
    uniform_res = verify_uniform_closed_form()
    step_res = preset_step_densities()
    power_res = [verify_power_law_density(a) for a in (0.25, 0.4, 0.5, 0.6, 0.8)]
    bounds_res = c2_reference_bounds(step_res)
    all_young_ok = (
        uniform_res["young_holds"]
        and all(item["young_holds"] for item in step_res)
        and all(item["young_holds"] for item in power_res)
    )
    all_l1_ok = (
        uniform_res["l1_is_one"]
        and all(item["l1_is_one"] for item in step_res)
        and all(item["l1_is_one"] for item in power_res)
    )
    return {
        "uniform": uniform_res,
        "step_densities": step_res,
        "power_law_densities": power_res,
        "c2_bounds": bounds_res,
        "all_young_bounds_hold": all_young_ok,
        "all_l1_norms_equal_one": all_l1_ok,
    }


def _sanitize_for_json(obj: Any) -> Any:
    if isinstance(obj, float) and math.isinf(obj):
        return "inf"
    if isinstance(obj, dict):
        return {k: _sanitize_for_json(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_sanitize_for_json(v) for v in obj]
    return obj


if __name__ == "__main__":
    report = run_all_verifications()
    print(json.dumps(_sanitize_for_json(report), indent=2))
