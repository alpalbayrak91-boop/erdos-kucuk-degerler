"""Independent verification script for IS-GPT-HAKEM-GPT-FILO-20261205-6B59FE.

Reproduces and verifies:
1. Normalization gap mu_hat - mu = (n - 1 - delta) / (n * (n - 1)) via exact Fraction.
2. Four-group quarter-turn flat saddle (n=72, g=18, adj_deg=17, m=306) Eq. (8) identity.
3. Circulant C_{25,8} (mu = 2/3) twisted-state Hessian spectrum (strictly positive on 1^perp).
4. Weighted K_5 (mu = 1) twisted-state Hessian eigenvalues for 0 < eps < (7 - 3*sqrt(5))/2.
5. Exact rational threshold chain 2/3 < 11/16 < 0.6929077 < 0.717 < 3/4.
"""

from fractions import Fraction
import hashlib
import math
from pathlib import Path


def verify_normalization_gap() -> dict:
    cases = [(4, 2), (25, 16), (72, 51), (100, 71), (1000, 717)]
    max_err = Fraction(0)
    for n, delta in cases:
        mu = Fraction(delta, n - 1)
        mu_hat = Fraction(delta + 1, n)
        expected = Fraction(n - 1 - delta, n * (n - 1))
        diff = (mu_hat - mu) - expected
        assert diff == 0, f"Mismatch for n={n}, delta={delta}"
        assert mu_hat >= mu
        if abs(diff) > max_err:
            max_err = abs(diff)
    return {"cases_checked": len(cases), "exact_zero_error": max_err == 0}


def verify_four_group_eq8() -> dict:
    g, adj_deg = 18, 17
    n = 4 * g
    m = g * adj_deg
    delta = (g - 1) + 2 * adj_deg
    mu = Fraction(delta, n - 1)
    mu_hat = Fraction(delta + 1, n)
    assert n == 72 and m == 306 and delta == 51
    assert mu == Fraction(51, 71)
    assert mu_hat == Fraction(52, 72) == Fraction(13, 18)

    probes = [
        (0.1, 0.2, 0.3),
        (-0.25, 0.17, 0.41),
        (0.5, -0.3, -0.2),
        (0.0007, -0.0005, 0.0009),
    ]
    max_res = 0.0
    for x1, x2, x3 in probes:
        u0 = x1 - x2 + x3
        u1 = x1 + x2 - x3
        u2 = -x1 + x2 + x3
        u3 = -(x1 + x2 + x3)
        lhs = sum(m * (1.0 - math.cos(0.5 * math.pi + u)) for u in (u0, u1, u2, u3)) - 4.0 * m
        rhs = 4.0 * m * math.sin(x1) * math.sin(x2) * math.sin(x3)
        max_res = max(max_res, abs(lhs - rhs))
    assert max_res < 1e-12, f"Eq 8 residual too large: {max_res}"
    return {
        "n": n,
        "m": m,
        "delta": delta,
        "mu": f"{mu.numerator}/{mu.denominator} ({float(mu):.6f})",
        "mu_hat": f"{mu_hat.numerator}/{mu_hat.denominator} ({float(mu_hat):.6f})",
        "eq8_max_res": max_res,
    }


def verify_c25_8_hessian() -> dict:
    n, k = 25, 8
    mu = Fraction(2 * k, n - 1)
    assert mu == Fraction(2, 3)
    eigs = []
    for mode in range(n):
        val = sum(
            2.0 * math.cos(2.0 * math.pi * d / n) * (1.0 - math.cos(2.0 * math.pi * mode * d / n))
            for d in range(1, k + 1)
        )
        eigs.append((mode, val))
    lam0 = eigs[0][1]
    nonzero = [v for m, v in eigs if m != 0]
    lam_min_nz = min(nonzero)
    assert abs(lam0) < 1e-12
    assert lam_min_nz > 0.0, f"Expected positive Hessian on 1^perp, got {lam_min_nz}"
    return {
        "mu": f"{mu.numerator}/{mu.denominator}",
        "lam0": lam0,
        "lam_min_nonzero": lam_min_nz,
        "strictly_locally_stable": lam_min_nz > 0.0,
    }


def verify_weighted_k5() -> dict:
    eps_crit = (7.0 - 3.0 * math.sqrt(5.0)) / 2.0
    eps_test = 0.1
    assert 0.0 < eps_test < eps_crit
    # Direct 5x5 Hessian of V(theta) = sum_{i<j} w_ij (1 - cos(theta_i - theta_j)) at theta_k = 2*pi*k/5
    n = 5
    theta = [2.0 * math.pi * i / n for i in range(n)]
    W = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            dist = min((i - j) % n, (j - i) % n)
            W[i][j] = 1.0 if dist == 1 else eps_test
    # Equilibrium gradient check
    grad = [
        sum(W[i][j] * math.sin(theta[j] - theta[i]) for j in range(n))
        for i in range(n)
    ]
    grad_inf = max(abs(x) for x in grad)
    assert grad_inf < 1e-14
    # Circulant Hessian eigenvalues (exact closed form vs DFT)
    lam1_exact = (3.0 * math.sqrt(5.0) - 5.0) / 4.0 - eps_test * (3.0 * math.sqrt(5.0) + 5.0) / 4.0
    lam2_exact = (math.sqrt(5.0) / 2.0) * (1.0 - eps_test)
    dft_eigs = []
    for mode in range(n):
        val = (
            2.0 * 1.0 * math.cos(2.0 * math.pi / 5.0) * (1.0 - math.cos(2.0 * math.pi * mode / 5.0))
            + 2.0 * eps_test * math.cos(4.0 * math.pi / 5.0) * (1.0 - math.cos(4.0 * math.pi * mode / 5.0))
        )
        dft_eigs.append(val)
    assert abs(dft_eigs[1] - lam1_exact) < 1e-14
    assert abs(dft_eigs[2] - lam2_exact) < 1e-14
    assert lam1_exact > 0.0 and lam2_exact > 0.0
    return {
        "eps_crit": eps_crit,
        "eps_test": eps_test,
        "grad_inf": grad_inf,
        "lam1_exact": lam1_exact,
        "lam2_exact": lam2_exact,
        "stable_nonsync_at_mu_1": (lam1_exact > 0.0 and lam2_exact > 0.0),
    }


def verify_threshold_chain() -> dict:
    c25_8 = Fraction(2, 3)
    canale = Fraction(11, 16)
    okeeffe_lo = Fraction(6929077, 10_000_000)
    okeeffe_hi = Fraction(717, 1000)
    kst = Fraction(3, 4)
    assert c25_8 < canale < okeeffe_lo < okeeffe_hi < kst
    gap = okeeffe_hi - okeeffe_lo
    assert gap == Fraction(240923, 10_000_000)
    return {
        "chain_verified": True,
        "bracket_width": f"{gap.numerator}/{gap.denominator} ({float(gap):.7f})",
    }


def main() -> None:
    res = {
        "normalization_gap": verify_normalization_gap(),
        "four_group_eq8": verify_four_group_eq8(),
        "c25_8_hessian": verify_c25_8_hessian(),
        "weighted_k5": verify_weighted_k5(),
        "threshold_chain": verify_threshold_chain(),
    }
    target = Path("konu12_kesif/k12_20261205_kuramoto_0717_falsify.py")
    if target.exists():
        res["falsify_py_sha256"] = hashlib.sha256(target.read_bytes()).hexdigest()
    for k, v in res.items():
        print(f"{k}: {v}")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
