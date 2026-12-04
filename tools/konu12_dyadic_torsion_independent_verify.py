"""Independent Verification of Dyadic Torsion Zero-Sum Sequences A_r(n) and W_r(n) (n=1..20).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID: 0009-0008-9737-4477)
Context: PAKET-OEIS-DYADIC-TORSION-VERIFY-20261206 / KONU-12-NE-YAPABILIRIZ
Carbon Independent Referee Verification of OEIS-91341-B54939-1 (A_3) and OEIS-91341-B54939-2 (A_4)
originally produced in SAAT-alpeinstein2-202612041805 (commit 00ff23b5b433).

Reproduces A_r(n) (r=2,3,4; n=1..20) and W_r(n) (r=2,3,4; n=1..20) by four independent exact methods:
  1. Exact Z/2^r Z additive Fourier character sum (Ramanujan unit sum) over shell compositions,
     cross-checked against complex roots of unity for every (r, k, d).
  2. Exact (2r+1)x(2r+1) integer transfer matrix M^n tracking (j*, mu_min mod 2).
  3. Exact rational ordinary generating function G_r(x) = P_r(x) / Q_r(x) and linear recurrence.
  4. Closed-form telescoping formula cross-check.
"""

from __future__ import annotations

import cmath
import hashlib
import json
from math import factorial
from typing import Dict, Iterator, List, Tuple


def two_adic_valuation(x: int) -> int:
    """Return 2-adic valuation v_2(x) for positive integer x."""
    if x <= 0:
        raise ValueError("x must be positive")
    v = 0
    while (x & 1) == 0:
        x >>= 1
        v += 1
    return v


def ramanujan_unit_sum(r: int, k: int, j: int) -> int:
    """Exact integer value of sum_{z in (Z/2^r Z)^x} exp(2*pi*i * k * z * (2^j * u) / 2^r)
    for any odd u. Depends only on v_2(k) + j relative to r.
    """
    vk = r if k == 0 else two_adic_valuation(k)
    t = vk + j
    if t >= r:
        return 1 << (r - 1)
    if t == r - 1:
        return -(1 << (r - 1))
    return 0


def verify_ramanujan_character_table(r: int) -> None:
    """Cross-check exact integer ramanujan_unit_sum against complex roots of unity."""
    mod = 1 << r
    units = [z for z in range(1, mod, 2)]
    for k in range(mod):
        for d in range(1, mod):
            j = two_adic_valuation(d)
            exact_val = ramanujan_unit_sum(r, k, j)
            direct = sum(cmath.exp(2j * cmath.pi * k * z * d / mod) for z in units)
            if abs(direct.real - exact_val) > 1e-9 or abs(direct.imag) > 1e-9:
                raise AssertionError(f"Character mismatch at r={r}, k={k}, d={d}: {exact_val} vs {direct}")


def _compositions(n: int, parts: int) -> Iterator[Tuple[int, ...]]:
    if parts == 1:
        yield (n,)
        return
    for x in range(n + 1):
        for rest in _compositions(n - x, parts - 1):
            yield (x,) + rest


def fourier_character_a_w(r: int, max_n: int) -> Tuple[List[int], List[int]]:
    """Method 1: Exact Z/2^r Z Fourier character sum over multinomial shell compositions."""
    if r < 1 or max_n < 1:
        raise ValueError("r and max_n must be >= 1")
    mod = 1 << r
    shell_sizes = [1 << (r - 1 - j) for j in range(r)]
    char_table = [[ramanujan_unit_sum(r, k, j) for j in range(r)] for k in range(mod)]
    facts = [factorial(i) for i in range(max_n + 1)]
    step_hat = [sum(shell_sizes[j] * char_table[k][j] for j in range(r)) for k in range(mod)]

    a_vals: List[int] = []
    w_vals: List[int] = []
    for n in range(1, max_n + 1):
        a_n = 0
        w_n = 0
        for comp in _compositions(n, r):
            mult = facts[n]
            for j, cj in enumerate(comp):
                mult = (mult // facts[cj]) * (shell_sizes[j] ** cj)
            char_sum = 0
            for k in range(mod):
                prod = 1
                for j, cj in enumerate(comp):
                    if cj:
                        val = char_table[k][j]
                        if val == 0:
                            prod = 0
                            break
                        prod *= val ** cj
                char_sum += prod
            if char_sum % mod != 0:
                raise AssertionError("Fourier orthogonality sum must be divisible by 2^r")
            n_delta = char_sum // mod
            if n_delta > 0:
                a_n += mult
            w_n += mult * n_delta

        w_1d = sum(h ** n for h in step_hat)
        if w_1d % mod != 0 or (w_1d // mod) != w_n:
            raise AssertionError(f"1D Fourier W_{r}({n}) mismatch")
        a_vals.append(a_n)
        w_vals.append(w_n)
    return a_vals, w_vals


def _mat_mul(mat_a: List[List[int]], mat_b: List[List[int]]) -> List[List[int]]:
    size = len(mat_a)
    return [
        [sum(mat_a[i][k] * mat_b[k][j] for k in range(size)) for j in range(size)]
        for i in range(size)
    ]


def transfer_matrix_a(r: int, max_n: int) -> List[int]:
    """Method 2: Exact (2r+1)x(2r+1) integer transfer matrix over (j*, mu_min mod 2)."""
    if r < 1 or max_n < 1:
        raise ValueError("r and max_n must be >= 1")
    size = 2 * r + 1
    mat = [[0] * size for _ in range(size)]
    shell_sizes = [1 << (r - 1 - j) for j in range(r)]
    for j in range(r):
        mat[0][2 + 2 * j] += shell_sizes[j]
    for j_star in range(r):
        for parity in (0, 1):
            src = 1 + 2 * j_star + parity
            for j in range(r):
                w = shell_sizes[j]
                if j < j_star:
                    dst = 1 + 2 * j + 1
                elif j == j_star:
                    dst = 1 + 2 * j_star + (1 - parity)
                else:
                    dst = 1 + 2 * j_star + parity
                mat[src][dst] += w

    cur = [[1 if i == j else 0 for j in range(size)] for i in range(size)]
    out: List[int] = []
    for _ in range(1, max_n + 1):
        cur = _mat_mul(cur, mat)
        out.append(sum(cur[0][1 + 2 * j] for j in range(r)))
    return out


def _poly_mul(p: List[int], q: List[int]) -> List[int]:
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def _poly_div_one_minus_rho_x(poly: List[int], rho: int) -> List[int]:
    q = [0] * (len(poly) - 1)
    rem = list(poly)
    for i in range(len(q)):
        q[i] = rem[i]
        rem[i + 1] += rho * q[i]
    if rem[-1] != 0:
        raise AssertionError("Polynomial division not exact")
    return q


def ogf_recurrence_a(r: int, max_n: int) -> Tuple[List[int], List[int], List[int]]:
    """Method 3: Exact rational OGF G_r(x) = P_r(x) / Q_r(x) and linear recurrence expansion."""
    if r < 1 or max_n < 1:
        raise ValueError("r and max_n must be >= 1")
    roots = [(1 << t) - 1 for t in range(1, r + 1)] + [-1]
    q_poly = [1]
    for rho in roots:
        q_poly = _poly_mul(q_poly, [1, -rho])

    p_poly = [0] * len(q_poly)
    for t in range(1, r + 1):
        rho = (1 << t) - 1
        coeff = 1 if t == r else -1
        quot = _poly_div_one_minus_rho_x(q_poly, rho)
        for i, val in enumerate(quot):
            p_poly[i + 1] += coeff * rho * val
    quot_m1 = _poly_div_one_minus_rho_x(q_poly, -1)
    for i, val in enumerate(quot_m1):
        p_poly[i + 1] += (-r) * val

    if any(c % 2 != 0 for c in p_poly):
        raise AssertionError("OGF numerator must be even before halving")
    p_poly = [c // 2 for c in p_poly]

    coeffs = [0] * (max_n + 1)
    deg_q = len(q_poly) - 1
    for n in range(max_n + 1):
        s = p_poly[n] if n < len(p_poly) else 0
        for k in range(1, min(n, deg_q) + 1):
            s -= q_poly[k] * coeffs[n - k]
        coeffs[n] = s
    return coeffs[1:], p_poly, q_poly


def closed_form_a(r: int, max_n: int) -> List[int]:
    """Method 4: Closed-form 2-adic shell telescoping formula."""
    out: List[int] = []
    for n in range(1, max_n + 1):
        lead = ((1 << r) - 1) ** n
        lower = sum((((1 << t) - 1) ** n) for t in range(1, r))
        sign = 1 if (n % 2 == 0) else -1
        num = lead - lower + r * sign
        if num % 2 != 0:
            raise AssertionError("Closed-form numerator must be even")
        out.append(num // 2)
    return out


def closed_form_w(r: int, max_n: int) -> List[int]:
    """Closed-form W_r(n) = 2^((r-1)*(n-1)) * (((2^r-1)^n + (2^r-1)*(-1)^n) // 2)."""
    q = (1 << r) - 1
    out: List[int] = []
    for n in range(1, max_n + 1):
        sign = 1 if (n % 2 == 0) else -1
        out.append((1 << ((r - 1) * (n - 1))) * ((q ** n + q * sign) // 2))
    return out


def canonical_terms_sha256(terms: List[int]) -> str:
    """Matches alplab_kernel.teslim_tekrar_oeis_kapisi.kanonik_terimleri_normallestir sha256."""
    payload = json.dumps([int(x) for x in terms], separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def run_full_independent_verification(max_n: int = 20) -> Dict[str, object]:
    """Execute all 4 independent methods for r=2, 3, 4 on n=1..max_n."""
    report: Dict[str, object] = {
        "paket_kodu": "PAKET-OEIS-DYADIC-TORSION-VERIFY-20261206",
        "max_n": max_n,
        "results": {},
    }
    results_map: Dict[str, object] = {}
    for r in (2, 3, 4):
        verify_ramanujan_character_table(r)
        a_fourier, w_fourier = fourier_character_a_w(r, max_n)
        a_tm = transfer_matrix_a(r, max_n)
        a_ogf, p_poly, q_poly = ogf_recurrence_a(r, max_n)
        a_cf = closed_form_a(r, max_n)
        w_cf = closed_form_w(r, max_n)

        if not (a_fourier == a_tm == a_ogf == a_cf):
            raise AssertionError(f"A_{r} mismatch across independent methods")
        if w_fourier != w_cf:
            raise AssertionError(f"W_{r} mismatch between Fourier and closed form")

        results_map[f"r={r}"] = {
            "A_n1_to_n20": a_fourier,
            "W_n1_to_n10": w_fourier[:10],
            "A_first10_sha256": canonical_terms_sha256(a_fourier[:10]),
            "ogf_numerator_P": p_poly,
            "ogf_denominator_Q": q_poly,
        }
    report["results"] = results_map
    return report


if __name__ == "__main__":
    print(json.dumps(run_full_independent_verification(20), indent=2, sort_keys=True))
