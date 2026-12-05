"""Clean-room COI=0 Carbon multi-engine verifier for K(M_{2n}) numerators/denominators.

Package: HAKEM-CARBON-MOBIUS-KEMENY-20261207
Referee account: fsporkulubu9@gmail.com (COI=0 vs producer hortazork@gmail.com and Neon veira8897@gmail.com)

Independent verification engines (zero shared logic with producer Gauss-Jordan (L+J)^(-1)
or Neon MFPT (I - P_red)m = 1):
  1. Engine A (Pure-Integer Faddeev-LeVerrier): Exact integer characteristic polynomial
     det(xI - L) of the 2n x 2n combinatorial Laplacian of the two-rail twisted Mobius
     ladder M_{2n} and dihedral prism Y_n; extracts K(G) = -3 * c_2 / c_1.
  2. Engine B (Pure-Integer Bareiss Spanning-Tree & 2-Forest Minors): Verifies exact
     labeled graph identity M_{2n} == C_{2n}(1, n) and computes grounded Laplacian
     determinant tau(M_{2n}) = det(L_0) and all (2n-2)x(2n-2) 2-forest minors via
     fraction-free Bareiss integer elimination: K(M_{2n}) = (3 / (2*tau)) * sum_i det(L_{0,-i}).
  3. Engine C (Symbolic Quotient-Ring Polynomial XGCD): Computes spectral resolvent traces
     directly in Q[z]/(z^n + 1) and Q[z]/(1 + z + ... + z^{n-1}) via polynomial Extended
     Euclidean Algorithm without matrices or Chebyshev recurrences.
  4. Exact Reduced Denominator & Mod-6 Cancellation Law verification up to n = 30.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from math import gcd
from typing import Dict, List, Sequence, Tuple

CLAIMED_NUM_N3_13: Tuple[int, ...] = (
    9, 201, 227, 725, 1481, 8799, 945, 24189, 45139, 249353, 226987,
)
CLAIMED_NUM_N14_20: Tuple[int, ...] = (
    613857, 365787, 5841279, 5148017, 13530929, 23584139, 122730633,
)
CLAIMED_DEN_N3_13: Tuple[int, ...] = (
    2, 28, 22, 52, 82, 388, 34, 724, 1142, 5404, 4262,
)
CLAIMED_DEN_N14_20: Tuple[int, ...] = (
    10084, 5302, 75268, 59362, 140452, 221542, 1048348,
)

CLAIMED_NUM_ALL: Tuple[int, ...] = CLAIMED_NUM_N3_13 + CLAIMED_NUM_N14_20
CLAIMED_DEN_ALL: Tuple[int, ...] = CLAIMED_DEN_N3_13 + CLAIMED_DEN_N14_20


def build_two_rail_mobius_adjacency(n: int) -> List[List[int]]:
    """Two-rail ladder on 2n vertices with twisted end-closure."""
    if n < 3:
        raise ValueError("n must be >= 3")
    size = 2 * n
    adj = [[0] * size for _ in range(size)]

    def add_edge(u: int, v: int) -> None:
        adj[u][v] = 1
        adj[v][u] = 1

    for i in range(n):
        add_edge(i, n + i)  # rungs
    for i in range(n - 1):
        add_edge(i, i + 1)          # rail 0
        add_edge(n + i, n + i + 1)  # rail 1
    add_edge(n - 1, n)        # twist 1
    add_edge(2 * n - 1, 0)    # twist 2
    return adj


def build_two_rail_prism_adjacency(n: int) -> List[List[int]]:
    """Untwisted dihedral prism Y_n = C_n box K_2 on 2n vertices."""
    if n < 3:
        raise ValueError("n must be >= 3")
    size = 2 * n
    adj = [[0] * size for _ in range(size)]

    def add_edge(u: int, v: int) -> None:
        adj[u][v] = 1
        adj[v][u] = 1

    for i in range(n):
        add_edge(i, n + i)
        add_edge(i, (i + 1) % n)
        add_edge(n + i, n + ((i + 1) % n))
    return adj


def build_circulant_mobius_adjacency(n: int) -> List[List[int]]:
    """Abelian Cayley circulant C_{2n}(1, n) on Z_{2n}."""
    size = 2 * n
    adj = [[0] * size for _ in range(size)]
    for u in range(size):
        for step in (1, size - 1, n):
            adj[u][(u + step) % size] = 1
    return adj


def laplacian_from_adjacency(adj: Sequence[Sequence[int]]) -> List[List[int]]:
    size = len(adj)
    lap = [[0] * size for _ in range(size)]
    for i in range(size):
        deg = sum(adj[i])
        for j in range(size):
            lap[i][j] = deg if i == j else -adj[i][j]
    return lap


def _int_mat_mul(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]]) -> List[List[int]]:
    size = len(a)
    out = [[0] * size for _ in range(size)]
    for i in range(size):
        row_a = a[i]
        row_o = out[i]
        for k in range(size):
            aik = row_a[k]
            if aik:
                row_b = b[k]
                for j in range(size):
                    row_o[j] += aik * row_b[j]
    return out


def kemeny_engine_a_faddeev_leverrier(adj: Sequence[Sequence[int]]) -> Tuple[Fraction, int]:
    """Pure-integer Faddeev-LeVerrier characteristic polynomial of Laplacian L.

    Returns (K(G), spanning_tree_count_tau).
    """
    lap = laplacian_from_adjacency(adj)
    size = len(lap)
    coeffs = [0] * (size + 1)
    coeffs[size] = 1
    mat_m = [[1 if i == j else 0 for j in range(size)] for i in range(size)]
    for k in range(1, size + 1):
        if k == 1:
            mat_p = [row[:] for row in lap]
        else:
            c_prev = coeffs[size - k + 1]
            for i in range(size):
                for j in range(size):
                    mat_m[i][j] = mat_p[i][j] + (c_prev if i == j else 0)
            mat_p = _int_mat_mul(lap, mat_m)
        tr = sum(mat_p[i][i] for i in range(size))
        if tr % k != 0:
            raise ArithmeticError(f"Non-exact integer trace division at k={k}")
        coeffs[size - k] = -(tr // k)

    if coeffs[0] != 0 or coeffs[1] == 0:
        raise ArithmeticError("Graph is disconnected or degenerate")
    sign = -1 if (size - 1) % 2 == 1 else 1
    c1_abs = sign * coeffs[1]
    if c1_abs % size != 0:
        raise ArithmeticError("Kirchhoff spanning-tree divisibility violated")
    tau = c1_abs // size
    return Fraction(-3 * coeffs[2], coeffs[1]), tau


def bareiss_det_int(mat: Sequence[Sequence[int]]) -> int:
    """Exact fraction-free Bareiss determinant over Z."""
    n = len(mat)
    if n == 0:
        return 1
    a = [list(row) for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap_row = -1
            for r in range(k + 1, n):
                if a[r][k] != 0:
                    swap_row = r
                    break
            if swap_row == -1:
                return 0
            a[k], a[swap_row] = a[swap_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = a[i][j] * pivot - a[i][k] * a[k][j]
                if num % prev_pivot != 0:
                    raise ArithmeticError("Bareiss exactness violated")
                a[i][j] = num // prev_pivot
        prev_pivot = pivot
    return sign * a[n - 1][n - 1]


def kemeny_engine_b_bareiss_minors(n: int) -> Tuple[Fraction, int]:
    """Grounded Laplacian Bareiss spanning-tree & 2-forest principal minors on C_{2n}(1, n)."""
    adj_circ = build_circulant_mobius_adjacency(n)
    adj_rail = build_two_rail_mobius_adjacency(n)
    if adj_circ != adj_rail:
        raise AssertionError(f"Labeled adjacency mismatch at n={n}")
    lap = laplacian_from_adjacency(adj_circ)
    # Ground vertex 0
    lap0 = [row[1:] for row in lap[1:]]
    tau = bareiss_det_int(lap0)
    m_len = len(lap0)
    forest_sum = 0
    for idx in range(m_len):
        minor = [
            [lap0[r][c] for c in range(m_len) if c != idx]
            for r in range(m_len) if r != idx
        ]
        forest_sum += bareiss_det_int(minor)
    return Fraction(3 * forest_sum, 2 * tau), tau


def _poly_trim(p: List[Fraction]) -> List[Fraction]:
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def _poly_sub(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    ln = max(len(a), len(b))
    out = [
        (a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0))
        for i in range(ln)
    ]
    return _poly_trim(out)


def _poly_mul(a: Sequence[Fraction], b: Sequence[Fraction]) -> List[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return _poly_trim(out)


def _poly_divmod(a: Sequence[Fraction], b: Sequence[Fraction]) -> Tuple[List[Fraction], List[Fraction]]:
    rem = _poly_trim(list(a))
    den = _poly_trim(list(b))
    if len(den) == 1 and den[0] == 0:
        raise ZeroDivisionError("Zero polynomial divisor")
    if len(rem) < len(den):
        return [Fraction(0)], rem
    quot = [Fraction(0)] * (len(rem) - len(den) + 1)
    lead_b = den[-1]
    while len(rem) >= len(den) and not (len(rem) == 1 and rem[0] == 0):
        deg_diff = len(rem) - len(den)
        coeff = rem[-1] / lead_b
        quot[deg_diff] = coeff
        for i, bi in enumerate(den):
            rem[deg_diff + i] -= coeff * bi
        rem = _poly_trim(rem)
    return _poly_trim(quot), rem


def _poly_inv_mod(a: Sequence[Fraction], mod_p: Sequence[Fraction]) -> List[Fraction]:
    """Extended Euclidean inverse of a(z) modulo mod_p(z) over Q[z]."""
    r0, r1 = _poly_trim(list(mod_p)), _poly_trim(list(a))
    t0, t1 = [Fraction(0)], [Fraction(1)]
    while not (len(r1) == 1 and r1[0] == 0):
        q, r2 = _poly_divmod(r0, r1)
        t2 = _poly_sub(t0, _poly_mul(q, t1))
        r0, r1 = r1, r2
        t0, t1 = t1, t2
    if len(r0) != 1 or r0[0] == 0:
        raise ArithmeticError("Polynomials are not coprime")
    scale = r0[0]
    inv = [c / scale for c in t0]
    _, rem = _poly_divmod(inv, mod_p)
    return rem


def kemeny_engine_c_quotient_ring_xgcd(n: int) -> Tuple[Fraction, Fraction]:
    """Symbolic quotient-ring polynomial XGCD computation of (K(M_{2n}), K(Y_n))."""
    f0, f1 = Fraction(0), Fraction(1)
    # Even / untwisted cycle modes: M_even(z) = 1 + z + ... + z^{n-1}
    m_even = [f1] * n
    a_even = [-f1, Fraction(2), -f1]  # -1 + 2z - z^2
    inv_even = _poly_inv_mod(a_even, m_even)
    _, r_even = _poly_divmod(_poly_mul([f0, f1], inv_even), m_even)
    r0_e = r_even[0] if len(r_even) > 0 else f0
    tail_e = sum(r_even[1:], start=f0)
    sum_inv_even = Fraction(n - 1) * r0_e - tail_e

    # Odd Mobius modes: M_odd(z) = 1 + z^n
    m_odd = [f1] + [f0] * (n - 1) + [f1]
    a_odd = [-f1, Fraction(4), -f1]  # -1 + 4z - z^2
    inv_odd = _poly_inv_mod(a_odd, m_odd)
    _, r_odd = _poly_divmod(_poly_mul([f0, f1], inv_odd), m_odd)
    q0_odd = r_odd[0] if len(r_odd) > 0 else f0
    sum_inv_odd = Fraction(n) * q0_odd

    # Untwisted prism antisymmetric modes: M_prism(z) = -1 + z^n
    m_prism = [-f1] + [f0] * (n - 1) + [f1]
    inv_prism = _poly_inv_mod(a_odd, m_prism)
    _, r_prism = _poly_divmod(_poly_mul([f0, f1], inv_prism), m_prism)
    q0_prism = r_prism[0] if len(r_prism) > 0 else f0
    sum_inv_prism = Fraction(n) * q0_prism

    k_mobius = Fraction(3) * (sum_inv_even + sum_inv_odd)
    k_prism = Fraction(3) * (sum_inv_even + sum_inv_prism)
    return k_mobius, k_prism


def chebyshev_tu_at_2(max_n: int) -> Tuple[List[int], List[int]]:
    """Returns (T[0..max_n], U_prev[0..max_n]) where U_prev[n] = U_{n-1}(2) for n>=1."""
    t_vals = [1]
    u_prev = [0]
    for _ in range(max_n):
        t_cur, u_cur = t_vals[-1], u_prev[-1]
        t_vals.append(2 * t_cur + 3 * u_cur)
        u_prev.append(t_cur + 2 * u_cur)
    return t_vals, u_prev


def exact_reduced_denominator_law(n: int, t_vals: Sequence[int], u_prev: Sequence[int]) -> int:
    """Closed-form arithmetic formula for the reduced denominator of K(M_{2n})."""
    if n % 2 == 0:
        m = n // 2
        tm = t_vals[m]
        g = gcd(m, tm)
        return (4 * tm) // g if (n % 4 == 0) else (2 * tm) // g
    m = (n - 1) // 2
    # U_m(2) = u_prev[m + 1], U_{m-1}(2) = u_prev[m]
    diff_u = u_prev[m + 1] - u_prev[m]
    return (2 * diff_u) // gcd(n, diff_u)


def run_verification() -> Dict[str, object]:
    t_vals, u_prev = chebyshev_tu_at_2(32)
    nums_computed: List[int] = []
    dens_computed: List[int] = []

    for n in range(3, 31):
        k_mob_c, k_pri_c = kemeny_engine_c_quotient_ring_xgcd(n)
        # Verify universal Kemeny gap K(M_{2n}) - K(Y_n) = -n / U_{n-1}(2)
        expected_gap = Fraction(-n, u_prev[n])
        assert k_mob_c - k_pri_c == expected_gap, f"Gap mismatch at n={n}"

        # Cross-check with Engine A (Faddeev-LeVerrier) for n = 3..16
        if n <= 16:
            k_mob_a, tau_mob_a = kemeny_engine_a_faddeev_leverrier(
                build_two_rail_mobius_adjacency(n)
            )
            k_pri_a, _ = kemeny_engine_a_faddeev_leverrier(
                build_two_rail_prism_adjacency(n)
            )
            assert k_mob_a == k_mob_c, f"Engine A vs C Mobius mismatch at n={n}"
            assert k_pri_a == k_pri_c, f"Engine A vs C Prism mismatch at n={n}"
            assert tau_mob_a == n * (t_vals[n] + 1), f"Spanning tree count mismatch at n={n}"

        # Cross-check with Engine B (Bareiss minors) for n = 3..13
        if n <= 13:
            k_mob_b, tau_mob_b = kemeny_engine_b_bareiss_minors(n)
            assert k_mob_b == k_mob_c, f"Engine B vs C Mobius mismatch at n={n}"
            assert tau_mob_b == n * (t_vals[n] + 1), f"Bareiss tau mismatch at n={n}"

        # Verify exact reduced denominator law and mod-6 cancellation
        den_law = exact_reduced_denominator_law(n, t_vals, u_prev)
        assert k_mob_c.denominator == den_law, f"Denominator law mismatch at n={n}"
        if n % 6 == 3:
            m = (n - 1) // 2
            diff_u = u_prev[m + 1] - u_prev[m]
            assert gcd(n, diff_u) % 3 == 0, f"Expected 3-cancellation at n={n}"

        if 3 <= n <= 20:
            nums_computed.append(k_mob_c.numerator)
            dens_computed.append(k_mob_c.denominator)

    assert tuple(nums_computed) == CLAIMED_NUM_ALL, "Numerator sequence mismatch"
    assert tuple(dens_computed) == CLAIMED_DEN_ALL, "Denominator sequence mismatch"

    num_csv = ",".join(str(x) for x in nums_computed)
    den_csv = ",".join(str(x) for x in dens_computed)
    return {
        "status": "ALL_CARBON_COI0_CHECKS_PASSED",
        "n_verified_xgcd_and_law": "3..30",
        "n_verified_faddeev_leverrier": "3..16",
        "n_verified_bareiss_minors": "3..13",
        "numerators_n3_20": nums_computed,
        "denominators_n3_20": dens_computed,
        "num_sha256_json": hashlib.sha256(json.dumps(nums_computed).encode()).hexdigest(),
        "den_sha256_json": hashlib.sha256(json.dumps(dens_computed).encode()).hexdigest(),
        "num_csv": num_csv,
        "den_csv": den_csv,
    }


if __name__ == "__main__":
    print(json.dumps(run_verification(), indent=2))
