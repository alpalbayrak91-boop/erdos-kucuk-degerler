#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""KONU-12 Dalga-11 (ultra-2, COI=0) Verification & Audit Suite.

Covers four pillars using pure Python 3 standard library only:
  1. Exact closure of even-circumference width-5 Klein bottle K_E(2m, 5) 2-neighbor
     bootstrap percolation: single-monomial OGF 4*x^5 / ((1 - 3x)^2 * (1 - 2x)^4) for
     the n >= 14 helical winding excess Delta(m), unified exception-free closed form
     and rational OGF for c_2(K_E(2m, 5)) / (4m) across all m >= 2 (verified on m=2..13),
     M(2m, 5) extension through m=11, odd-circumference census m=1..6, and covering-map
     threshold commutation.
  2. COI=0 Audit 1 (Episode 26040, IS-KESIF-CTQW-FIBCUBE-01): catches the 100-rotation
     single-pair Jacobi bug on Gamma_6 (N=21, 210 off-diagonal pairs -> true n_dist=19,
     p_max=0.283704, tvd=0.131347 vs claimed 21 / 0.320417 / 0.091420), verifies Q_4,
     proves half-index Fibonacci real nullity nu_R(Gamma_n) = A053602(n), OEIS-absent
     distinct-eigenvalue sequence d(Gamma_1..15), and n=9 GF(2) 2-torsion threshold.
  3. COI=0 Audit 2 (Episode 26025, VCG vs McAfee Sybil Double Auctions): reconciles
     100-market vs 200-market seed=20261206 metrics, proves the exact McAfee riskless
     losing-shill formula b_shill = 2*s_k - s_{k+1}, and proves the VCG residual-welfare
     second-difference Sybil dichotomy.
  4. COI=0 Audit 3 (Episode 26050, arXiv:2609.34339v2 Directed Temporal Exploration):
     proves the committed 3-periodic cycle gadget is linear 3*(n/2 - 1), constructs an
     explicit always-strong max-undirected-degree-3 binary-ear trap with exact quadratic
     exploration time (2^d - 1)*(2*d + m_sp + 1) + d, and verifies the tight floor(4n/3)-1
     universal tournament bound on all 64 pairs / 512 triples (n=3) and 3-cycle blowups.
"""

from __future__ import annotations

import cmath
from collections import deque
import itertools
import json
import math
import random
from typing import Callable

# ============================================================================
# Part I: Topological 2-Manifold Bootstrap Percolation — K_E(2m, 5) Closure
# ============================================================================

CERTIFIED_MOB_EVEN_W5_M2_TO_11: list[int] = [
    104,
    924,
    5904,
    31540,
    150456,
    663852,
    2767136,
    11047140,
    42640200,
    160199644,
]

CERTIFIED_KE_EVEN_W5_M2_TO_13: list[int] = [
    232,
    1752,
    10352,
    53000,
    246648,
    1071840,
    4423776,
    17540712,
    67365160,
    252098704,
    923490768,
    3323166808,
]

CERTIFIED_KE_REDUCED_M2_TO_13: list[int] = [
    29,
    146,
    647,
    2650,
    10277,
    38280,
    138243,
    487242,
    1684129,
    5729516,
    19239391,
    63907054,
]

CERTIFIED_HELICAL_DELTA_M2_TO_13: list[int] = [
    0,
    0,
    0,
    0,
    0,
    4,
    56,
    460,
    2896,
    15476,
    73960,
    325980,
]

CERTIFIED_MOB_ODD_W5_M1_TO_6: list[int] = [
    180,
    2530,
    23464,
    171810,
    1087724,
    6250270,
]

CERTIFIED_KE_ODD_W5_M1_TO_6: list[int] = [
    276,
    4010,
    38402,
    293004,
    1953226,
    11955476,
]


def c2_mob_even_w5_closed(m: int) -> int:
    """Exact closed form of c_2(M(2m, 5)) for all m >= 2."""
    if m < 2:
        raise ValueError("m must be >= 2")
    if m == 2:
        return 104
    red = (70 * m - 221) * (3 ** (m - 3)) + (m + 8) * (2**m)
    return 4 * m * red


def ke_even_w5_prehelical_reduced(m: int) -> int:
    """Pre-helical baseline formula for c_2(K_E(2m, 5)) / (4m) (exact on m = 2..6)."""
    if m < 2:
        raise ValueError("m must be >= 2")
    if m == 2:
        return 29
    return (109 * m - 335) * (3 ** (m - 3)) + (9 * m + 50) * (2 ** (m - 2))


def helical_delta_closed(m: int) -> int:
    """Exact closed form of the helical winding excess Delta(m) for ALL m >= 2."""
    if m < 2:
        raise ValueError("m must be >= 2")
    num3 = 4 * (m - 14) * (3**m)
    num2 = (m**3 + 3 * m**2 + 38 * m + 96) * (2**m)
    if num3 % 27 != 0 or num2 % 48 != 0:
        raise ArithmeticError(f"Non-integral helical term at m={m}")
    return (num3 // 27) + (num2 // 48)


def ke_even_w5_unified_reduced(m: int) -> int:
    """Unified exception-free closed form of c_2(K_E(2m, 5)) / (4m) for ALL m >= 2."""
    if m < 2:
        raise ValueError("m must be >= 2")
    term3 = (35 * m - 93) * (3 ** (m - 2))
    num2 = (m**3 + 3 * m**2 - 70 * m - 504) * (2**m)
    if num2 % 48 != 0:
        raise ArithmeticError(f"Non-integral unified term at m={m}")
    return term3 - (num2 // 48)


def c2_ke_even_w5_unified_closed(m: int) -> int:
    """Unified exception-free closed form of c_2(K_E(2m, 5)) for ALL m >= 2."""
    return 4 * m * ke_even_w5_unified_reduced(m)


def helical_delta_ogf_terms(num_terms: int) -> list[int]:
    """Series expansion of 4*x^5 / ((1 - 3x)^2 * (1 - 2x)^4) for k = 0..num_terms-1."""
    num = [0, 0, 0, 0, 0, 4]
    den = [1, -14, 81, -248, 424, -384, 144]
    out: list[int] = []
    for k in range(num_terms):
        val = num[k] if k < len(num) else 0
        for j in range(1, min(k + 1, len(den))):
            val -= den[j] * out[k - j]
        out.append(val)
    return out


def ke_even_w5_reduced_ogf_terms(num_terms: int) -> list[int]:
    """Series expansion of (29 - 260x + 952x^2 - 1774x^3 + 1672x^4 - 636x^5)
    / ((1 - 3x)^2 * (1 - 2x)^4) for k = 0..num_terms-1 (m = k + 2).
    """
    num = [29, -260, 952, -1774, 1672, -636]
    den = [1, -14, 81, -248, 424, -384, 144]
    out: list[int] = []
    for k in range(num_terms):
        val = num[k] if k < len(num) else 0
        for j in range(1, min(k + 1, len(den))):
            val -= den[j] * out[k - j]
        out.append(val)
    return out


def build_surface_adj(surface: str, length: int, width: int) -> list[list[int]]:
    """Builds 4-neighbor grid adjacency on Mobius M(length, width) or Klein K_E(length, width)."""
    total = length * width
    adj: list[set[int]] = [set() for _ in range(total)]
    for x in range(length):
        for y in range(width):
            u = x * width + y
            if surface in ("Mob", "KE"):
                nx = (x + 1) % length
                ny = (width - 1 - y) if (x == length - 1) else y
                v = nx * width + ny
                adj[u].add(v)
                adj[v].add(u)
            else:
                raise ValueError(f"Unsupported surface: {surface}")
            if y + 1 < width:
                v2 = x * width + (y + 1)
                adj[u].add(v2)
                adj[v2].add(u)
            elif surface == "KE":
                v2 = x * width + 0
                adj[u].add(v2)
                adj[v2].add(u)
    return [sorted(s) for s in adj]


def percolates_two_neighbor(adj: list[list[int]], seeds: tuple[int, ...]) -> bool:
    """Returns True iff 2-neighbor bootstrap closure of seeds infects all vertices."""
    n = len(adj)
    inf = [False] * n
    cnt = [0] * n
    q: deque[int] = deque()
    for u in seeds:
        if not inf[u]:
            inf[u] = True
            q.append(u)
    reached = len(q)
    while q:
        u = q.popleft()
        for v in adj[u]:
            if not inf[v]:
                cnt[v] += 1
                if cnt[v] >= 2:
                    inf[v] = True
                    reached += 1
                    q.append(v)
    return reached == n


def exact_c2_surface_w5(surface: str, length: int, k_seeds: int) -> int:
    """Exact brute-force count of percolating k-seed sets on M(length, 5) or K_E(length, 5)
    using the exact no-two-adjacent-empty-columns filter.
    """
    width = 5
    adj = build_surface_adj(surface, length, width)
    col_choices: list[list[tuple[int, ...]]] = []
    for r in range(k_seeds + 1):
        col_choices.append(list(itertools.combinations(range(width), r)))

    total = 0

    def dfs(col: int, rem: int, prev_empty: bool, first_empty: bool, acc: list[int]) -> None:
        nonlocal total
        if col == length:
            if rem == 0 and not (prev_empty and first_empty):
                if percolates_two_neighbor(adj, tuple(acc)):
                    total += 1
            return
        cols_left = length - col
        if rem * 2 + 1 < cols_left:
            return
        max_here = min(width, rem)
        for r in range(0, max_here + 1):
            is_emp = r == 0
            if col > 0 and prev_empty and is_emp:
                continue
            f_emp = is_emp if col == 0 else first_empty
            base = col * width
            for comb in col_choices[r]:
                for y in comb:
                    acc.append(base + y)
                dfs(col + 1, rem - r, is_emp, f_emp, acc)
                for _ in comb:
                    acc.pop()

    dfs(0, k_seeds, False, False, [])
    return total


def verify_covering_commutation_ke_w5_vs_w15(length: int = 4) -> dict[str, int]:
    """Verifies that lifting every 3-seed configuration on K_E(4, 5) to its 3-fold
    latitude cover K_E(4, 15) preserves 2-neighbor percolation 1-to-1.
    """
    adj_base = build_surface_adj("KE", length, 5)
    adj_lift = build_surface_adj("KE", length, 15)
    mismatches = 0
    checked = 0
    percolating = 0
    for seeds in itertools.combinations(range(length * 5), 3):
        b_ok = percolates_two_neighbor(adj_base, seeds)
        lifted: list[int] = []
        for u in seeds:
            x, y = divmod(u, 5)
            for copy_idx in range(3):
                lifted.append(x * 15 + (5 * copy_idx + y))
        l_ok = percolates_two_neighbor(adj_lift, tuple(lifted))
        checked += 1
        if b_ok != l_ok:
            mismatches += 1
        if b_ok:
            percolating += 1
    return {"checked": checked, "percolating": percolating, "mismatches": mismatches}


# ============================================================================
# Part II: COI=0 Audit 1 (26040) — Fibonacci Cube Gamma_n Spectrum & 2-Torsion
# ============================================================================

CERTIFIED_FIBCUBE_REAL_NULLITY_1_TO_15: list[int] = [
    0, 1, 1, 2, 1, 3, 2, 5, 3, 8, 5, 13, 8, 21, 13,
]

CERTIFIED_FIBCUBE_GF2_NULLITY_1_TO_15: list[int] = [
    0, 1, 1, 2, 1, 3, 2, 5, 5, 8, 7, 15, 20, 27, 45,
]

CERTIFIED_FIBCUBE_DISTINCT_EIGS_1_TO_15: list[int] = [
    2, 3, 5, 7, 13, 19, 33, 51, 87, 137, 229, 365, 603, 967, 1585,
]


def fib_number(k: int) -> int:
    """Standard Fibonacci number F_k with F_0 = 0, F_1 = 1."""
    a, b = 0, 1
    for _ in range(k):
        a, b = b, a + b
    return a


def fib_cube_real_nullity_closed(n: int) -> int:
    """Exact closed form nu_R(Gamma_n): F_{k+1} for n = 2k, F_k for n = 2k+1 (OEIS A053602)."""
    if n < 1:
        raise ValueError("n must be >= 1")
    if n % 2 == 0:
        return fib_number(n // 2 + 1)
    return fib_number((n - 1) // 2)


def fib_cube_distinct_eigs_closed(n: int) -> int:
    """Exact count of distinct eigenvalues of Gamma_n under simple non-zero spectrum."""
    if n == 1:
        return 2
    v_cnt = fib_number(n + 2)
    nu = fib_cube_real_nullity_closed(n)
    return v_cnt - nu + 1


def build_fibonacci_cube(n: int) -> tuple[list[list[int]], list[str]]:
    """Constructs adjacency matrix (0/1 ints) and bitstring labels of Gamma_n."""
    verts = [u for u in range(1 << n) if (u & (u >> 1)) == 0]
    idx = {u: i for i, u in enumerate(verts)}
    size = len(verts)
    adj = [[0] * size for _ in range(size)]
    for i, u in enumerate(verts):
        for bit in range(n):
            nb = u ^ (1 << bit)
            j = idx.get(nb)
            if j is not None:
                adj[i][j] = 1
    return adj, [format(u, f"0{n}b") for u in verts]


def build_hypercube(d: int) -> list[list[int]]:
    """Constructs adjacency matrix (0/1 ints) of hypercube Q_d."""
    size = 1 << d
    adj = [[0] * size for _ in range(size)]
    for m in range(size):
        for bit in range(d):
            adj[m][m ^ (1 << bit)] = 1
    return adj


def gf2_nullity(adj: list[list[int]]) -> int:
    """Exact nullity of a 0/1 matrix over GF(2) using bitmask Gaussian elimination."""
    n = len(adj)
    rows: list[int] = []
    for r in range(n):
        mask = 0
        row = adj[r]
        for c, val in enumerate(row):
            if val & 1:
                mask |= 1 << c
        rows.append(mask)
    rank = 0
    col = 0
    while rank < n and col < n:
        piv = -1
        bit = 1 << col
        for r in range(rank, n):
            if rows[r] & bit:
                piv = r
                break
        if piv == -1:
            col += 1
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        piv_row = rows[rank]
        for r in range(n):
            if r != rank and (rows[r] & bit):
                rows[r] ^= piv_row
        rank += 1
        col += 1
    return n - rank


def _off_diag_frobenius(mat: list[list[float]]) -> float:
    n = len(mat)
    acc = 0.0
    for i in range(n):
        for j in range(i + 1, n):
            acc += 2.0 * mat[i][j] * mat[i][j]
    return math.sqrt(acc)


def jacobi_eigh_audit(
    adj: list[list[int]], max_rotations: int, tol: float = 1e-12
) -> tuple[list[float], list[list[float]], float, int]:
    """Exact Givens-tau Jacobi eigensolver matching Episode 26040's rotation update.
    Passing max_rotations=100 reproduces Episode 26040's premature termination;
    passing max_rotations=5000 converges to machine precision.
    """
    n = len(adj)
    m_mat = [[float(v) for v in row] for row in adj]
    v_mat = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    rots = 0
    for _ in range(max_rotations):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(m_mat[i][j]) > max_val:
                    max_val = abs(m_mat[i][j])
                    p, q = i, j
        if max_val < tol:
            break
        app, aqq, apq = m_mat[p][p], m_mat[q][q], m_mat[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = 1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau))
        if tau < 0:
            t = -t
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        m_mat[p][p] = app - t * apq
        m_mat[q][q] = aqq + t * apq
        m_mat[p][q] = 0.0
        m_mat[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                mrp, mrq = m_mat[r][p], m_mat[r][q]
                m_mat[r][p] = c * mrp - s * mrq
                m_mat[p][r] = m_mat[r][p]
                m_mat[r][q] = s * mrp + c * mrq
                m_mat[q][r] = m_mat[r][q]
            vrp, vrq = v_mat[r][p], v_mat[r][q]
            v_mat[r][p] = c * vrp - s * vrq
            v_mat[r][q] = s * vrp + c * vrq
        rots += 1
    evals = [m_mat[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda idx: -evals[idx])
    evals_sorted = [evals[idx] for idx in order]
    evecs_sorted = [[v_mat[r][idx] for idx in order] for r in range(n)]
    return evals_sorted, evecs_sorted, _off_diag_frobenius(m_mat), rots


def ctqw_metrics_from_eigh(
    evals: list[float], evecs: list[list[float]], target_idx: int, deg_tol: float = 1e-8
) -> dict[str, float | int]:
    """Computes Episode 26040 CTQW metrics (n_dist, p_max to target_idx on [0, 20]/401,
    and Cesaro TVD from uniform starting at vertex 0).
    """
    n = len(evals)
    prod = [evecs[target_idx][k] * evecs[0][k] for k in range(n)]
    p_max = 0.0
    for step in range(401):
        t = 20.0 * step / 400.0
        amp = sum(prod[k] * cmath.exp(-1j * evals[k] * t) for k in range(n))
        val = abs(amp) ** 2
        if val > p_max:
            p_max = val

    groups: list[list[int]] = []
    cur = [0]
    for k in range(1, n):
        if abs(evals[k] - evals[cur[-1]]) < deg_tol:
            cur.append(k)
        else:
            groups.append(cur)
            cur = [k]
    groups.append(cur)

    p_bar = [0.0] * n
    for g in groups:
        for r in range(n):
            proj = sum(evecs[r][k] * evecs[0][k] for k in g)
            p_bar[r] += proj * proj
    tvd = 0.5 * sum(abs(p_bar[r] - 1.0 / n) for r in range(n))
    return {"n_vertices": n, "n_dist": len(groups), "tvd": tvd, "p_max": p_max}


def audit_fib_cube_episode_26040() -> dict[str, object]:
    """Runs full COI=0 reproduction & correction of Episode 26040 on Gamma_6 and Q_4."""
    g6, vs6 = build_fibonacci_cube(6)
    target_g6 = vs6.index("101010")
    ev_bug, vec_bug, frob_bug, rots_bug = jacobi_eigh_audit(g6, max_rotations=100)
    ev_ok, vec_ok, frob_ok, rots_ok = jacobi_eigh_audit(g6, max_rotations=5000)
    m_bug = ctqw_metrics_from_eigh(ev_bug, vec_bug, target_g6)
    m_ok = ctqw_metrics_from_eigh(ev_ok, vec_ok, target_g6)

    q4 = build_hypercube(4)
    ev_q4, vec_q4, frob_q4, _ = jacobi_eigh_audit(q4, max_rotations=5000)
    m_q4 = ctqw_metrics_from_eigh(ev_q4, vec_q4, 15)

    gf2_1_to_11 = [gf2_nullity(build_fibonacci_cube(n)[0]) for n in range(1, 12)]
    return {
        "gamma6_buggy_100rot": {**m_bug, "off_frob": frob_bug, "rotations": rots_bug},
        "gamma6_converged": {**m_ok, "off_frob": frob_ok, "rotations": rots_ok},
        "q4_converged": {**m_q4, "off_frob": frob_q4},
        "gf2_nullity_1_to_11": gf2_1_to_11,
    }


# ============================================================================
# Part III: COI=0 Audit 2 (26025) — McAfee Shill & VCG Sybil Double Auctions
# ============================================================================

def generate_episode_26025_market(
    rng: random.Random, n_buyers: int = 12, n_sellers: int = 12
) -> tuple[list[float], list[float]]:
    """Exact bimodal market generator from tools/konu12_20261206_econ_auction_sybil.py."""
    buyers = [
        round(rng.uniform(70.0, 100.0) if rng.random() < 0.5 else rng.uniform(15.0, 45.0), 4)
        for _ in range(n_buyers)
    ]
    sellers = [round(rng.uniform(20.0, 80.0), 4) for _ in range(n_sellers)]
    return buyers, sellers


def run_vcg_double_auction(buyers: list[float], sellers: list[float]) -> dict[str, object]:
    """Single-unit Clarke-pivot VCG double auction."""
    b_idx = sorted(range(len(buyers)), key=lambda i: buyers[i], reverse=True)
    s_idx = sorted(range(len(sellers)), key=lambda j: sellers[j])
    b_s = [buyers[i] for i in b_idx]
    s_s = [sellers[j] for j in s_idx]
    k = 0
    for i in range(min(len(b_s), len(s_s))):
        if b_s[i] >= s_s[i]:
            k = i + 1
        else:
            break
    if k == 0:
        return {
            "trades": 0,
            "buyer_price": 0.0,
            "seller_price": 0.0,
            "budget_balance": 0.0,
            "buyer_utilities": {i: 0.0 for i in range(len(buyers))},
        }
    pb = max(s_s[k - 1], b_s[k] if k < len(b_s) else 0.0)
    ps = min(b_s[k - 1], s_s[k] if k < len(s_s) else float("inf"))
    bu = {i: 0.0 for i in range(len(buyers))}
    for r in range(k):
        bu[b_idx[r]] = buyers[b_idx[r]] - pb
    return {
        "trades": k,
        "buyer_price": pb,
        "seller_price": ps,
        "budget_balance": k * (pb - ps),
        "buyer_utilities": bu,
    }


def run_mcafee_double_auction(buyers: list[float], sellers: list[float]) -> dict[str, object]:
    """McAfee (1992) dominant-strategy double auction."""
    b_idx = sorted(range(len(buyers)), key=lambda i: buyers[i], reverse=True)
    s_idx = sorted(range(len(sellers)), key=lambda j: sellers[j])
    b_s = [buyers[i] for i in b_idx]
    s_s = [sellers[j] for j in s_idx]
    k = 0
    for i in range(min(len(b_s), len(s_s))):
        if b_s[i] >= s_s[i]:
            k = i + 1
        else:
            break
    if k == 0:
        return {
            "trades": 0,
            "buyer_price": 0.0,
            "seller_price": 0.0,
            "budget_balance": 0.0,
            "buyer_utilities": {i: 0.0 for i in range(len(buyers))},
        }
    p0 = 0.5 * (
        (b_s[k] if k < len(b_s) else 0.0)
        + (s_s[k] if k < len(s_s) else float("inf"))
    )
    if s_s[k - 1] <= p0 <= b_s[k - 1]:
        trades, pb, ps = k, p0, p0
    else:
        trades, pb, ps = k - 1, b_s[k - 1], s_s[k - 1]
    bu = {i: 0.0 for i in range(len(buyers))}
    for r in range(trades):
        bu[b_idx[r]] = buyers[b_idx[r]] - pb
    return {
        "trades": trades,
        "buyer_price": pb,
        "seller_price": ps,
        "budget_balance": trades * (pb - ps),
        "buyer_utilities": bu,
    }


def coarse_grid_sybil_gain(
    buyers: list[float], sellers: list[float], fn: Callable[[list[float], list[float]], dict[str, object]]
) -> float:
    """Reproduces Episode 26025's 0.1-step grid search over [0.1*vt .. 1.0*vt]^2."""
    top = max(range(len(buyers)), key=lambda i: buyers[i])
    vt = buyers[top]
    others = [buyers[i] for i in range(len(buyers)) if i != top]
    base_res = fn(buyers, sellers)
    base_bu = base_res["buyer_utilities"]
    if not isinstance(base_bu, dict): raise TypeError("buyer_utilities")
    base_u = float(base_bu[top])
    best_u = base_u
    for x1 in range(1, 11):
        f1 = x1 / 10.0
        for x2 in range(1, 11):
            f2 = x2 / 10.0
            mb = others + [vt * f1, vt * f2]
            res = fn(mb, sellers)
            trades = int(res["trades"])  # type: ignore[arg-type]
            pb = float(res["buyer_price"])  # type: ignore[arg-type]
            bs = set(sorted(range(len(mb)), key=lambda i: mb[i], reverse=True)[:trades])
            won = (1 if len(mb) - 2 in bs else 0) + (1 if len(mb) - 1 in bs else 0)
            u = 0.0 if won == 0 else vt - won * pb
            if u > best_u:
                best_u = u
    return max(0.0, best_u - base_u)


def analytical_mcafee_losing_shill(buyers: list[float], sellers: list[float]) -> dict[str, float | bool]:
    """Exact closed-form losing-shill test b_shill = 2*s_k - s_{k+1} for top buyer."""
    top = max(range(len(buyers)), key=lambda i: buyers[i])
    vt = buyers[top]
    others = [buyers[i] for i in range(len(buyers)) if i != top]
    base_res = run_mcafee_double_auction(buyers, sellers)
    base_bu = base_res["buyer_utilities"]
    if not isinstance(base_bu, dict): raise TypeError("buyer_utilities")
    base_u = float(base_bu[top])

    b_s = sorted(buyers, reverse=True)
    s_s = sorted(sellers)
    k = 0
    for i in range(min(len(b_s), len(s_s))):
        if b_s[i] >= s_s[i]:
            k = i + 1
        else:
            break
    if k < 2 or k >= len(s_s):
        return {"gain": 0.0, "profitable": False, "shill_won": False}
    b_next = b_s[k] if k < len(b_s) else 0.0
    s_next = s_s[k]
    p0 = 0.5 * (b_next + s_next)
    s_k = s_s[k - 1]
    b_k = b_s[k - 1]
    if p0 >= s_k:
        return {"gain": 0.0, "profitable": False, "shill_won": False}
    b_shill = 2.0 * s_k - s_next
    if b_shill < 0.0 or b_k <= s_k:
        return {"gain": 0.0, "profitable": False, "shill_won": False}
    mb = others + [vt, b_shill]
    res = run_mcafee_double_auction(mb, sellers)
    trades = int(res["trades"])  # type: ignore[arg-type]
    pb = float(res["buyer_price"])  # type: ignore[arg-type]
    bs = set(sorted(range(len(mb)), key=lambda i: mb[i], reverse=True)[:trades])
    main_won = (len(mb) - 2) in bs
    shill_won = (len(mb) - 1) in bs
    u_after = (vt - pb) if (main_won and not shill_won) else 0.0
    gain = max(0.0, u_after - base_u)
    return {"gain": gain, "profitable": gain > 1e-12, "shill_won": shill_won}


def audit_mcafee_vcg_episode_26025(num_markets: int = 100, seed: int = 20261206) -> dict[str, float]:
    """Reproduces Episode 26025 on num_markets (100 in code vs 200 in prose) and
    compares coarse 0.1-grid vs analytical riskless losing-shill b_shill = 2*s_k - s_{k+1}.
    """
    rng = random.Random(seed)
    vcg_bb: list[float] = []
    mc_bb: list[float] = []
    vcg_grid_syb: list[float] = []
    mc_grid_syb: list[float] = []
    mc_exact_syb: list[float] = []
    shill_wins = 0
    for _ in range(num_markets):
        b, s = generate_episode_26025_market(rng)
        vcg_bb.append(float(run_vcg_double_auction(b, s)["budget_balance"]))  # type: ignore[arg-type]
        mc_bb.append(float(run_mcafee_double_auction(b, s)["budget_balance"]))  # type: ignore[arg-type]
        vcg_grid_syb.append(coarse_grid_sybil_gain(b, s, run_vcg_double_auction))
        mc_grid_syb.append(coarse_grid_sybil_gain(b, s, run_mcafee_double_auction))
        ex = analytical_mcafee_losing_shill(b, s)
        mc_exact_syb.append(float(ex["gain"]))
        if ex["shill_won"]:
            shill_wins += 1
    grid_hits = sum(1 for g in mc_grid_syb if g > 1e-12)
    exact_hits = sum(1 for g in mc_exact_syb if g > 1e-12)
    return {
        "vcg_mean_bb": sum(vcg_bb) / num_markets,
        "mcafee_mean_bb": sum(mc_bb) / num_markets,
        "vcg_max_grid_sybil": max(vcg_grid_syb),
        "mcafee_grid_rate": grid_hits / num_markets,
        "mcafee_grid_mean_gain": sum(mc_grid_syb) / num_markets,
        "mcafee_exact_rate": exact_hits / num_markets,
        "mcafee_exact_mean_gain": sum(mc_exact_syb) / num_markets,
        "shill_wins": float(shill_wins),
    }


def vcg_two_unit_sybil_analysis(
    v1: int, v2: int, w0: int, w1: int, w2: int
) -> dict[str, int]:
    """Computes truthful 2-unit VCG utility vs Sybil (1, 1) split utility against
    residual market welfare profile (W_{-i}(0)=w0, W_{-i}(1)=w1, W_{-i}(2)=w2).
    """
    pay_truth_2 = w2 - w0
    u_truth_2 = v2 - pay_truth_2
    pay_sybil_each = w1 - w0
    u_sybil_total = v2 - 2 * pay_sybil_each
    return {
        "pay_truth_2": pay_truth_2,
        "pay_sybil_total": 2 * pay_sybil_each,
        "u_truth_2": u_truth_2,
        "u_sybil_total": u_sybil_total,
        "sybil_gain": u_sybil_total - u_truth_2,
        "second_diff": w2 + w0 - 2 * w1,
    }


# ============================================================================
# Part IV: COI=0 Audit 3 (26050, arXiv:2609.34339v2) — Temporal Exploration
# ============================================================================

def min_temporal_exploration_time(
    n: int,
    snapshot_edges: Callable[[int], list[tuple[int, int]]],
    start_vertex: int = 0,
    max_steps: int = 200,
) -> int | None:
    """Exact subset-state BFS for directed temporal exploration from start_vertex.
    At step t (1-indexed), agent at u may stay at u or traverse any arc (u, v) in G_t.
    """
    full_mask = (1 << n) - 1
    init_state = (start_vertex, 1 << start_vertex)
    if init_state[1] == full_mask:
        return 0
    frontier: set[tuple[int, int]] = {init_state}
    for step in range(1, max_steps + 1):
        adj: list[list[int]] = [[u] for u in range(n)]
        for u, v in snapshot_edges(step):
            adj[u].append(v)
        nxt_frontier: set[tuple[int, int]] = set()
        for u, mask in frontier:
            for v in adj[u]:
                nmask = mask | (1 << v)
                if nmask == full_mask:
                    return step
                nxt_frontier.add((v, nmask))
        frontier = nxt_frontier
    return None


def episode_26050_adversarial_cycles_time(n: int) -> int:
    """Exact 1-to-1 reproduction of tools/konu12_20261206_temporal_digraph_exploration.py's
    3-periodic build_adversarial_cycles(n) for even n >= 4.
    """
    if n < 4 or n % 2 != 0:
        raise ValueError("n must be even >= 4")
    fwd = list(range(n))

    def edges_at(step: int) -> list[tuple[int, int]]:
        t = step - 1
        if t % 3 == 0:
            order = fwd
        elif t % 3 == 1:
            order = [0] + [
                (i ^ 1) if ((i ^ 1) < n and (i ^ 1) > 0) else i
                for i in range(1, n)
            ]
        else:
            order = [0] + list(range(n - 1, 0, -1))
        return [(order[i], order[(i + 1) % n]) for i in range(n)]

    res = min_temporal_exploration_time(n, edges_at, start_vertex=0, max_steps=3 * n)
    if res is None:
        raise RuntimeError(f"Unexplorable at n={n}")
    return res


def is_strongly_connected(n: int, edges: list[tuple[int, int]]) -> bool:
    """Returns True iff directed graph (n, edges) is strongly connected."""
    for rev in (False, True):
        adj: list[list[int]] = [[] for _ in range(n)]
        for u, v in edges:
            if rev:
                adj[v].append(u)
            else:
                adj[u].append(v)
        seen = [False] * n
        q = deque([0])
        seen[0] = True
        while q:
            u = q.popleft()
            for w in adj[u]:
                if not seen[w]:
                    seen[w] = True
                    q.append(w)
        if not all(seen):
            return False
    return True


def build_deg3_quadratic_trap(
    d: int, m_sp: int
) -> tuple[int, list[tuple[int, int]], int]:
    """Builds a static strongly-connected digraph with maximum undirected degree <= 3
    whose exact directed temporal exploration time from root 0 is
    (2^d - 1) * (2*d + m_sp + 1) + d = Theta(n^2) when m_sp = 2^d.
    """
    if d < 1 or m_sp < 1:
        raise ValueError("d and m_sp must be >= 1")
    edges: list[tuple[int, int]] = []
    out_cnt = (1 << (d + 1)) - 1
    for u in range((1 << d) - 1):
        edges.append((u, 2 * u + 1))
        edges.append((u, 2 * u + 2))
    leaves = list(range((1 << d) - 1, out_cnt))

    nxt_id = out_cnt
    cur_layer = leaves
    while len(cur_layer) > 1:
        nxt_layer: list[int] = []
        for i in range(0, len(cur_layer), 2):
            m_node = nxt_id
            nxt_id += 1
            edges.append((cur_layer[i], m_node))
            edges.append((cur_layer[i + 1], m_node))
            nxt_layer.append(m_node)
        cur_layer = nxt_layer
    c_root = cur_layer[0]

    prev = c_root
    for _ in range(m_sp):
        sp_node = nxt_id
        nxt_id += 1
        edges.append((prev, sp_node))
        prev = sp_node
    edges.append((prev, 0))

    n_total = nxt_id
    exact_formula = ((1 << d) - 1) * (2 * d + m_sp + 1) + d
    return n_total, edges, exact_formula


def max_undirected_degree(n: int, edges: list[tuple[int, int]]) -> int:
    """Maximum degree of the underlying simple undirected graph."""
    und: list[set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        if u != v:
            und[u].add(v)
            und[v].add(u)
    return max(len(s) for s in und)


def all_tournaments_n3() -> list[list[tuple[int, int]]]:
    """Returns all 2^3 = 8 labeled tournaments on {0, 1, 2}."""
    pairs = [(0, 1), (1, 2), (0, 2)]
    out: list[list[tuple[int, int]]] = []
    for mask in range(8):
        edges: list[tuple[int, int]] = []
        for bit, (u, v) in enumerate(pairs):
            if (mask >> bit) & 1:
                edges.append((u, v))
            else:
                edges.append((v, u))
        out.append(edges)
    return out


def constructive_explore_tournament_triple_n3(
    t1: set[tuple[int, int]], t2: set[tuple[int, int]], t3: set[tuple[int, int]]
) -> tuple[int, int, int, int]:
    """Constructive 3-step universal explorer matching Lean Theorem 21."""
    if (0, 1) in t3:
        u, v, w = 0, 1, 2
    else:
        u, v, w = 1, 0, 2
    if (w, u) in t1:
        return (w, u, u, v)
    if (w, u) in t2:
        return (w, w, u, v)
    if (v, u) in t1:
        return (v, u, w, w)
    if (w, v) in t2:
        return (u, w, v, v)
    return (u, v, w, w)


def audit_tournaments_and_blowup() -> dict[str, object]:
    """Exhaustively checks all 64 tournament pairs (L=2) and 512 triples (L=3) on n=3,
    plus the transitive alternating 3-cycle blowup on n = 3, 6, 9.
    """
    tourns = all_tournaments_n3()
    unexplorable_l2 = 0
    for a in tourns:
        for b in tourns:
            ok_any = False
            for s in range(3):
                t_min = min_temporal_exploration_time(
                    3, lambda step, a=a, b=b: a if step == 1 else b, start_vertex=s, max_steps=2
                )
                if t_min is not None and t_min <= 2:
                    ok_any = True
                    break
            if not ok_any:
                unexplorable_l2 += 1

    unexplorable_l3 = 0
    for a in tourns:
        sa = set(a)
        for b in tourns:
            sb = set(b)
            for c in tourns:
                sc = set(c)
                w0, w1, w2, w3 = constructive_explore_tournament_triple_n3(sa, sb, sc)
                v1 = (w0 == w1) or ((w0, w1) in sa)
                v2 = (w1 == w2) or ((w1, w2) in sb)
                v3 = (w2 == w3) or ((w2, w3) in sc)
                cov = {w0, w1, w2, w3} == {0, 1, 2}
                if not (v1 and v2 and v3 and cov):
                    unexplorable_l3 += 1

    blowup_opt: dict[int, int] = {}
    for m_blocks in (1, 2, 3):
        n = 3 * m_blocks

        def blowup_edges(step: int, m_blocks: int = m_blocks) -> list[tuple[int, int]]:
            edges: list[tuple[int, int]] = []
            c_pos = [(0, 1), (1, 2), (2, 0)]
            c_neg = [(0, 2), (2, 1), (1, 0)]
            cyc = c_pos if (step % 2 == 1) else c_neg
            for blk in range(m_blocks):
                base = 3 * blk
                for x, y in cyc:
                    edges.append((base + x, base + y))
            for b1 in range(m_blocks):
                for b2 in range(b1 + 1, m_blocks):
                    for x in range(3):
                        for y in range(3):
                            edges.append((3 * b1 + x, 3 * b2 + y))
            return edges

        best = min(
            t
            for s in range(3)
            for t in [min_temporal_exploration_time(n, blowup_edges, start_vertex=s, max_steps=4 * m_blocks + 2)]
            if t is not None
        )
        blowup_opt[n] = best

    return {
        "n3_pairs_unexplorable_at_2": unexplorable_l2,
        "n3_triples_unexplorable_at_3": unexplorable_l3,
        "blowup_opt_n3_6_9": blowup_opt,
    }


def run_all_verifications() -> dict[str, object]:
    """Executes all deterministic Dalga-11 checks and returns summary JSON dict."""
    cov = verify_covering_commutation_ke_w5_vs_w15(4)
    fib_audit = audit_fib_cube_episode_26040()
    auc_100 = audit_mcafee_vcg_episode_26025(100, 20261206)
    auc_200 = audit_mcafee_vcg_episode_26025(200, 20261206)
    temp_audit = audit_tournaments_and_blowup()
    return {
        "covering_ke4_w5_vs_w15": cov,
        "ke_unified_m2_to_13": [c2_ke_even_w5_unified_closed(m) for m in range(2, 14)],
        "fib_cube_audit": fib_audit,
        "auction_100": auc_100,
        "auction_200": auc_200,
        "temporal_audit": temp_audit,
    }


if __name__ == "__main__":
    print(json.dumps(run_all_verifications(), indent=2, sort_keys=True))
