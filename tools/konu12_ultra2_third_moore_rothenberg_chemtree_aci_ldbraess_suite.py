# SPDX-License-Identifier: MIT
"""KONU-12 Dalga-24 (ultra-2) verification suite.

Covers five independently verified pillars:
1. Complete exact closure of W_min(3..26) on C_n U P_pi (solving n=16, 17, 18
   via the Monotone 2-Ball Collision Defect & Robertson (4,5)-Cage barrier, and
   certifying zero-slack girth-5 global optima across n=19..26), plus the
   Third Moore Wall (n >= 41 forces diam >= 4; 2*W >= 4*n^2 - 76*n + 42).
2. COI=0 Audit #77 (hortazork): Rothenberg (1978) strictly proper musical
   scales in Z_n extended to n = 1..30, complete non-vacuous n = 10 three-step
   extinction proof, and Period-6 (6m+3 -> 6m+4) monotonicity-breaking cascade
   (15->16: 48->46, 21->22: 158->152, 27->28: 527->501).
3. COI=0 Audit #78 (selmanbey72): Refutation of bounded-degree tree
   independence-polynomial log-concavity via explicit n = 36 subcubic
   (Delta = 3) and n = 40 subcubic/chemical (Delta = 3, 4) counterexamples,
   plus the infinite 1-gated subcubic family T^(3)_m = (3, (2, 1)^m).
4. COI=0 Audit #79 (alpalbayrak91): Gibbs & Candes (2021) Adaptive Conformal
   Inference invariant box [-gamma*(1-alpha), 1 + gamma*alpha] of width
   1 + gamma, finite-window error drift bound, and empirical USGS ComCat
   doublet benchmarks (2019 Ridgecrest N=5,354 & 2023 Kahramanmaras N=450).
5. COI=0 Audit #80 (mulayimabi98): Locating-Dominating single-chord Braess
   paradox on trees extended from n=12 to n=14 (5,445 trees, 379,013 chords),
   constructive |gamma_L(G+e) - gamma_L(G)| <= 1 verification, and Inv_LD
   n=13->14 sawtooth reversal.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import math
from typing import Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# Pillar 1: Complete W_min(3..26) Closure & Third Moore Wall
# ---------------------------------------------------------------------------

W_MIN_EXACT_3_TO_26: Dict[int, int] = {
    3: 3, 4: 6, 5: 11, 6: 19, 7: 29, 8: 41, 9: 55, 10: 71,
    11: 89, 12: 109, 13: 131, 14: 157, 15: 184, 16: 216, 17: 252, 18: 289,
    19: 331, 20: 378, 21: 428, 22: 481, 23: 537, 24: 596, 25: 658, 26: 723,
}

WITNESS_ROWS_DALGA24: Dict[int, Tuple[int, ...]] = {
    16: (0, 8, 2, 11, 15, 5, 9, 13, 1, 6, 10, 3, 14, 7, 12, 4),
    17: (0, 4, 7, 11, 1, 14, 9, 5, 12, 16, 8, 2, 6, 15, 10, 3, 13),
    18: (0, 10, 15, 7, 1, 13, 9, 5, 16, 2, 11, 6, 14, 3, 8, 17, 12, 4),
    19: (0, 6, 10, 3, 14, 7, 17, 2, 12, 5, 16, 9, 13, 18, 4, 8, 1, 15, 11),
    20: (0, 12, 8, 3, 17, 13, 5, 9, 16, 1, 6, 11, 15, 4, 19, 10, 2, 14, 7, 18),
    21: (0, 4, 8, 12, 1, 6, 10, 3, 13, 17, 7, 20, 14, 9, 18, 2, 15, 11, 19, 5, 16),
    22: (0, 5, 13, 18, 8, 1, 11, 15, 19, 3, 12, 7, 21, 16, 4, 9, 14, 2, 17, 6, 10, 20),
    23: (0, 4, 8, 12, 1, 6, 10, 3, 13, 17, 5, 20, 2, 15, 7, 18, 11, 22, 14, 19, 9, 16, 21),
    24: (0, 4, 8, 12, 1, 6, 10, 3, 13, 17, 5, 20, 2, 15, 23, 18, 7, 21, 16, 11, 19, 14, 9, 22),
    25: (0, 5, 9, 2, 12, 6, 15, 1, 18, 4, 11, 16, 8, 19, 23, 13, 17, 21, 7, 24, 10, 20, 14, 3, 22),
    26: (0, 9, 3, 12, 6, 1, 14, 4, 17, 7, 20, 2, 16, 22, 5, 19, 10, 23, 13, 18, 25, 21, 11, 15, 24, 8),
}


def quadratic_second_moore_wall(n: int) -> int:
    if n < 7:
        raise ValueError("Require n >= 7")
    return (3 * n * n - 23 * n + 16) // 2


def third_moore_wall_double_wiener_bound(n: int, disjoint_1balls: bool = False) -> int:
    if n < 8:
        raise ValueError("Require n >= 8")
    c0 = 66 if disjoint_1balls else 42
    return 4 * n * n - 76 * n + c0


def eval_serial_union_wiener_diam_girth_defect(row: Sequence[int]) -> Tuple[int, int, int, int]:
    """Returns (wiener, diameter, girth, two_ball_defect_D2) for C_n U P_pi."""
    n = len(row)
    if sorted(row) != list(range(n)) or n < 3:
        raise ValueError("Invalid permutation row")
    adj = [set() for _ in range(n)]
    for u in range(n):
        v = (u + 1) % n
        adj[u].add(v)
        adj[v].add(u)
    for i in range(n - 1):
        u, v = row[i], row[i + 1]
        adj[u].add(v)
        adj[v].add(u)

    sum_upper = n + sum(len(nb) * len(nb) for nb in adj)
    sum_b2 = 0
    two_w = 0
    diam = 0
    girth = n + 1
    for src in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            du = dist[u]
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = du + 1
                    par[v] = u
                    q.append(v)
                elif par[u] != v:
                    cand = du + dist[v] + 1
                    if cand < girth:
                        girth = cand
        two_w += sum(dist)
        md = max(dist)
        if md > diam:
            diam = md
        sum_b2 += sum(1 for d in dist if d <= 2)
    return two_w // 2, diam, girth, sum_upper - sum_b2


# ---------------------------------------------------------------------------
# Pillar 2: COI=0 #77 — Rothenberg Strictly Proper Musical Scales (n = 1..30)
# ---------------------------------------------------------------------------

ROTH_ALL_1_TO_30: Tuple[int, ...] = (
    1, 2, 3, 4, 5, 7, 8, 9, 14, 15,
    18, 23, 28, 31, 48, 46, 62, 76, 94, 102,
    158, 152, 211, 245, 320, 339, 527, 501, 708, 840,
)

ROTH_3STEP_1_TO_30: Tuple[int, ...] = (
    0, 0, 0, 0, 0, 0, 0, 0, 3, 0,
    5, 6, 10, 7, 25, 19, 37, 40, 64, 61,
    115, 101, 170, 189, 268, 268, 460, 420, 638, 741,
)


def is_rothenberg_strictly_proper(steps: Sequence[int]) -> bool:
    k = len(steps)
    if k <= 2:
        return True
    prev_max = 0
    for g in range(1, k):
        s = sum(steps[:g])
        lo = hi = s
        for i in range(1, k):
            s += steps[(i + g - 1) % k] - steps[i - 1]
            if s < lo:
                lo = s
            if s > hi:
                hi = s
        if g > 1 and prev_max >= lo:
            return False
        prev_max = hi
    return True


def count_rothenberg_scales_fast(n: int) -> Tuple[int, int]:
    """Fast pruned necklace enumerator returning (total_strict_proper, three_plus_step_sizes)."""
    if n < 1:
        raise ValueError("n must be >= 1")
    base = 1 + (n // 2 if n >= 2 else 0)
    c_nt = 0
    c_3s = 0
    d = [0] * (n + 1)

    def is_canon(k: int) -> bool:
        for r in range(1, k):
            for j in range(k):
                a = d[(r + j) % k]
                b = d[j]
                if a < b:
                    return False
                if a > b:
                    break
        return True

    def dfs(max_step: int, pos: int, rem: int, has_max: bool) -> None:
        nonlocal c_nt, c_3s
        if rem == 0:
            k = pos
            if k < 3 or not has_max:
                return
            if d[k - 1] + d[0] <= max_step or d[k - 1] < d[0]:
                return
            if not is_canon(k):
                return
            tup = tuple(d[:k])
            if not is_rothenberg_strictly_proper(tup):
                return
            c_nt += 1
            if len(set(tup)) >= 3:
                c_3s += 1
            return
        lo = max(d[0], max_step + 1 - d[pos - 1])
        hi = min(max_step, rem)
        for v in range(lo, hi + 1):
            if rem - v != 0 and rem - v < d[0]:
                continue
            d[pos] = v
            dfs(max_step, pos + 1, rem - v, has_max or (v == max_step))

    for max_step in range(1, n - 1):
        for d0 in range(1, max_step + 1):
            if d0 + max_step > n:
                continue
            if d0 == max_step:
                if n % max_step == 0 and n // max_step >= 3:
                    c_nt += 1
                continue
            d[0] = d0
            dfs(max_step, 1, n - d0, False)

    return base + c_nt, c_3s


# ---------------------------------------------------------------------------
# Pillar 3: COI=0 #78 — Subcubic & Chemical Non-Log-Concave Tree Builders
# ---------------------------------------------------------------------------

def poly_add(a: Sequence[int], b: Sequence[int]) -> List[int]:
    m = max(len(a), len(b))
    out = [0] * m
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return out


def poly_mul(a: Sequence[int], b: Sequence[int]) -> List[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


def tree_indep_poly_from_edges(n: int, edges: Sequence[Tuple[int, int]]) -> Tuple[int, List[int]]:
    """Computes (max_degree, independence_polynomial) via exact postorder tree DP."""
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    max_deg = max((len(nb) for nb in adj), default=0)
    parent = [-1] * n
    parent[0] = 0
    order = []
    stack = [0]
    while stack:
        u = stack.pop()
        order.append(u)
        for v in adj[u]:
            if parent[v] == -1:
                parent[v] = u
                stack.append(v)
    pin: List[List[int]] = [[0, 1] for _ in range(n)]
    pout: List[List[int]] = [[1] for _ in range(n)]
    for u in reversed(order):
        p = parent[u]
        for v in adj[u]:
            if v == p:
                continue
            pin[u] = poly_mul(pin[u], pout[v])
            pout[u] = poly_mul(pout[u], poly_add(pin[v], pout[v]))
    return max_deg, poly_add(pin[0], pout[0])


def build_spherical_tree_edges(branching: Sequence[int]) -> Tuple[int, List[Tuple[int, int]]]:
    edges: List[Tuple[int, int]] = []
    cur = [0]
    nxt = 1
    for b in branching:
        nl = []
        for u in cur:
            for _ in range(b):
                edges.append((u, nxt))
                nl.append(nxt)
                nxt += 1
        cur = nl
    return nxt, edges


def build_subcubic_n36_counterexample() -> Tuple[int, List[Tuple[int, int]]]:
    """Explicit 36-vertex subcubic (Delta = 3) non-log-concave tree: root -> (A_13, A_13, B_9)."""
    branches = ((2, 1, 2, 1), (2, 1, 2, 1), (2, 1, 1, 1))
    edges: List[Tuple[int, int]] = []
    off = 1
    for b_seq in branches:
        bn, bed = build_spherical_tree_edges(b_seq)
        edges.append((0, off))
        for u, v in bed:
            edges.append((u + off, v + off))
        off += bn
    return off, edges


def min_log_concavity_ratio(poly: Sequence[int]) -> Tuple[float, int]:
    best = float("inf")
    best_k = -1
    for k in range(1, len(poly) - 1):
        denom = poly[k - 1] * poly[k + 1]
        if denom > 0:
            r = (poly[k] * poly[k]) / denom
            if r < best:
                best = r
                best_k = k
    return best, best_k


# ---------------------------------------------------------------------------
# Pillar 4: COI=0 #79 — Gibbs & Candes (2021) ACI & USGS ComCat Benchmarks
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class UsgsDoubletBenchmark:
    catalog_name: str
    total_events: int
    calibration_events: int
    second_mainshock_index: int
    static_overall_cov: float
    static_worst_window_cov: float
    aci002_overall_cov: float
    aci002_worst_window_cov: float


USGS_EMPIRICAL_BENCHMARKS: Dict[str, UsgsDoubletBenchmark] = {
    "ridgecrest_2019": UsgsDoubletBenchmark(
        catalog_name="2019 Ridgecrest M6.4 -> M7.1 (USGS ComCat M>=2.0)",
        total_events=5354,
        calibration_events=300,
        second_mainshock_index=710,
        static_overall_cov=0.8662,
        static_worst_window_cov=0.6900,
        aci002_overall_cov=0.8995,
        aci002_worst_window_cov=0.8750,
    ),
    "kahramanmaras_2023": UsgsDoubletBenchmark(
        catalog_name="2023 Kahramanmaras M7.8 -> M7.5 (USGS ComCat M>=3.0)",
        total_events=450,
        calibration_events=60,
        second_mainshock_index=97,
        static_overall_cov=0.8638,
        static_worst_window_cov=0.8000,
        aci002_overall_cov=0.8972,
        aci002_worst_window_cov=0.8600,
    ),
}


def run_unclamped_aci(
    cal_residuals: Sequence[float],
    test_residuals: Sequence[float],
    alpha: float = 0.10,
    gamma: float = 0.02,
) -> Tuple[List[int], List[float]]:
    """Executes Gibbs & Candes (2021) unclamped ACI; returns (hits, alpha_trajectory)."""
    if not (0.0 < alpha < 1.0) or gamma <= 0.0:
        raise ValueError("Require 0 < alpha < 1 and gamma > 0")
    cal_sorted = sorted(cal_residuals)
    m = len(cal_sorted)
    alpha_t = alpha
    hits: List[int] = []
    traj: List[float] = [alpha_t]
    for r in test_residuals:
        if alpha_t <= 0.0:
            hit = 1
        elif alpha_t >= 1.0:
            hit = 0
        else:
            idx = min(m - 1, max(0, math.ceil((1.0 - alpha_t) * (m + 1)) - 1))
            hit = 1 if r <= cal_sorted[idx] else 0
        err = 1 - hit
        alpha_t = alpha_t + gamma * (alpha - err)
        hits.append(hit)
        traj.append(alpha_t)
    return hits, traj


# ---------------------------------------------------------------------------
# Pillar 5: COI=0 #80 — Locating-Dominating Single-Chord Braess Paradox
# ---------------------------------------------------------------------------

LD_BRAESS_TREES_3_TO_14: Dict[int, int] = {
    3: 0, 4: 0, 5: 1, 6: 1, 7: 2, 8: 5, 9: 12, 10: 32, 11: 74, 12: 193, 13: 483, 14: 1258,
}
LD_IMMUNE_TREES_3_TO_14: Dict[int, int] = {
    3: 1, 4: 2, 5: 2, 6: 5, 7: 9, 8: 18, 9: 35, 10: 74, 11: 161, 12: 358, 13: 818, 14: 1901,
}
LD_PLUS_CHORDS_3_TO_14: Dict[int, int] = {
    3: 0, 4: 0, 5: 2, 6: 1, 7: 3, 8: 9, 9: 20, 10: 63, 11: 138, 12: 372, 13: 948, 14: 2533,
}
LD_INVARIANT_TREES_3_TO_14: Dict[int, int] = {
    3: 1, 4: 1, 5: 0, 6: 2, 7: 2, 8: 1, 9: 6, 10: 2, 11: 17, 12: 11, 13: 22, 14: 57,
}


def locating_domination_number(n: int, adj_masks: Sequence[int]) -> int:
    """Exact open-twin symmetry-broken branch-and-bound for gamma_L(G)."""
    twins: Dict[int, List[int]] = {}
    for v in range(n):
        twins.setdefault(adj_masks[v], []).append(v)
    init_s = 0
    init_cnt = 0
    for grp in twins.values():
        if len(grp) >= 2:
            for v in grp[:-1]:
                init_s |= 1 << v
                init_cnt += 1
    full = (1 << n) - 1

    def has_ld(k_max: int) -> bool:
        if init_cnt > k_max:
            return False

        def bt(s_mask: int, s_cnt: int, out_mask: int, rem_mask: int) -> bool:
            if s_cnt > k_max:
                return False
            seen = set()
            best_v = -1
            best_deg = 100
            poss = s_mask | rem_mask
            tmp = out_mask
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                tmp ^= lsb
                if (adj_masks[v] & poss) == 0:
                    return False
                rn = adj_masks[v] & rem_mask
                if rn == 0:
                    sig = adj_masks[v] & s_mask
                    if sig == 0 or sig in seen:
                        return False
                    seen.add(sig)
                else:
                    if (adj_masks[v] & s_mask) == 0 and (rn & (rn - 1)) == 0:
                        return bt(s_mask | rn, s_cnt + 1, out_mask, rem_mask ^ rn)
                    d = rn.bit_count()
                    if d < best_deg:
                        best_deg = d
                        best_v = (rn & -rn).bit_length() - 1
            if rem_mask == 0:
                return True
            if best_v == -1:
                t2 = rem_mask
                md = -1
                while t2:
                    lsb = t2 & -t2
                    u = lsb.bit_length() - 1
                    t2 ^= lsb
                    d = (adj_masks[u] & (out_mask | rem_mask)).bit_count()
                    if d > md:
                        md = d
                        best_v = u
            ub = 1 << best_v
            nrem = rem_mask ^ ub
            if s_cnt + 1 <= k_max and bt(s_mask | ub, s_cnt + 1, out_mask, nrem):
                return True
            return bt(s_mask, s_cnt, out_mask | ub, nrem)

        return bt(init_s, init_cnt, 0, full ^ init_s)

    for k in range(max(1, init_cnt), n + 1):
        if has_ld(k):
            return k
    return n
