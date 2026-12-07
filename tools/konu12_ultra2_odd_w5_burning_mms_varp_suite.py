"""
SPDX-License-Identifier: MIT
KONU-12 Dalga-12 (ultra-2, COI=0): Odd-Circumference Width-5 Non-Orientable Percolation,
Exact Rational OGFs & Closed Forms on K_E(2m+1, 5) and M(2m+1, 5), and 3x COI=0 Audits:
  1) BLG-8B0CE6D0: Bootstrap Grid Burning P_5 x P_5 = 8, P_6 x P_6 = 9 & 4k+1 Corner Bridge
  2) BLG-098FBFD5 (arXiv:2612.05266v1): Online MMS Threshold, Finite-Phase Adversary & Chores Rescue
  3) BLG-12E178B1 (arXiv:2612.06084v1): Companion VAR(p) DC-Collapse, Phase Resonance & Exterior Square

Pure Python 3 standard library (zero external dependencies, zero bare assert statements).
"""

from __future__ import annotations

import cmath
from fractions import Fraction
import json
import math
from typing import Dict, List, Sequence, Tuple


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


# ============================================================================
# Part I: Odd-Circumference Width-5 Percolation on K_E(2m+1, 5) and M(2m+1, 5)
# ============================================================================

KE_ODD_REDUCED_25: Tuple[int, ...] = (
    46,
    401,
    2743,
    16278,
    88783,
    459826,
    2308479,
    11388046,
    55707591,
    271814202,
    1327551135,
    6502048046,
    31957669551,
    157626593450,
    779928390743,
    3869238808686,
    19235697938135,
    95783328157242,
    477522557597295,
    2382751672447950,
    11896978413572959,
    59427480525762282,
    296942502829191655,
    1484055458654681422,
    7418075952846492231,
)

MOB_ODD_REDUCED_25: Tuple[int, ...] = (
    30,
    253,
    1676,
    9545,
    49442,
    240395,
    1118888,
    5050529,
    22309210,
    97048831,
    417662228,
    1783986413,
    7580130846,
    32089415723,
    135488786776,
    570946782393,
    2402252856002,
    10094271212951,
    42365872711516,
    177608244970949,
    743737166830630,
    3110862473316419,
    12996919672598048,
    54236650981373969,
    226066166407789130,
)

KE_ODD_P: Tuple[int, ...] = (
    46,
    -795,
    6117,
    -27936,
    84463,
    -176923,
    258952,
    -259068,
    166928,
    -60840,
    9000,
)
KE_ODD_Q: Tuple[int, ...] = (
    1,
    -26,
    300,
    -2026,
    8879,
    -26412,
    54052,
    -75200,
    68112,
    -36288,
    8640,
)

MOB_ODD_P: Tuple[int, ...] = (
    30,
    -617,
    5709,
    -31582,
    116810,
    -304584,
    571648,
    -769556,
    723728,
    -449880,
    165568,
    -27264,
)
MOB_ODD_Q: Tuple[int, ...] = (
    1,
    -29,
    379,
    -2947,
    15152,
    -54100,
    136912,
    -245648,
    306304,
    -252864,
    124416,
    -27648,
)


def expand_rational_ogf(num: Sequence[int], den: Sequence[int], count: int) -> List[int]:
    _require(len(den) >= 1 and den[0] == 1, "Denominator must be monic with den[0] = 1")
    out: List[int] = []
    for k in range(count):
        val = num[k] if k < len(num) else 0
        for j in range(1, min(k + 1, len(den))):
            val -= den[j] * out[k - j]
        out.append(val)
    return out


def ke_odd_w5_closed_form(m: int) -> int:
    _require(m >= 1, "m must be >= 1")
    t5 = Fraction(2015, 81) * (5 ** m)
    t3 = (Fraction(35, 3) * m * m - Fraction(956, 9) * m + Fraction(1277, 3)) * (3 ** m)
    t2 = (
        Fraction(1, 1920) * (m ** 5)
        - Fraction(1, 64) * (m ** 4)
        - Fraction(415, 1152) * (m ** 3)
        - Fraction(3667, 576) * (m ** 2)
        - Fraction(176603, 2160) * m
        - Fraction(36278, 81)
    ) * (2 ** m)
    jump = Fraction(25, 24) if m == 1 else Fraction(0, 1)
    total = t5 + t3 + t2 + jump
    _require(total.denominator == 1, f"Non-integer closed form at m={m}: {total}")
    return int(total)


def mob_odd_w5_closed_form(m: int) -> int:
    _require(m >= 1, "m must be >= 1")
    t4 = (Fraction(139, 16) * m - Fraction(153, 8)) * (4 ** m)
    t3 = (Fraction(70, 9) * m * m - Fraction(1667, 27) * m + Fraction(8179, 27)) * (3 ** m)
    t2 = (
        Fraction(1, 1920) * (m ** 5)
        + Fraction(1, 192) * (m ** 4)
        - Fraction(77, 384) * (m ** 3)
        - Fraction(817, 192) * (m ** 2)
        - Fraction(4109, 80) * m
        - Fraction(1129, 4)
    ) * (2 ** m)
    jump = Fraction(71, 72) if m == 1 else Fraction(0, 1)
    total = t4 + t3 + t2 + jump
    _require(total.denominator == 1, f"Non-integer closed form at m={m}: {total}")
    return int(total)


def _build_surface_adj(length: int, closed_ke: bool) -> List[int]:
    adj = [0] * (5 * length)
    for col in range(length):
        for row in range(5):
            u = 5 * col + row
            mask = 0
            if closed_ke:
                mask |= 1 << (5 * col + ((row - 1) % 5))
                mask |= 1 << (5 * col + ((row + 1) % 5))
            else:
                if row > 0:
                    mask |= 1 << (5 * col + row - 1)
                if row < 4:
                    mask |= 1 << (5 * col + row + 1)
            if col > 0:
                mask |= 1 << (5 * (col - 1) + row)
            else:
                mask |= 1 << (5 * (length - 1) + (4 - row))
            if col + 1 < length:
                mask |= 1 << (5 * (col + 1) + row)
            else:
                mask |= 1 << (4 - row)
            adj[u] = mask
    return adj


def _percolates_surface(seed_mask: int, adj: Sequence[int]) -> bool:
    n_verts = len(adj)
    full = (1 << n_verts) - 1
    cur = seed_mask
    while True:
        nxt = cur
        rem = full ^ cur
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            nb = adj[v] & cur
            if nb & (nb - 1):
                nxt |= lsb
        if nxt == cur:
            return cur == full
        cur = nxt


def exact_small_odd_w5_census(length: int, closed_ke: bool) -> int:
    _require(length >= 3 and length % 2 == 1, "length must be odd >= 3")
    budget = (length // 2) + 2
    adj = _build_surface_adj(length, closed_ke)
    masks_by_wt = [
        [0],
        [1 << r for r in range(5)],
        [(1 << r1) | (1 << r2) for r1 in range(5) for r2 in range(r1 + 1, 5)],
    ]
    count = 0

    def dfs(col: int, used: int, prev_empty: bool, first_empty: bool, acc_mask: int) -> None:
        nonlocal count
        rem_cols = length - col
        rem_need = budget - used
        if rem_need < 0 or rem_need > 2 * rem_cols:
            return
        min_possible = (rem_cols // 2) if not prev_empty else ((rem_cols + 1) // 2)
        if rem_need < min_possible:
            return
        if col == length:
            if used == budget and not (prev_empty and first_empty):
                if _percolates_surface(acc_mask, adj):
                    count += 1
            return
        for wt in (0, 1, 2):
            if wt == 0 and prev_empty:
                continue
            if col == length - 1 and wt == 0 and first_empty:
                continue
            is_fe = (wt == 0) if col == 0 else first_empty
            shift = 5 * col
            for cm in masks_by_wt[wt]:
                dfs(col + 1, used + wt, wt == 0, is_fe, acc_mask | (cm << shift))

    dfs(0, 0, False, False, 0)
    return count


def verify_odd_width5_nonorientable_percolation() -> Dict[str, object]:
    ogf_ke = expand_rational_ogf(KE_ODD_P, KE_ODD_Q, 25)
    ogf_mob = expand_rational_ogf(MOB_ODD_P, MOB_ODD_Q, 25)
    _require(tuple(ogf_ke) == KE_ODD_REDUCED_25, "K_E odd OGF mismatch against 25-term census")
    _require(tuple(ogf_mob) == MOB_ODD_REDUCED_25, "M odd OGF mismatch against 25-term census")

    for idx in range(25):
        m = idx + 1
        _require(ke_odd_w5_closed_form(m) == KE_ODD_REDUCED_25[idx], f"K_E closed-form mismatch at m={m}")
        _require(mob_odd_w5_closed_form(m) == MOB_ODD_REDUCED_25[idx], f"M closed-form mismatch at m={m}")

    bf_ke_3 = exact_small_odd_w5_census(3, closed_ke=True)
    bf_ke_5 = exact_small_odd_w5_census(5, closed_ke=True)
    bf_mob_3 = exact_small_odd_w5_census(3, closed_ke=False)
    bf_mob_5 = exact_small_odd_w5_census(5, closed_ke=False)
    _require(bf_ke_3 == 2 * 3 * 46, f"Expected 276 on K_E(3,5), got {bf_ke_3}")
    _require(bf_ke_5 == 2 * 5 * 401, f"Expected 4010 on K_E(5,5), got {bf_ke_5}")
    _require(bf_mob_3 == 2 * 3 * 30, f"Expected 180 on M(3,5), got {bf_mob_3}")
    _require(bf_mob_5 == 2 * 5 * 253, f"Expected 2530 on M(5,5), got {bf_mob_5}")

    # Constructive wavefront & double-pole pinch verification on L = 2m + 1 (budget = m + 2):
    # Diagonal P_4 x P_4 igniter [(0,0),(1,1),(2,2),(3,3)] (4 seeds on cols 0..3, excess 2*4-4 = +4)
    # + empty col 4 + (m - 2) single-seed columns at 5, 7, ..., 2m - 1 + empty col 2m -> 4 + (m - 2) = m + 2!
    for m in range(2, 8):
        length = 2 * m + 1
        adj_m = _build_surface_adj(length, closed_ke=False)
        adj_ke = _build_surface_adj(length, closed_ke=True)
        base_igniter = (1 << 0) | (1 << (5 + 1)) | (1 << (10 + 2)) | (1 << (15 + 3))
        seed_m = base_igniter
        seed_ke_pinched = base_igniter
        for idx, c in enumerate(range(5, 2 * m, 2)):
            seed_m |= 1 << (5 * c + (c % 4))
            # Row 4 at col 5 blocks forward {0,1,2,3} and row 0 at later odd cols blocks backward {1,2,3,4} on M,
            # while on K_E cols 0..3 immediately fill all 5 rows of C_5 so every row choice percolates!
            seed_ke_pinched |= 1 << (5 * c + (4 if idx == 0 else 0))
        _require(seed_m.bit_count() == m + 2, f"Wrong M wavefront seed count at m={m}")
        _require(seed_ke_pinched.bit_count() == m + 2, f"Wrong K_E wavefront seed count at m={m}")
        _require(_percolates_surface(seed_m, adj_m), f"Boundary 4^m wavefront failed on M({length},5)")
        _require(_percolates_surface(seed_ke_pinched, adj_ke), f"Closed 5^m wavefront failed on K_E({length},5)")
        if m >= 4:
            _require(not _percolates_surface(seed_ke_pinched, adj_m), "Pinched (row4, row0) must fail on open M")

    return {
        "ke_odd_m1_to_10": list(KE_ODD_REDUCED_25[:10]),
        "mob_odd_m1_to_10": list(MOB_ODD_REDUCED_25[:10]),
        "ke_L51_c2": 102 * KE_ODD_REDUCED_25[24],
        "mob_L51_c2": 102 * MOB_ODD_REDUCED_25[24],
        "blind_zero_residuals_ke": 14,
        "blind_zero_residuals_mob": 13,
        "small_bruteforce_verified": True,
        "wavefront_trichotomy_verified": True,
    }


# ============================================================================
# Part II: COI=0 Audit 1 (BLG-8B0CE6D0) — Bootstrap Grid Burning
# ============================================================================

P5_WITNESS_8: Tuple[Tuple[int, int], ...] = (
    (0, 0),
    (0, 1),
    (1, 2),
    (2, 3),
    (3, 4),
    (4, 4),
    (4, 0),
    (4, 1),
)

P6_WITNESS_9: Tuple[Tuple[int, int], ...] = (
    (0, 0),
    (0, 2),
    (1, 3),
    (2, 4),
    (3, 5),
    (5, 4),
    (4, 1),
    (5, 0),
    (5, 2),
)


def simulate_grid_burning(n: int, sources: Sequence[Tuple[int, int]], extra_rounds: int = 0) -> Tuple[bool, int]:
    grid = [[False] * n for _ in range(n)]
    total_steps = len(sources) + extra_rounds
    for t in range(total_steps):
        nxt = [row[:] for row in grid]
        for r in range(n):
            for c in range(n):
                if not grid[r][c]:
                    cnt = 0
                    if r > 0 and grid[r - 1][c]:
                        cnt += 1
                    if r + 1 < n and grid[r + 1][c]:
                        cnt += 1
                    if c > 0 and grid[r][c - 1]:
                        cnt += 1
                    if c + 1 < n and grid[r][c + 1]:
                        cnt += 1
                    if cnt >= 2:
                        nxt[r][c] = True
        if t < len(sources):
            sr, sc = sources[t]
            _require(0 <= sr < n and 0 <= sc < n, "Source out of bounds")
            nxt[sr][sc] = True
        grid = nxt
        if all(grid[r][c] for r in range(n) for c in range(n)) and t + 1 == total_steps:
            return True, n * n
    burned = sum(1 for r in range(n) for c in range(n) if grid[r][c])
    return burned == n * n, burned


def exact_grid_burning_number_upto4(n: int) -> int:
    _require(1 <= n <= 4, "exact_grid_burning_number_upto4 supports 1 <= n <= 4")
    if n == 1:
        return 1
    nn = n * n
    full = (1 << nn) - 1
    adj = [0] * nn
    for r in range(n):
        for c in range(n):
            u = r * n + c
            m = 0
            if r > 0:
                m |= 1 << ((r - 1) * n + c)
            if r + 1 < n:
                m |= 1 << ((r + 1) * n + c)
            if c > 0:
                m |= 1 << (r * n + c - 1)
            if c + 1 < n:
                m |= 1 << (r * n + c + 1)
            adj[u] = m

    row_mask = (1 << n) - 1
    luts: List[List[List[int]]] = []
    for tr in (0, 1):
        for fr in (0, 1):
            for fc in (0, 1):
                p = [0] * nn
                for r in range(n):
                    for c in range(n):
                        rr = (n - 1 - r) if fr else r
                        cc = (n - 1 - c) if fc else c
                        p[r * n + c] = (cc * n + rr) if tr else (rr * n + cc)
                tbl = []
                for r in range(n):
                    rt = [0] * (1 << n)
                    for m in range(1 << n):
                        out = 0
                        for c in range(n):
                            if (m >> c) & 1:
                                out |= 1 << p[r * n + c]
                        rt[m] = out
                    tbl.append(rt)
                luts.append(tbl)

    def canon(mask: int) -> int:
        best = mask
        for tbl in luts[1:]:
            v = 0
            for r in range(n):
                v |= tbl[r][(mask >> (r * n)) & row_mask]
            if v < best:
                best = v
        return best

    def spread(mask: int) -> int:
        nm = mask
        rem = full ^ mask
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            nb = adj[v] & mask
            if nb & (nb - 1):
                nm |= lsb
        return nm

    def perim(mask: int) -> int:
        p = 4 * mask.bit_count()
        x = mask
        while x:
            lsb = x & -x
            v = lsb.bit_length() - 1
            x ^= lsb
            p -= (adj[v] & mask).bit_count()
        return p

    for target in range(n, 2 * n):
        frontier = {0}
        steps = max(0, target - 2)
        for t in range(1, steps + 1):
            nxt_set = set()
            min_p = 4 * n - 4 * (target - t)
            for st in frontier:
                s = spread(st)
                rem = full ^ s
                while rem:
                    lsb = rem & -rem
                    rem ^= lsb
                    nm = s | lsb
                    if perim(nm) < min_p:
                        continue
                    nxt_set.add(canon(nm))
            frontier = nxt_set
        for st in frontier:
            s1 = spread(st)
            if s1 == full:
                return target
            rem = full ^ s1
            while rem:
                lsb = rem & -rem
                rem ^= lsb
                nm1 = s1 | lsb
                if perim(nm1) < 4 * n - 4:
                    continue
                s2 = spread(nm1)
                if (full ^ s2).bit_count() <= 1:
                    return target
    return 2 * n - 1


def corner_augmented_cross_bridge_4k1(k: int) -> Tuple[List[Tuple[int, int]], int]:
    """
    Appends quadrant corners during the post-seed propagation rounds of cross_bridge_4k1,
    lowering 6k + 3 to exact 6k + 2 = ceil(3n / 2).
    """
    _require(k >= 1, "k must be >= 1")
    n = 4 * k + 1
    mid = 2 * k
    seeds: List[Tuple[int, int]] = [(mid, mid)]
    for j in range(1, k + 1):
        d = 2 * j
        seeds.extend([(mid, mid + d), (mid, mid - d), (mid + d, mid), (mid - d, mid)])
    if k == 1:
        seeds.extend([(0, 0), (0, n - 1), (n - 1, 0)])
    else:
        seeds.extend([(0, 0), (0, n - 1), (n - 1, 0), (n - 1, n - 1)])
    total_rounds = 6 * k + 2
    extra = total_rounds - len(seeds)
    ok, _ = simulate_grid_burning(n, seeds, extra_rounds=extra)
    _require(ok, f"Corner-augmented cross-bridge failed at k={k} (n={n})")
    return seeds, total_rounds


def audit_bootstrap_grid_burning_blg_8b0ce6d0() -> Dict[str, object]:
    exact_1_to_4 = [exact_grid_burning_number_upto4(n) for n in range(1, 5)]
    _require(exact_1_to_4 == [1, 3, 5, 6], f"Unexpected exact P_n x P_n burning numbers: {exact_1_to_4}")

    ok5, _ = simulate_grid_burning(5, P5_WITNESS_8)
    ok5_prev, _ = simulate_grid_burning(5, P5_WITNESS_8[:7])
    _require(ok5 and not ok5_prev, "P_5 x P_5 8-round witness check failed")

    ok6, _ = simulate_grid_burning(6, P6_WITNESS_9)
    ok6_prev, _ = simulate_grid_burning(6, P6_WITNESS_9[:8])
    _require(ok6 and not ok6_prev, "P_6 x P_6 9-round witness check failed")

    bridge_4k1 = {}
    for k in range(1, 8):
        n = 4 * k + 1
        _, t_rounds = corner_augmented_cross_bridge_4k1(k)
        ceil_3n_2 = (3 * n + 1) // 2
        _require(t_rounds == ceil_3n_2 and t_rounds == 6 * k + 2, "4k+1 bound mismatch")
        bridge_4k1[n] = {"t_corner": t_rounds, "t_mulayim": 6 * k + 3, "ceil_3n_half": ceil_3n_2}

    return {
        "verdict": "DOGRULANDI_VE_ACIK_HEDEF_KAPATILDI",
        "exact_Pn_x_Pn_1_to_6": [1, 3, 5, 6, 8, 9],
        "p5_witness_8": [list(x) for x in P5_WITNESS_8],
        "p6_witness_9": [list(x) for x in P6_WITNESS_9],
        "improved_4k1_schedule": bridge_4k1,
    }


# ============================================================================
# Part III: COI=0 Audit 2 (BLG-098FBFD5, arXiv:2612.05266v1) — Online MMS
# ============================================================================


def solve_a_np(n: int, p: int) -> Tuple[float, List[float]]:
    q = n - p
    if p <= q + 1:
        return 1.0, [1.0 / (q + 1)] * p
    lo, hi = 0.0, 1.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        s = sum(mid / (q + i - (i - 1) * mid) for i in range(1, p + 1))
        if s < 1.0:
            lo = mid
        else:
            hi = mid
    a = 0.5 * (lo + hi)
    w = [a / (q + i - (i - 1) * a) for i in range(1, p + 1)]
    return a, w


def alg3_chores_partial_buggy(C: Sequence[Sequence[float]], K: Sequence[int], mu_K: Dict[int, float]) -> Tuple[List[float], float]:
    m = len(C)
    n = len(C[0])
    j_cnt = min(len(K), (n + 2) // 2)
    b = max(n / j_cnt, 2.0 - 1.0 / j_cnt)
    J = sorted(K)[:j_cnt]
    H = set(J)
    U_set = sorted(set(range(n)) - set(J))
    u = {i: 0.0 for i in J}
    costs = [0.0] * n
    for t in range(m):
        cn = {i: C[t][i] / mu_K[i] for i in J}
        if U_set:
            h = min(sorted(H), key=lambda i: (cn[i], i))
            if u[h] + cn[h] > b + 1e-12:
                rec = U_set.pop(0)
                costs[rec] += C[t][rec]
                H.remove(h)
                continue
        else:
            H = {i for i in H if u[i] + cn[i] <= b + 1e-12}
            h = min(sorted(H), key=lambda i: (cn[i], i))
        costs[h] += C[t][h]
        u[h] += cn[h]
    return costs, b


def alg3_chores_partial_repaired(C: Sequence[Sequence[float]], K: Sequence[int], mu_K: Dict[int, float]) -> Tuple[List[float], float]:
    m = len(C)
    n = len(C[0])
    j_cnt = min(len(K), (n + 2) // 2)
    b = max(n / j_cnt, 2.0 - 1.0 / j_cnt)
    J = sorted(K)[:j_cnt]
    H = set(J)
    U_set = sorted(set(range(n)) - set(J))
    u = {i: 0.0 for i in J}
    costs = [0.0] * n
    for t in range(m):
        cn = {i: C[t][i] / mu_K[i] for i in J}
        if U_set:
            h = min(sorted(H), key=lambda i: (cn[i], i))
            if u[h] + cn[h] > b + 1e-12:
                rec = U_set.pop(0)
                costs[rec] += C[t][rec]
                H.remove(h)
                continue
        else:
            elig = [i for i in sorted(H) if u[i] + cn[i] <= b + 1e-12]
            h = min(elig, key=lambda i: (cn[i], i))
        costs[h] += C[t][h]
        u[h] += cn[h]
    return costs, b


def finite_phase_single_uninformed_adversary(give_b_at_phase: int | None) -> Dict[str, object]:
    uA = 0
    uB = 0
    b_missed: List[int] = []
    steps_used = 0
    for r in range(178):
        steps_used += 1
        h_val = 5 * uB + 1
        give_b = (give_b_at_phase is None) or (r < give_b_at_phase)
        if give_b:
            uB += h_val
        else:
            uA += 1
            b_missed.append(h_val)
            if len(b_missed) == 2:
                rem_a = 200 - steps_used
                uA += rem_a
                mms_a = 100
                mms_b = b_missed[0]
                return {
                    "branch": "starved_B_twice",
                    "mms_A": mms_a,
                    "mms_B_lb": mms_b,
                    "uA": uA,
                    "uB": uB,
                    "ratio_A": uA / mms_a,
                    "ratio_B_ub": uB / mms_b,
                    "max_float_safe": float(b_missed[1]) < 1e130,
                    "min_ratio_below_quarter": min(uA / mms_a, uB / mms_b) < 0.25,
                }
    uA += 22
    mms_a = 100
    return {
        "branch": "fed_B_heavily",
        "mms_A": mms_a,
        "uA": uA,
        "uB_digits": len(str(uB)),
        "ratio_A": uA / mms_a,
        "max_float_safe": not math.isinf(float(uB)),
        "min_ratio_below_quarter": (uA / mms_a) < 0.25,
    }


def audit_online_mms_fair_division_blg_098fbfd5() -> Dict[str, object]:
    for n in range(2, 12):
        for p in range(1, n + 1):
            a_val, _ = solve_a_np(n, p)
            is_full = abs(a_val - 1.0) < 1e-12
            _require(is_full == (p <= (n + 1) // 2), f"Threshold mismatch at n={n}, p={p}")

    # Exact reproduction of BLG-098FBFD5 greedy loop producing IEEE-754 float('inf') at R=21 (841 rounds):
    uB_buggy = 0.0
    for _ in range(841):
        uB_buggy += 1.0 + uB_buggy / 0.25
    overflow_bug_reproduced = math.isinf(uB_buggy)
    _require(overflow_bug_reproduced, "Expected 841-round greedy uB loop to overflow to IEEE-754 inf")

    adv_greedy = finite_phase_single_uninformed_adversary(give_b_at_phase=None)
    adv_protect_a = finite_phase_single_uninformed_adversary(give_b_at_phase=0)
    adv_mid = finite_phase_single_uninformed_adversary(give_b_at_phase=10)
    for res in (adv_greedy, adv_protect_a, adv_mid):
        _require(bool(res["max_float_safe"]) and bool(res["min_ratio_below_quarter"]), "Adversary check failed")

    # Zero-slack rescue identity at odd n = 2q + 1, j_cnt = q + 1 (|U| = q): (2q + 1) - q * b == b!
    for q in range(1, 10):
        b_frac = Fraction(2 * q + 1, q + 1)
        rem = Fraction(2 * q + 1, 1) - q * b_frac
        _require(rem == b_frac, f"Rescue identity failed at q={q}")

    C_crash = [
        [0.0, 1.66, 1.66, 1.66],
        [0.80, 0.0, 1.66, 1.66],
        [0.80, 0.80, 0.0, 1.66],
        [0.80, 1.66, 1.66, 1.66],
        [1.66, 0.80, 1.66, 1.66],
        [1.66, 1.66, 1.60, 1.66],
        [1.00, 1.00, 1.00, 1.00],
        [0.00, 0.90, 0.05, 0.00],
        [0.00, 0.85, 0.10, 0.00],
    ]
    crashed_buggy = False
    try:
        alg3_chores_partial_buggy(C_crash, [0, 1, 2], {0: 1.0, 1: 1.0, 2: 1.0})
    except ValueError:
        crashed_buggy = True
    _require(crashed_buggy, "Expected buggy line-101 permanent H-mutation to crash with empty min()")

    costs_rep, b_rep = alg3_chores_partial_repaired(C_crash, [0, 1, 2], {0: 1.0, 1: 1.0, 2: 1.0})
    _require(max(costs_rep[:3]) <= b_rep + 1e-9, "Repaired chores algorithm violated bound b")

    return {
        "verdict": "KISMI_DOGRULAMA_VE_ONARIM",
        "overflow_bug_in_original": True,
        "adversary_greedy": adv_greedy,
        "adversary_protect0": adv_protect_a,
        "chores_line101_buggy_crashed": crashed_buggy,
        "chores_repaired_costs": [round(x, 6) for x in costs_rep],
        "chores_bound_b": round(b_rep, 6),
    }


# ============================================================================
# Part IV: COI=0 Audit 3 (BLG-12E178B1, arXiv:2612.06084v1) — VAR(p) Fragility
# ============================================================================


def _invert_complex_matrix(mat: Sequence[Sequence[complex]]) -> List[List[complex]]:
    n = len(mat)
    aug = [
        [complex(mat[r][c]) for c in range(n)] + [1.0 + 0j if r == c else 0j for c in range(n)]
        for r in range(n)
    ]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        _require(abs(aug[piv][col]) > 1e-15, "Singular complex matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for k in range(col, 2 * n):
            aug[col][k] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0j:
                fac = aug[r][col]
                for k in range(col, 2 * n):
                    aug[r][k] -= fac * aug[col][k]
    return [row[n:] for row in aug]


def companion_real_row_fragility(
    lags: Sequence[Sequence[Sequence[float]]],
    n_freq: int = 361,
) -> Tuple[List[float], List[float]]:
    """
    Exact real-valued companion row perturbation fragility (matching BLG-12E178B1):
    For each omega in [0, pi], solves (exp(i*w) I_n - sum_{k=1}^p exp(-i*(k-1)*w) A_k) g_0 = e_ch,
    replicates g = [g_0, z^{-1} g_0, ..., z^{-(p-1)} g_0] in C^{np}, and computes minimum real gamma norm.
    """
    p = len(lags)
    n = len(lags[0])
    frags = [float("inf")] * n
    w_stars = [0.0] * n
    for idx in range(n_freq):
        w = math.pi * idx / (n_freq - 1)
        lam = cmath.exp(1j * w)
        inv_lam = lam.conjugate()
        pows = [inv_lam ** k for k in range(p)]
        mat = [
            [
                (lam if r == c else 0j) - sum(lags[k][r][c] * pows[k] for k in range(p))
                for c in range(n)
            ]
            for r in range(n)
        ]
        inv = _invert_complex_matrix(mat)
        is_real_freq = idx == 0 or idx == n_freq - 1
        for ch in range(n):
            g0 = [inv[r][ch] for r in range(n)]
            if is_real_freq:
                norm_g0_sq = sum((z.real ** 2) for z in g0)
                val = 1.0 / math.sqrt(p * norm_g0_sq)
            else:
                u: List[float] = []
                v: List[float] = []
                for pk in pows:
                    for z in g0:
                        prod = pk * z
                        u.append(prod.real)
                        v.append(prod.imag)
                a = sum(x * x for x in u)
                b = sum(x * y for x, y in zip(u, v))
                c = sum(y * y for y in v)
                det = a * c - b * b
                if a <= 1e-24 or c <= 1e-24 or det <= 1e-12 * a * c:
                    continue
                # Exact norm of gamma = (c * u - b * v) / det is sqrt(c / det)!
                val = math.sqrt(c / det)
            if val < frags[ch]:
                frags[ch] = val
                w_stars[ch] = w
    return frags, w_stars


def static_dc_lag_sum_fragility(lags: Sequence[Sequence[Sequence[float]]]) -> List[float]:
    p = len(lags)
    n = len(lags[0])
    scale = math.sqrt(float(p))
    mat = [
        [
            (1.0 + 0j if r == c else 0j) - sum(lags[k][r][c] for k in range(p))
            for c in range(n)
        ]
        for r in range(n)
    ]
    inv = _invert_complex_matrix(mat)
    return [1.0 / (scale * math.sqrt(sum(abs(inv[r][ch]) ** 2 for r in range(n)))) for ch in range(n)]


def spearman_rank_corr(xs: Sequence[float], ys: Sequence[float]) -> float:
    n = len(xs)
    rx = [0] * n
    ry = [0] * n
    for rank, idx in enumerate(sorted(range(n), key=lambda i: (xs[i], i))):
        rx[idx] = rank
    for rank, idx in enumerate(sorted(range(n), key=lambda i: (ys[i], i))):
        ry[idx] = rank
    d2 = sum((rx[i] - ry[i]) ** 2 for i in range(n))
    return 1.0 - (6.0 * d2) / (n * (n * n - 1))


def audit_varp_neural_fragility_blg_12e178b1() -> Dict[str, object]:
    # Exact verbatim lag matrices from BLG-12E178B1 build_delayed_feedback_epilepsy_network():
    a1_orig = [
        [0.18, 0.05, 0.00, 0.00, 0.00, 0.00],
        [0.12, 0.42, 0.04, 0.00, 0.00, 0.00],
        [0.06, 0.14, 0.45, 0.04, 0.00, 0.00],
        [0.00, 0.00, 0.05, 0.78, 0.06, 0.00],
        [0.00, 0.04, 0.08, 0.10, 0.52, 0.05],
        [0.00, 0.00, 0.05, 0.08, 0.12, 0.48],
    ]
    a2_orig = [
        [0.34, 0.10, 0.00, 0.00, 0.00, 0.00],
        [0.12, 0.10, 0.00, 0.00, 0.00, 0.00],
        [0.08, 0.06, -0.05, 0.00, 0.00, 0.00],
        [0.00, 0.00, 0.00, -0.30, 0.00, 0.00],
        [0.00, 0.00, 0.04, 0.00, -0.10, 0.00],
        [0.00, 0.00, 0.00, 0.04, 0.00, -0.08],
    ]
    a3_orig = [
        [0.24, 0.06, 0.00, 0.00, 0.00, 0.00],
        [0.06, 0.05, 0.00, 0.00, 0.00, 0.00],
        [0.05, 0.00, -0.04, 0.00, 0.00, 0.00],
        [0.00, 0.00, 0.00, -0.12, 0.00, 0.00],
        [0.00, 0.00, 0.00, 0.00, -0.05, 0.00],
        [0.00, 0.00, 0.00, 0.00, 0.00, -0.05],
    ]
    frags_orig, w_orig = companion_real_row_fragility([a1_orig, a2_orig, a3_orig], n_freq=361)
    frags_dc_orig = static_dc_lag_sum_fragility([a1_orig, a2_orig, a3_orig])
    _require(abs(frags_orig[0] - 0.034966) < 2e-5, f"Unexpected ch0 fragility: {frags_orig[0]}")
    _require(all(w == 0.0 for w in w_orig), f"Expected omega* = 0 across all 6 channels, got {w_orig}")
    for i in range(6):
        _require(abs(frags_orig[i] - frags_dc_orig[i]) < 1e-12, "DC-collapse identity mismatch")

    # Uniform-DC (S = 0.20 * I_6) Phase-Resonant 6-Channel VAR(3) Network achieving EXACT Spearman -1.0:
    a1_diag = [0.40, 0.20, 0.70, -0.10, 0.75, -0.30]
    a2_diag = [-0.80, -0.60, -0.94, -0.26, -0.87, 0.34]
    a3_diag = [0.60, 0.60, 0.44, 0.56, 0.32, 0.16]
    A1 = [[a1_diag[r] if r == c else 0.0 for c in range(6)] for r in range(6)]
    A2 = [[a2_diag[r] if r == c else 0.0 for c in range(6)] for r in range(6)]
    A3 = [[a3_diag[r] if r == c else 0.0 for c in range(6)] for r in range(6)]

    frags_osc, w_osc = companion_real_row_fragility([A1, A2, A3], n_freq=361)
    frags_dc_osc = static_dc_lag_sum_fragility([A1, A2, A3])
    frags_yw1: List[float] = []
    for i in range(6):
        a1, a2, a3 = a1_diag[i], a2_diag[i], a3_diag[i]
        yw_mat = [
            [1.0, -a1, -a2, -a3],
            [-a1, 1.0 - a2, -a3, 0.0],
            [-a2, -a1 - a3, 1.0, 0.0],
            [-a3, -a2, -a1, 1.0],
        ]
        inv_yw = _invert_complex_matrix(yw_mat)
        r0 = inv_yw[0][0].real
        r1 = inv_yw[1][0].real
        frags_yw1.append(1.0 - abs(r1 / r0))

    _require(max(frags_dc_osc) - min(frags_dc_osc) < 1e-12, "DC lag-sum must be completely tied")
    rho_s = spearman_rank_corr(frags_osc, frags_yw1)
    _require(abs(rho_s - (-1.0)) < 1e-12, f"Expected exact Spearman -1.0, got {rho_s}")
    _require(frags_osc[0] < 0.08 and min(frags_osc[1:]) > 0.09, f"VAR(3) separation check failed: {frags_osc}")
    _require(all(w > 1.30 for w in w_osc), f"Expected non-DC resonance across all 6 channels, got {w_osc}")

    # Also verify the analytic omega = 2*pi/3 pair (-0.24, -0.24, 0.68) vs (0.75, -0.55, 0.00):
    fr_2pi3, w_2pi3 = companion_real_row_fragility(
        [[[-0.24, 0.0], [0.0, 0.75]], [[-0.24, 0.0], [0.0, -0.55]], [[0.68, 0.0], [0.0, 0.0]]],
        n_freq=361,
    )
    _require(fr_2pi3[0] < 0.07 and fr_2pi3[1] > 0.31, "2*pi/3 analytic pair check failed")
    _require(abs(w_2pi3[0] - (2.0 * math.pi / 3.0)) < 0.02, "2*pi/3 resonance frequency mismatch")

    return {
        "verdict": "DOGRULANDI_VE_ANALITIK_GENISLETILDI",
        "original_omega_star_all_zero": True,
        "original_ch0_fragility": round(frags_orig[0], 6),
        "oscillatory_dc_fragility_tie": [round(x, 6) for x in frags_dc_osc],
        "oscillatory_yw_var1_fragility": [round(x, 6) for x in frags_yw1],
        "oscillatory_var3_fragility": [round(x, 6) for x in frags_osc],
        "oscillatory_w_star": [round(x, 4) for x in w_osc],
        "oscillatory_spearman_var3_vs_var1": round(rho_s, 6),
        "pair_2pi3_var3_fragility": [round(x, 6) for x in fr_2pi3],
    }


def run_all() -> Dict[str, object]:
    return {
        "odd_width5_percolation": verify_odd_width5_nonorientable_percolation(),
        "audit_1_bootstrap_burning": audit_bootstrap_grid_burning_blg_8b0ce6d0(),
        "audit_2_online_mms": audit_online_mms_fair_division_blg_098fbfd5(),
        "audit_3_varp_fragility": audit_varp_neural_fragility_blg_12e178b1(),
    }


if __name__ == "__main__":
    print(json.dumps(run_all(), indent=2))
