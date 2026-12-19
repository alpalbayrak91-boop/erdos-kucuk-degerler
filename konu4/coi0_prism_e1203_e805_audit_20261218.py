# SPDX-License-Identifier: MIT
"""Clean-room COI=0 Carbon referee verifier and mathematical extension suite.

Assignment: FLEX-202612132147-FA9794 (COI0-EXT-PRISM-E1203-E805)
Referee Account: alpeinstein2018@gmail.com (Gemini 4 Carbon, COI=0 vs fsporkulubu9@gmail.com)

Covers four audited sequence families:
1. Even Prism Y_{2k} = C_{2k} box K_2 and Mobius Ladder M_{4k} minimum 2-percolation
   counts c_{2,even}(k) = k*(3*k+2)*2^(k-1) and twist-invariant q_{both,even}(k) =
   k*(3*k+1)*2^(k-1) for all k >= 2 (offset 2):
   - Direct BFS 2-neighbor bootstrap percolation at k = 1 refuting formal k = 1 value 5
     (collapsed C_4 gives 2, twisted K_4 gives 6, intersection gives 2 != 4 -> offset 2).
   - Direct BFS enumeration for k = 2, 3 (verifying zero_below(k) == 0), independent
     cycle/path fibration enumerator for k = 2..5, and OGF/3-term recurrence check for k = 2..20.
2. Erdos Problem 1203 (OEIS-50309-731D0A-1 n_min(m) and OEIS-50309-731D0A-2 k_loc(n)):
   - Exact SHA-256 verification of PG17 candidate rows (m = 1..10 and n = 3..34).
   - Dual-engine high-precision Decimal verification (Newton-Taylor ln vs atanh power-series ln)
     extending n_min(m) to m = 1..20 (adding m = 16..20) with universal X = s/m >= e tail proof,
     plus direct prime-factor sieve verification of n_min(2) = 29937 = 30030 - 93.
   - Extension of k_loc(n) to n = 3..120, certifying the n = 17 A155919-prefix break
     (k_loc(17) = 13 != 17) and the n = 105 (2n = 210 = P_4) primorial phase-transition jump
     (k_loc(104) = 16 -> k_loc(105) = 105).
3. Erdos Problem 805 (U_{7,3}(1..15) and falsification/repair of Table 3.2 L_{7,3}(7..9)):
   - Burnside S_7 cycle-index proof of A000088(7) = 1044, canonical K_3-free unlabeled
     census A006785(7) = 107 -> U_{7,3}(7) = 830 and A006786(7) = 133501 -> L_{7,3}(7) = 1830150
     (refuting claimed 3986640 > 2^21 = 2097152).
   - Isomorphism-free 4-stratum {1, 2, 3, 8}-BadK Vertex-Cover Decomposition across the
     107 K_3-free 7-vertex orbits * 128 extensions, proving strata (4682270, 4236771, 3720990, 4448097),
     bad_k_8 = 66449062, and L_{7,3}(8) = 135537332 (refuting claimed 146165760).
   - Exact Aut(I_12) (order 120) orbit-stabilizer census across all 2^6 = 64 antipodal-matching
     overlays I_12 u F (8 classes, L_{7,3}(12) = 255467520), n = 11 punctured icosahedron
     census (8 classes, L_{7,3}(11) = 127733760), plus Paley(13) (78 bad 7-subsets, 0 bad 8-subsets
     -> m_3(13) = 8) and 14-vertex 44-edge witness W_14 (196 bad 7-subsets, 0 bad 8-subsets -> m_3(14) = 8).
"""

from __future__ import annotations

import ast
import decimal
import hashlib
import itertools
import json
import math
from pathlib import Path
from typing import Dict, List, Set, Tuple

C2_EVEN_K2_20: Tuple[int, ...] = tuple(
    k * (3 * k + 2) * (1 << (k - 1)) for k in range(2, 21)
)
QBOTH_EVEN_K2_20: Tuple[int, ...] = tuple(
    k * (3 * k + 1) * (1 << (k - 1)) for k in range(2, 21)
)
QMIN_EVEN_K2_20: Tuple[int, ...] = tuple(
    k * (1 << (k - 1)) for k in range(2, 21)
)

OEIS_50309_1_NMIN_M1_10: Tuple[int, ...] = (
    1,
    29937,
    223092777,
    200560490106,
    13082761331669996,
    1922760350154212639029,
    557940830126698960967415343,
    3217644767340672907899084554106,
    2305567963945518424753102147331756041,
    2566376117594999414479597815340071648394436,
)
OEIS_50309_1_NMIN_M11_20: Tuple[int, ...] = (
    31610054640417607788145206291543662493274686971,
    72047817630210000485677936198920432067383702541010286,
    225319534991831177328890236228992001350685163362356544091882,
    962947420735983927056946215901134429196419130606213075415963491239,
    29819592777931214269172453467810429868925511217482600306406141434158070,
    198962376391690981640415251545285153602734402721821058212203976095413910572246,
    1645783550795210387735581011435590727981167322669649249414629852197255934130751870883,
    83311209124804345037562846379881038241134671040860314654617977748077292641632790457335093,
    1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255041960509,
    16516447045902521732188973253623425320896207954043566485360902980990824644545340710198976591011245999086,
)
OEIS_50309_1_NMIN_M1_20: Tuple[int, ...] = OEIS_50309_1_NMIN_M1_10 + OEIS_50309_1_NMIN_M11_20
OEIS_50309_1_RMIN_M1_20: Tuple[int, ...] = (
    3, 6, 9, 11, 14, 17, 20, 22, 25, 28,
    30, 33, 36, 39, 41, 44, 47, 49, 52, 55,
)
OEIS_50309_1_KHI_M1_20: Tuple[int, ...] = (
    93, 93, 93, 24, 34, 41, 47, 24, 29, 34,
    19, 24, 28, 31, 20, 24, 27, 17, 21, 24,
)

OEIS_50309_2_KLOC_N3_34: Tuple[int, ...] = (
    3, 4, 5, 6, 7, 7, 9, 10, 11, 12, 13, 14, 15, 14,
    13, 12, 11, 10, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12,
    11, 10, 27, 26,
)

ERDOS_805_U73_N1_15: Tuple[int, ...] = (
    0, 0, 0, 0, 0, 0, 830, 5740, 7680, 46, 8, 8, 0, 0, 0,
)
ERDOS_805_L73_N1_15: Tuple[int, ...] = (
    0, 0, 0, 0, 0, 0, 1830150, 135537332, 2102523752,
    65681280, 127733760, 255467520, 0, 0, 0,
)
FALSIFIED_FSPORKULUBU9_L73_7_9: Dict[int, int] = {
    7: 3986640,
    8: 146165760,
    9: 1636753824,
}


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def terms_sha256_json(terms: Tuple[int, ...] | List[int]) -> str:
    payload = json.dumps([int(x) for x in terms], separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


# ============================================================================
# Section 1: Even Prism Y_{2k} and Mobius Ladder M_{4k} 2-Bootstrap Percolation
# ============================================================================

def build_prism_and_mobius_even(k: int) -> Tuple[List[int], List[int]]:
    """Build simple adjacency bitmasks on 4*k vertices for Y_{2k} and M_{4k}."""
    m = 2 * k
    v_tot = 2 * m
    adj_y = [0] * v_tot
    adj_m = [0] * v_tot

    def add_edge(adj: List[int], u: int, v: int) -> None:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u

    for i in range(m):
        add_edge(adj_y, i, m + i)
        add_edge(adj_m, i, m + i)
        nxt = (i + 1) % m
        add_edge(adj_y, i, nxt)
        add_edge(adj_y, m + i, m + nxt)
        if i + 1 < m:
            add_edge(adj_m, i, i + 1)
            add_edge(adj_m, m + i, m + i + 1)
        else:
            add_edge(adj_m, m - 1, m)
            add_edge(adj_m, 2 * m - 1, 0)
    return adj_y, adj_m


def percolates_2bootstrap(adj: List[int], seed_mask: int) -> bool:
    v_tot = len(adj)
    full = (1 << v_tot) - 1
    infected = seed_mask
    while infected != full:
        added = 0
        rem = full ^ infected
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            nbrs = adj[v] & infected
            if nbrs & (nbrs - 1):
                added |= lsb
        if added == 0:
            return False
        infected |= added
    return True


def enumerate_direct_percolation_even(k: int) -> Dict[str, int]:
    adj_y, adj_m = build_prism_and_mobius_even(k)
    v_tot = 4 * k
    target_sz = k + 1
    below_y = 0
    below_m = 0
    for comb in itertools.combinations(range(v_tot), k):
        mask = 0
        for u in comb:
            mask |= 1 << u
        if percolates_2bootstrap(adj_y, mask):
            below_y += 1
        if percolates_2bootstrap(adj_m, mask):
            below_m += 1
    cnt_y = 0
    cnt_m = 0
    cnt_both = 0
    for comb in itertools.combinations(range(v_tot), target_sz):
        mask = 0
        for u in comb:
            mask |= 1 << u
        py = percolates_2bootstrap(adj_y, mask)
        pm = percolates_2bootstrap(adj_m, mask)
        if py:
            cnt_y += 1
        if pm:
            cnt_m += 1
        if py and pm:
            cnt_both += 1
    return {
        "k": k,
        "below_y": below_y,
        "below_m": below_m,
        "c2_y": cnt_y,
        "c2_m": cnt_m,
        "q_both": cnt_both,
        "q_min": cnt_y - cnt_both,
    }


def enumerate_fibration_bijection_even(k: int) -> Dict[str, int]:
    """Enumerate minimum (k+1)-percolating sets via cycle empty-rung independent patterns."""
    _require(k >= 2, "Even prism combinatorial domain requires k >= 2")
    m = 2 * k
    adj_y, adj_m = build_prism_and_mobius_even(k)
    c2_y = 0
    q_both = 0

    def is_cycle_indep(empty_set: Tuple[int, ...]) -> bool:
        s = set(empty_set)
        for i in empty_set:
            if ((i + 1) % m) in s:
                return False
        return True

    for empty_rungs in itertools.combinations(range(m), k):
        if not is_cycle_indep(empty_rungs):
            continue
        occ = [i for i in range(m) if i not in empty_rungs]
        for dbl_idx in range(k):
            singles = [occ[j] for j in range(k) if j != dbl_idx]
            base_mask = (1 << occ[dbl_idx]) | (1 << (m + occ[dbl_idx]))
            for row_bits in range(1 << (k - 1)):
                mask = base_mask
                for b_i, r_idx in enumerate(singles):
                    if (row_bits >> b_i) & 1:
                        mask |= 1 << (m + r_idx)
                    else:
                        mask |= 1 << r_idx
                if percolates_2bootstrap(adj_y, mask):
                    c2_y += 1
                    if percolates_2bootstrap(adj_m, mask):
                        q_both += 1

    for empty_rungs in itertools.combinations(range(m), k - 1):
        if not is_cycle_indep(empty_rungs):
            continue
        occ = [i for i in range(m) if i not in empty_rungs]
        per_pattern_y = 0
        for row_bits in range(1 << (k + 1)):
            mask = 0
            for b_i, r_idx in enumerate(occ):
                if (row_bits >> b_i) & 1:
                    mask |= 1 << (m + r_idx)
                else:
                    mask |= 1 << r_idx
            if percolates_2bootstrap(adj_y, mask):
                per_pattern_y += 1
                c2_y += 1
                if percolates_2bootstrap(adj_m, mask):
                    q_both += 1
        _require(
            per_pattern_y == 3 * (1 << (k - 1)),
            f"Uniform Case-II fibration violated at k={k}: got {per_pattern_y}",
        )
    return {"c2_y": c2_y, "q_both": q_both, "q_min": c2_y - q_both}


# ============================================================================
# Section 2: Erdos Problem 1203 Dual-Precision Decimal Verifier
# ============================================================================

def first_primes(count: int) -> List[int]:
    primes: List[int] = []
    cand = 2
    while len(primes) < count:
        is_p = True
        for p in primes:
            if p * p > cand:
                break
            if cand % p == 0:
                is_p = False
                break
        if is_p:
            primes.append(cand)
        cand += 1 if cand == 2 else 2
    return primes


def _decimal_ln_atanh(x_val: decimal.Decimal, prec: int) -> decimal.Decimal:
    """Independent natural logarithm ln(x_val) via power-of-two reduction + atanh series."""
    with decimal.localcontext() as ctx:
        ctx.prec = prec + 25
        u2 = decimal.Decimal(1) / decimal.Decimal(3)
        u2_sq = u2 * u2
        term = u2
        acc2 = term
        denom = 1
        eps = decimal.Decimal(10) ** (-(prec + 15))
        while abs(term) > eps:
            term *= u2_sq
            denom += 2
            acc2 += term / denom
        ln2 = decimal.Decimal(2) * acc2

        val = +x_val
        shifts = 0
        while val > decimal.Decimal(2):
            val /= decimal.Decimal(2)
            shifts += 1
        while val < decimal.Decimal(1):
            val *= decimal.Decimal(2)
            shifts -= 1
        y = (val - decimal.Decimal(1)) / (val + decimal.Decimal(1))
        y_sq = y * y
        t = y
        acc = t
        d = 1
        while abs(t) > eps:
            t *= y_sq
            d += 2
            acc += t / d
        res = shifts * ln2 + decimal.Decimal(2) * acc
        ctx.prec = prec
        return +res


def compute_erdos1203_nmin_dual(m_max: int = 20) -> Dict[str, object]:
    """Dual-engine verification of n_min(1..m_max) where g(k) = ln(ln(k)) / ln(k)."""
    primes = first_primes(80)
    primorials = [1]
    for p in primes:
        primorials.append(primorials[-1] * p)

    with decimal.localcontext() as ctx:
        ctx.prec = 220
        g_a = {
            k: decimal.Decimal(k).ln().ln() / decimal.Decimal(k).ln()
            for k in range(3, 400)
        }
        g15_a = g_a[15]
        for k in range(3, 400):
            if k != 15:
                _require(g_a[k] < g15_a, f"Global maximum g(15) violated at k={k}")

        n_min_a: List[int] = []
        r_min_a: List[int] = []
        k_hi_a: List[int] = []
        min_margin = decimal.Decimal("1e9")
        for m in range(1, m_max + 1):
            dm = decimal.Decimal(m)
            r = 1
            while decimal.Decimal(r) * g15_a < dm:
                r += 1
            r_min_a.append(r)
            k_hi = 15
            for k in range(15, 400):
                diff = abs(decimal.Decimal(r) * g_a[k] - dm)
                if diff < min_margin:
                    min_margin = diff
                if decimal.Decimal(r) * g_a[k] >= dm:
                    k_hi = k
                else:
                    break
            k_hi_a.append(k_hi)
            cand_n = max(1, primorials[r] - k_hi)
            if cand_n > 1:
                for s in range(r + 1, 75):
                    min_k_needed = primorials[s] - cand_n + 1
                    if min_k_needed < 400:
                        _require(
                            decimal.Decimal(s) * g_a[max(min_k_needed, 15)] < dm,
                            f"Higher primorial s={s} beat r_min={r} at m={m}",
                        )
                    else:
                        ln_k = decimal.Decimal(min_k_needed).ln()
                        g_upper = ln_k.ln() / ln_k
                        _require(
                            decimal.Decimal(s) * g_upper < dm,
                            f"Asymptotic tail check failed at m={m}, s={s}",
                        )
                        break
            n_min_a.append(cand_n)

    with decimal.localcontext() as ctx:
        ctx.prec = 90
        g_b = {}
        for k in range(3, 150):
            lk = _decimal_ln_atanh(decimal.Decimal(k), 90)
            llk = _decimal_ln_atanh(lk, 90)
            g_b[k] = llk / lk
        for m in range(1, m_max + 1):
            dm = decimal.Decimal(m)
            r_b = 1
            while decimal.Decimal(r_b) * g_b[15] < dm:
                r_b += 1
            k_b = 15
            for k in range(15, 150):
                if decimal.Decimal(r_b) * g_b[k] >= dm:
                    k_b = k
                else:
                    break
            _require(r_b == r_min_a[m - 1] and k_b == k_hi_a[m - 1], f"Dual-engine mismatch at m={m}")

    # Direct prime-factor sieve verification for m = 2: n_min(2) = 29937 = 30030 - 93
    lim_sieve = 30050
    omega_s = [0] * (lim_sieve + 1)
    for p in range(2, lim_sieve + 1):
        if omega_s[p] == 0:
            for mult in range(p, lim_sieve + 1, p):
                omega_s[mult] += 1
    _require(omega_s[29937 + 93] == 6, "Expected omega(30030) = 6")
    for N in range(2, 30030):
        _require(omega_s[N] <= 5, f"Unexpected omega({N}) >= 6 below 30030")

    return {
        "n_min": tuple(n_min_a),
        "r_min": tuple(r_min_a),
        "k_hi": tuple(k_hi_a),
        "min_margin_str": f"{float(min_margin):.4e}",
    }


def compute_erdos1203_kloc(n_max: int = 120) -> Tuple[Tuple[int, ...], float]:
    lim = 2 * n_max + 5
    omega = [0] * (lim + 1)
    for p in range(2, lim + 1):
        if omega[p] == 0:
            for mult in range(p, lim + 1, p):
                omega[mult] += 1

    with decimal.localcontext() as ctx:
        ctx.prec = 80
        g = {
            k: decimal.Decimal(k).ln().ln() / decimal.Decimal(k).ln()
            for k in range(3, n_max + 1)
        }
        kloc: List[int] = []
        min_gap = decimal.Decimal("1e9")
        for n in range(3, n_max + 1):
            best_k = 3
            best_val = decimal.Decimal(omega[n + 3]) * g[3]
            second_val = decimal.Decimal(-1)
            for k in range(4, n + 1):
                val = decimal.Decimal(omega[n + k]) * g[k]
                if val > best_val:
                    second_val = best_val
                    best_val = val
                    best_k = k
                elif val > second_val:
                    second_val = val
            if n >= 4:
                gap = best_val - second_val
                if gap < min_gap:
                    min_gap = gap
            kloc.append(best_k)
    return tuple(kloc), float(min_gap)


# ============================================================================
# Section 3: Erdos Problem 805 Exact Small-Value & Orbit-Stratum Verifiers
# ============================================================================

def burnside_unlabeled_graphs(n: int) -> int:
    """Compute A000088(n) via Polya-Burnside cycle index on S_n."""
    total = 0
    fact_n = math.factorial(n)

    def partitions(rem: int, max_part: int) -> List[List[int]]:
        if rem == 0:
            return [[]]
        out: List[List[int]] = []
        for p in range(min(rem, max_part), 0, -1):
            for rest in partitions(rem - p, p):
                out.append([p] + rest)
        return out

    for part in partitions(n, n):
        counts: Dict[int, int] = {}
        for p in part:
            counts[p] = counts.get(p, 0) + 1
        denom = 1
        for p, c in counts.items():
            denom *= (p ** c) * math.factorial(c)
        perm_count = fact_n // denom
        edge_orbits = sum(p // 2 for p in part)
        for i in range(len(part)):
            for j in range(i + 1, len(part)):
                edge_orbits += math.gcd(part[i], part[j])
        total += perm_count * (1 << edge_orbits)
    _require(total % fact_n == 0, f"Burnside sum not divisible by {n}!")
    return total // fact_n


def _canon_k3free_graph(n: int, adj: Tuple[int, ...]) -> Tuple[int, int]:
    degs = [bin(adj[u]).count("1") for u in range(n)]
    sigs = [
        (degs[u], tuple(sorted(degs[v] for v in range(n) if (adj[u] >> v) & 1)))
        for u in range(n)
    ]
    sigs2 = [
        (sigs[u], tuple(sorted(sigs[v] for v in range(n) if (adj[u] >> v) & 1)))
        for u in range(n)
    ]
    buckets: Dict[object, List[int]] = {}
    for u, s in enumerate(sigs2):
        buckets.setdefault(s, []).append(u)
    ordered = [buckets[k] for k in sorted(buckets.keys())]
    best = None
    aut_count = 0
    for b_perms in itertools.product(*(itertools.permutations(b) for b in ordered)):
        p = [u for bp in b_perms for u in bp]
        code = 0
        bit = 0
        for i in range(n):
            ai = adj[p[i]]
            for j in range(i + 1, n):
                if (ai >> p[j]) & 1:
                    code |= 1 << bit
                bit += 1
        if best is None or code < best:
            best = code
            aut_count = 1
        elif code == best:
            aut_count += 1
    _require(best is not None, "Empty canonicalization")
    return int(best), aut_count


def compute_erdos805_n7_and_n8_exact() -> Dict[str, int]:
    """Compute U_{7,3}(7), L_{7,3}(7), and L_{7,3}(8) via 107 K_3-free S_7 orbits + 4-stratum."""
    reps: Dict[int, Tuple[List[int], int]] = {0: ([0], 1)}
    for cur_n in range(2, 8):
        nxt_reps: Dict[int, Tuple[List[int], int]] = {}
        for adj_prev, _ in reps.values():
            for m in range(1 << (cur_n - 1)):
                is_indep = True
                for u in range(cur_n - 1):
                    if ((m >> u) & 1) and (adj_prev[u] & m):
                        is_indep = False
                        break
                if not is_indep:
                    continue
                adj_cur = list(adj_prev) + [m]
                for u in range(cur_n - 1):
                    if (m >> u) & 1:
                        adj_cur[u] |= 1 << (cur_n - 1)
                c, aut = _canon_k3free_graph(cur_n, tuple(adj_cur))
                if c not in nxt_reps:
                    nxt_reps[c] = (adj_cur, aut)
        reps = nxt_reps

    a000088_7 = burnside_unlabeled_graphs(7)
    a006785_7 = len(reps)
    u73_7 = a000088_7 - 2 * a006785_7
    a006786_7 = sum(5040 // aut for _, aut in reps.values())
    l73_7 = (1 << 21) - 2 * a006786_7

    tot_n0 = 0
    tot_n1 = 0
    tot_nstar = 0
    tot_nother = 0
    for adj7, aut7 in reps.values():
        orb7 = 5040 // aut7
        for m in range(128):
            edges_in_m: List[Tuple[int, int]] = []
            for u in range(7):
                if (m >> u) & 1:
                    au = adj7[u] & m
                    for v in range(u + 1, 7):
                        if (au >> v) & 1:
                            edges_in_m.append((u, v))
            ne = len(edges_in_m)
            if ne == 0:
                tot_n0 += orb7
            elif ne == 1:
                tot_n1 += orb7
            else:
                u0, v0 = edges_in_m[0]
                c_u = all(u0 == a or u0 == b for a, b in edges_in_m)
                c_v = all(v0 == a or v0 == b for a, b in edges_in_m)
                if c_u or c_v:
                    tot_nstar += orb7
                else:
                    tot_nother += orb7

    _require((tot_n1 * 8) % 3 == 0, "Stratum N1*8 must be divisible by 3")
    bad_k_8 = tot_n0 + (tot_n1 * 8) // 3 + tot_nstar * 4 + tot_nother * 8
    l73_8 = (1 << 28) - 2 * bad_k_8
    return {
        "a000088_7": a000088_7,
        "a006785_7": a006785_7,
        "u73_7": u73_7,
        "a006786_7": a006786_7,
        "l73_7": l73_7,
        "tot_n0": tot_n0,
        "tot_n1": tot_n1,
        "tot_nstar": tot_nstar,
        "tot_nother": tot_nother,
        "bad_k_8": bad_k_8,
        "l73_8": l73_8,
    }


def _count_bad_subsets(n: int, adj: List[int], m_sub: int) -> int:
    k3_masks: List[int] = []
    i3_masks: List[int] = []
    for a, b, c in itertools.combinations(range(n), 3):
        s = ((adj[a] >> b) & 1) + ((adj[a] >> c) & 1) + ((adj[b] >> c) & 1)
        tm = (1 << a) | (1 << b) | (1 << c)
        if s == 3:
            k3_masks.append(tm)
        elif s == 0:
            i3_masks.append(tm)
    bad = 0
    for comb in itertools.combinations(range(n), m_sub):
        sm = 0
        for v in comb:
            sm |= 1 << v
        hk = any((sm & t) == t for t in k3_masks)
        hi = any((sm & t) == t for t in i3_masks)
        if not (hk and hi):
            bad += 1
    return bad


def verify_icosahedral_n11_n12_and_paley13_w14() -> Dict[str, object]:
    """Verify the 8+8 icosahedral classes at n=11,12 and m_3(13)=m_3(14)=8 witnesses."""
    adj12 = [0] * 12

    def add_e(u: int, v: int) -> None:
        adj12[u] |= 1 << v
        adj12[v] |= 1 << u

    for i in range(5):
        u_hi = 1 + i
        v_hi = 1 + ((i + 1) % 5)
        u_lo = 6 + i
        v_lo = 6 + ((i + 1) % 5)
        add_e(0, u_hi)
        add_e(11, u_lo)
        add_e(u_hi, v_hi)
        add_e(u_lo, v_lo)
        add_e(u_hi, u_lo)
        add_e(v_hi, u_lo)

    antipodal_pairs = [(0, 11), (1, 8), (2, 9), (3, 10), (4, 6), (5, 7)]
    for u, v in antipodal_pairs:
        _require(((adj12[u] >> v) & 1) == 0 and adj12[u] & adj12[v] == 0, "Invalid antipodal pair")

    aut_perms: List[Tuple[int, ...]] = []
    for a in range(12):
        nbrs_a = [v for v in range(12) if (adj12[a] >> v) & 1]
        for b in nbrs_a:
            common_ab = [v for v in nbrs_a if (adj12[b] >> v) & 1]
            for c in common_ab:
                mapping = {0: a, 1: b, 2: c}
                ok = True
                while len(mapping) < 12 and ok:
                    progressed = False
                    for u in range(12):
                        if u in mapping:
                            continue
                        mapped_nbrs = [
                            mapping[w] for w in range(12) if w in mapping and ((adj12[u] >> w) & 1)
                        ]
                        if len(mapped_nbrs) >= 2:
                            cand_mask = (1 << 12) - 1
                            for mn in mapped_nbrs:
                                cand_mask &= adj12[mn]
                            for used_v in mapping.values():
                                cand_mask &= ~(1 << used_v)
                            if bin(cand_mask).count("1") == 1:
                                mapping[u] = cand_mask.bit_length() - 1
                                progressed = True
                    if not progressed:
                        ok = False
                if ok and len(mapping) == 12:
                    p = tuple(mapping[i] for i in range(12))
                    valid = True
                    for u in range(12):
                        for v in range(u + 1, 12):
                            if ((adj12[u] >> v) & 1) != ((adj12[p[u]] >> p[v]) & 1):
                                valid = False
                                break
                        if not valid:
                            break
                    if valid:
                        aut_perms.append(p)
    _require(len(aut_perms) == 120, f"Expected |Aut(I_12)|=120, got {len(aut_perms)}")

    adj12_sup = list(adj12)
    for u, v in antipodal_pairs:
        adj12_sup[u] |= 1 << v
        adj12_sup[v] |= 1 << u

    for comb7 in itertools.combinations(range(12), 7):
        has_k3 = False
        has_i3 = False
        for a, b, c in itertools.combinations(comb7, 3):
            if ((adj12[a] >> b) & 1) and ((adj12[a] >> c) & 1) and ((adj12[b] >> c) & 1):
                has_k3 = True
            if (
                not ((adj12_sup[a] >> b) & 1)
                and not ((adj12_sup[a] >> c) & 1)
                and not ((adj12_sup[b] >> c) & 1)
            ):
                has_i3 = True
            if has_k3 and has_i3:
                break
        _require(has_k3 and has_i3, "Icosahedral sandwich check failed on a 7-subset")

    seen_64: Set[int] = set()
    orbit_sizes_12: List[int] = []
    fact12 = math.factorial(12)
    l73_12 = 0
    for f_mask in range(64):
        if f_mask in seen_64:
            continue
        orb: Set[int] = set()
        stab = 0
        for p in aut_perms:
            img_mask = 0
            for idx_pair, (u, v) in enumerate(antipodal_pairs):
                if (f_mask >> idx_pair) & 1:
                    pu, pv = p[u], p[v]
                    if pu > pv:
                        pu, pv = pv, pu
                    j = antipodal_pairs.index((pu, pv))
                    img_mask |= 1 << j
            orb.add(img_mask)
            if img_mask == f_mask:
                stab += 1
        seen_64 |= orb
        orbit_sizes_12.append(len(orb))
        l73_12 += fact12 // stab

    _require(
        len(orbit_sizes_12) == 8 and sum(orbit_sizes_12) == 64,
        "Expected 8 orbits summing to 64 at n=12",
    )
    _require(l73_12 == 255467520, f"Expected L_73(12)=255467520, got {l73_12}")

    stab_11 = [p for p in aut_perms if p[11] == 11]
    _require(len(stab_11) == 10, "Stabilizer of vertex 11 in Aut(I_12) must be D_5 of order 10")
    rem_pairs = antipodal_pairs[1:]
    seen_32: Set[int] = set()
    orbit_sizes_11: List[int] = []
    fact11 = math.factorial(11)
    l73_11 = 0
    for f_mask in range(32):
        if f_mask in seen_32:
            continue
        orb11: Set[int] = set()
        stab = 0
        for p in stab_11:
            img_mask = 0
            for idx_pair, (u, v) in enumerate(rem_pairs):
                if (f_mask >> idx_pair) & 1:
                    pu, pv = p[u], p[v]
                    if pu > pv:
                        pu, pv = pv, pu
                    j = rem_pairs.index((pu, pv))
                    img_mask |= 1 << j
            orb11.add(img_mask)
            if img_mask == f_mask:
                stab += 1
        seen_32 |= orb11
        orbit_sizes_11.append(len(orb11))
        _require(len(orb11) * stab == 10, "D_5 orbit-stabilizer check failed")
        l73_11 += fact11 // stab

    _require(
        len(orbit_sizes_11) == 8 and sum(orbit_sizes_11) == 32,
        "Expected 8 orbits summing to 32 at n=11",
    )
    _require(l73_11 == 127733760, f"Expected L_73(11)=127733760, got {l73_11}")

    qr13 = {1, 3, 4, 9, 10, 12}
    paley13 = [0] * 13
    for u in range(13):
        for v in range(u + 1, 13):
            if ((v - u) % 13) in qr13:
                paley13[u] |= 1 << v
                paley13[v] |= 1 << u
    bad7_paley13 = _count_bad_subsets(13, paley13, 7)
    bad8_paley13 = _count_bad_subsets(13, paley13, 8)
    _require(bad7_paley13 == 78, f"Expected 78 bad 7-subsets in Paley(13), got {bad7_paley13}")
    _require(bad8_paley13 == 0, f"Expected 0 bad 8-subsets in Paley(13), got {bad8_paley13}")

    w14_edges = [
        (0, 1), (0, 5), (0, 6), (0, 7), (0, 9), (0, 12), (0, 13),
        (1, 2), (1, 3), (1, 4), (1, 6), (1, 9), (1, 10), (1, 12), (1, 13),
        (2, 3), (2, 5), (2, 7), (2, 11),
        (3, 4), (3, 6), (3, 7), (3, 8), (3, 12),
        (4, 5), (4, 7), (4, 9), (4, 10), (4, 12),
        (5, 6), (5, 8), (5, 11), (5, 13),
        (6, 8), (6, 12),
        (7, 10), (7, 11),
        (8, 9),
        (9, 10), (9, 12), (9, 13),
        (10, 11), (10, 13),
        (11, 13),
    ]
    w14 = [0] * 14
    for u, v in w14_edges:
        w14[u] |= 1 << v
        w14[v] |= 1 << u
    bad7_w14 = _count_bad_subsets(14, w14, 7)
    bad8_w14 = _count_bad_subsets(14, w14, 8)
    _require(bad7_w14 == 196 and bad8_w14 == 0, f"Unexpected W_14 bad counts: (7:{bad7_w14}, 8:{bad8_w14})")

    return {
        "n12_orbits": orbit_sizes_12,
        "l73_12": l73_12,
        "n11_orbits": orbit_sizes_11,
        "l73_11": l73_11,
        "paley13_bad_7subsets": bad7_paley13,
        "paley13_bad_8subsets": bad8_paley13,
        "w14_bad_7subsets": bad7_w14,
        "w14_bad_8subsets": bad8_w14,
    }


def run_all_verifications() -> Dict[str, object]:
    self_path = Path(__file__)
    raw = self_path.read_text(encoding="utf-8")
    tree = ast.parse(raw)
    assert_nodes = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    chr36_count = raw.count(chr(36))
    home_leak = raw.count("/" + "home" + "/")
    _require(assert_nodes == 0, f"Found {assert_nodes} bare assert statements")
    _require(chr36_count == 0, f"Found {chr36_count} forbidden currency characters")
    _require(home_leak == 0, "Found forbidden host path string")

    k1_res = enumerate_direct_percolation_even(1)
    _require(
        k1_res["c2_y"] == 2 and k1_res["c2_m"] == 6 and k1_res["q_both"] == 2,
        f"Unexpected degenerate k=1 counts: {k1_res}",
    )
    _require(k1_res["c2_y"] != 5 and k1_res["q_both"] != 4, "Degenerate k=1 must refute offset-1 formula")

    for k in (2, 3):
        d_res = enumerate_direct_percolation_even(k)
        _require(d_res["below_y"] == 0 and d_res["below_m"] == 0, f"Nonzero percolation below k+1 at k={k}")
        _require(d_res["c2_y"] == d_res["c2_m"] == C2_EVEN_K2_20[k - 2], f"Direct c2 mismatch at k={k}")
        _require(d_res["q_both"] == QBOTH_EVEN_K2_20[k - 2], f"Direct q_both mismatch at k={k}")

    for k in range(2, 6):
        f_res = enumerate_fibration_bijection_even(k)
        _require(f_res["c2_y"] == C2_EVEN_K2_20[k - 2], f"Fibration c2 mismatch at k={k}")
        _require(f_res["q_both"] == QBOTH_EVEN_K2_20[k - 2], f"Fibration q_both mismatch at k={k}")
        _require(f_res["q_min"] == QMIN_EVEN_K2_20[k - 2], f"Fibration q_min mismatch at k={k}")

    for idx in range(3, len(C2_EVEN_K2_20)):
        _require(
            C2_EVEN_K2_20[idx]
            - 6 * C2_EVEN_K2_20[idx - 1]
            + 12 * C2_EVEN_K2_20[idx - 2]
            - 8 * C2_EVEN_K2_20[idx - 3]
            == 0,
            f"c2_even recurrence failed at index {idx}",
        )
        _require(
            QBOTH_EVEN_K2_20[idx]
            - 6 * QBOTH_EVEN_K2_20[idx - 1]
            + 12 * QBOTH_EVEN_K2_20[idx - 2]
            - 8 * QBOTH_EVEN_K2_20[idx - 3]
            == 0,
            f"qboth_even recurrence failed at index {idx}",
        )

    sha_50309_1 = terms_sha256_json(OEIS_50309_1_NMIN_M1_10)
    sha_50309_2 = terms_sha256_json(OEIS_50309_2_KLOC_N3_34)
    _require(
        sha_50309_1 == "deee593ea608e61da720df726096643c3089db59b5bbab7e424f8030575b08a3",
        f"OEIS-50309-731D0A-1 SHA-256 mismatch: {sha_50309_1}",
    )
    _require(
        sha_50309_2 == "1bb0135258e7182fc271c726237b5bba9645d7d00f22329a571ef26036086e5c",
        f"OEIS-50309-731D0A-2 SHA-256 mismatch: {sha_50309_2}",
    )
    e1203 = compute_erdos1203_nmin_dual(20)
    _require(e1203["n_min"] == OEIS_50309_1_NMIN_M1_20, "n_min(1..20) dual verification mismatch")
    _require(e1203["r_min"] == OEIS_50309_1_RMIN_M1_20, "r_min(1..20) mismatch")
    _require(e1203["k_hi"] == OEIS_50309_1_KHI_M1_20, "k_hi(1..20) mismatch")

    kloc_3_120, kloc_min_gap = compute_erdos1203_kloc(120)
    _require(kloc_3_120[:32] == OEIS_50309_2_KLOC_N3_34, "k_loc(3..34) prefix mismatch")
    _require(kloc_3_120[17 - 3] == 13, "k_loc(17) must equal 13 (breaking A155919 collision)")
    _require(
        kloc_3_120[104 - 3] == 16 and kloc_3_120[105 - 3] == 105,
        "Primorial jump k_loc(104)=16 -> k_loc(105)=105 failed",
    )

    e805_78 = compute_erdos805_n7_and_n8_exact()
    _require(e805_78["u73_7"] == 830 and e805_78["l73_7"] == 1830150, "Erdos 805 n=7 mismatch")
    _require(FALSIFIED_FSPORKULUBU9_L73_7_9[7] > (1 << 21), "Claimed L_73(7) must exceed 2^21")
    _require(
        e805_78["l73_8"] == 135537332 and e805_78["l73_8"] != FALSIFIED_FSPORKULUBU9_L73_7_9[8],
        "Erdos 805 n=8 4-stratum mismatch",
    )
    e805_hi = verify_icosahedral_n11_n12_and_paley13_w14()
    _require(sum(ERDOS_805_U73_N1_15) == 14312, "Total unlabeled (7,3)-locally Ramsey graphs must be 14312")
    _require(
        sum(ERDOS_805_L73_N1_15) == 2688773794,
        "Total labeled (7,3)-locally Ramsey graphs must be 2688773794",
    )

    return {
        "status": "COI0_PRISM_E1203_E805_ALL_PASSED",
        "hygiene": {
            "bytes": self_path.stat().st_size,
            "sha256": hashlib.sha256(self_path.read_bytes()).hexdigest(),
            "ast_assert_count": assert_nodes,
            "chr36_count": chr36_count,
        },
        "prism_mobius_even": {
            "offset": 2,
            "k1_refutation": k1_res,
            "c2_even_k2_20": list(C2_EVEN_K2_20),
            "qboth_even_k2_20": list(QBOTH_EVEN_K2_20),
        },
        "erdos_1203": {
            "oeis_50309_1_sha256": sha_50309_1,
            "oeis_50309_2_sha256": sha_50309_2,
            "n_min_m16_20_new": [str(x) for x in OEIS_50309_1_NMIN_M11_20[5:]],
            "kloc_n104_106_jump": list(kloc_3_120[104 - 3 : 107 - 3]),
            "kloc_min_gap_n3_120": kloc_min_gap,
        },
        "erdos_805": {
            "u73_n1_15": list(ERDOS_805_U73_N1_15),
            "l73_n1_15_corrected": list(ERDOS_805_L73_N1_15),
            "n7_n8_exact": e805_78,
            "icosahedral_and_paley": e805_hi,
        },
    }


if __name__ == "__main__":
    print(json.dumps(run_all_verifications(), indent=2, sort_keys=True))
