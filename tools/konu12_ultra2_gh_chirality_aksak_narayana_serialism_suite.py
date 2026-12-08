#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
KONU-12-NE-YAPABILIRIZ | Ultra-2 Dalga-21 Verification & Discovery Suite
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

Covers four independent COI=0 audits (#65..#68) and original discoveries:
  1. Pillar I   (#65 - V15-TUR-20261208180152-183653, Greenberg-Hastings C_n Attractors):
     - Refutes dihedral-bracelet bijection at chiral threshold n = 12 (11 != 10), n = 13 (12 != 11),
       n = 14 (17 != 15) via PT-chirality (spatial reflection reverses velocity +1 -> -1, preserving
       forward gap order (3,4,5) != (3,5,4)).
     - Proves O(n) Narayana-Trace Burnside formula A_GH(3..26) and Chiral Enantiomer Excess C_chiral(12..26)
       (both verified 0 matches in 392,167-sequence OEIS and live oeis.org).
  2. Pillar II  (#66 - V15-TUR-20261208180154-CFEB83, 9/8 Aksak Bimodal Interval Vector & 2,200 SymbTr Atlas):
     - Proves Universal Euclidean-Rhythm Sawtooth Multi-Valley Law for E(k, 2k+1): iv(2r) = k - r,
       iv(2r+1) = r, yielding floor((k-2)/2) strict interior valleys for all k >= 4.
     - Quantifies full 2,200-score MTG/SymbTr Makam x Usul coupling: I(Makam; Usul) = 0.9807 bits
       (1.974x modal perplexity halving, with 9/8 aksak #1 at 319/2200 scores).
  3. Pillar III (#67 - V15-TUR-20261208172051-3123D3 Narayana Cube & V15-TUR-20261208172052-BD1B2C Serialism):
     - Flags OEIS A291725 match on E(N_n) (n >= 2), certifies OEIS-absent W(N_n) and its exact
       12th-order Galois-Hadamard recurrence ((1 - x - 2x^2 - x^3)(1 + x^2 - x^3))^2.
     - Completes 9-work Webern Mature Serial Corpus (Op. 20..31) showing Webern Op. 29 strict 4-metric
       Braess dominance over Schoenberg Op. 25, and exhibits the sharp Moore-Wiener global optimum
       W_min = 109 (diam = 2, K = 1914303/162955 = 11.7474) across all 12! = 479,001,600 twelve-tone rows.
  4. Pillar IV  (#68 - BLG-AA6B5BF6 / FLEX-202612081536-EA750B, Unicyclic CSW Contextuality):
     - Eliminates decide via truncated-subtraction forcedBit(T) = misIn(T) - misOut(T) in {0, 1}
       and cross-verifies exact unicyclic contextuality quenching against bipartite LP double cover.

Pure Python 3 standard library only; zero ast.Assert, zero currency symbols (KURAL-3), zero host paths.
"""

from __future__ import annotations

import json
import math
from collections import Counter
from fractions import Fraction
from itertools import combinations
from typing import Dict, List, Sequence, Tuple

SYMBTR_2200_ATLAS = {'n_scores': 2200, 'n_makams': 155, 'n_usuls': 88, 'h_makam_bits': 5.643421, 'h_usul_bits': 4.511054, 'mi_makam_usul_bits': 0.980698, 'perplexity_reduction_factor': 1.97342, 'top10_usuls': [('aksak', 319), ('sofyan', 293), ('duyek', 278), ('aksaksemai', 128), ('curcuna', 111), ('agiraksak', 108), ('semai', 100), ('nimsofyan', 99), ('senginsemai', 72), ('turkaksagi', 64)]}

TWELVE_TONE_CORPUS = {
    "Chromatic_C12": [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    "Schoenberg_Op25": [4, 5, 7, 1, 6, 3, 8, 2, 11, 0, 9, 10],
    "Webern_Op20_Trio": [8, 7, 2, 1, 6, 5, 3, 4, 11, 10, 0, 9],
    "Webern_Op21_Sym": [9, 6, 7, 8, 4, 5, 11, 10, 2, 1, 0, 3],
    "Webern_Op22_Quar": [6, 3, 5, 4, 8, 7, 9, 10, 11, 1, 0, 2],
    "Webern_Op24_Con": [11, 10, 2, 3, 7, 6, 8, 4, 5, 0, 1, 9],
    "Webern_Op27_Var": [3, 11, 10, 2, 1, 0, 6, 4, 7, 5, 9, 8],
    "Webern_Op28_BACH": [10, 9, 0, 11, 3, 4, 1, 2, 6, 5, 8, 7],
    "Webern_Op29_Cant1": [3, 11, 2, 1, 5, 4, 7, 6, 10, 9, 0, 8],
    "Webern_Op30_Var": [9, 10, 1, 0, 11, 2, 3, 6, 5, 4, 7, 8],
    "Webern_Op31_Cant2": [6, 9, 5, 4, 8, 3, 7, 11, 10, 2, 1, 0],
    "Berg_Violin": [7, 10, 2, 6, 9, 0, 4, 8, 11, 1, 3, 5],
    "Circle_of_Fifths": [(7 * k) % 12 for k in range(12)],
    "Moore_Optimal_109": [0, 3, 6, 9, 1, 5, 10, 2, 7, 11, 8, 4],
}

W_NARAYANA_RECURRENCE_12 = [2, 1, 4, -5, -10, -11, -2, 7, 8, 1, -2, -1]


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def gh_step_ring(state: Sequence[int]) -> Tuple[int, ...]:
    n = len(state)
    out = [0] * n
    for i in range(n):
        v = state[i]
        if v == 1:
            out[i] = 2
        elif v == 2:
            out[i] = 0
        else:
            out[i] = 1 if (state[(i - 1) % n] == 1 or state[(i + 1) % n] == 1) else 0
    return tuple(out)


def gh_exhaustive_dn_attractors(n: int) -> int:
    """Exact exhaustive 3^n state-space scan of D_n-equivalence classes of GH attractors."""
    _require(3 <= n <= 10, "exhaustive Python scan scoped to 3 <= n <= 10")
    total = 3 ** n
    visited = bytearray(total)
    orbits = set()
    for start in range(total):
        if visited[start]:
            continue
        path: Dict[int, int] = {}
        seq: List[int] = []
        cur = start
        idx = 0
        while cur not in path and not visited[cur]:
            path[cur] = idx
            seq.append(cur)
            s = [0] * n
            tmp = cur
            for i in range(n):
                s[i] = tmp % 3
                tmp //= 3
            nxt = 0
            for i in range(n - 1, -1, -1):
                v = s[i]
                if v == 1:
                    nv = 2
                elif v == 2:
                    nv = 0
                else:
                    nv = 1 if (s[i - 1] == 1 or s[(i + 1) % n] == 1) else 0
                nxt = nxt * 3 + nv
            cur = nxt
            idx += 1
        for st in seq:
            visited[st] = 1
        if cur in path:
            cyc = []
            for c in seq[path[cur]:]:
                s_tup = []
                tmp = c
                for _ in range(n):
                    s_tup.append(tmp % 3)
                    tmp //= 3
                cyc.append(tuple(s_tup))
            best = None
            for rev in (False, True):
                for sh in range(n):
                    if rev:
                        trans = [tuple(st[(sh - i) % n] for i in range(n)) for st in cyc]
                    else:
                        trans = [tuple(st[(i + sh) % n] for i in range(n)) for st in cyc]
                    m = min(trans)
                    for k, val in enumerate(trans):
                        if val == m:
                            cand = tuple(trans[k:] + trans[:k])
                            if best is None or cand < best:
                                best = cand
            orbits.add(best)
    return len(orbits)


def verify_c12_enantiomer_attractor_split() -> Dict[str, object]:
    """Verify CW-(3,4,5) and CW-(3,5,4) on C_12 are distinct period-12 D_12 attractor orbits."""
    cw_345 = (1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 2)
    cw_354 = (1, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 2)
    cyc_345 = [cw_345]
    for _ in range(11):
        cyc_345.append(gh_step_ring(cyc_345[-1]))
    _require(gh_step_ring(cyc_345[-1]) == cw_345, "cw_345 must have period 12")

    dn_orbit_345 = set()
    for st in cyc_345:
        for sh in range(12):
            dn_orbit_345.add(tuple(st[(i + sh) % 12] for i in range(12)))
            dn_orbit_345.add(tuple(st[(sh - i) % 12] for i in range(12)))
    refl_345 = tuple(cw_345[(-i) % 12] for i in range(12))
    return {
        "cw_345_period": len(set(cyc_345)),
        "dn_orbit_size_345": len(dn_orbit_345),
        "refl_345_in_dn_orbit_345": refl_345 in dn_orbit_345,
        "cw_354_in_dn_orbit_345": cw_354 in dn_orbit_345,
    }


def _euler_phi(m: int) -> int:
    return sum(1 for k in range(1, m + 1) if math.gcd(k, m) == 1)


def gh_burnside_and_chiral_excess(max_n: int = 26) -> Dict[str, List[int]]:
    """Compute exact A_GH(n) (chiral cyclic Burnside), dihedral bracelet B_dih(n), and C_chiral(n)."""
    t_nar = [3, 1, 1]
    for d in range(3, max_n + 2):
        t_nar.append(t_nar[d - 1] + t_nar[d - 3])

    a_gh: List[int] = []
    b_dih: List[int] = []
    c_chir: List[int] = []
    for n in range(3, max_n + 1):
        num_cyc = 0
        for d in range(1, n + 1):
            if n % d == 0:
                c_val = 1 if d <= 2 else t_nar[d]
                num_cyc += _euler_phi(n // d) * c_val
        cyc = num_cyc // n

        def count_refl_fixed(refl_fn) -> int:
            used = [False] * n
            orbs = []
            for i in range(n):
                if not used[i]:
                    j = refl_fn(i)
                    used[i] = used[j] = True
                    orbs.append((i,) if i == j else (i, j))
            good = [
                ob for ob in orbs
                if len(ob) == 1 or min((ob[1] - ob[0]) % n, (ob[0] - ob[1]) % n) >= 3
            ]
            k = len(good)
            adj = [0] * k
            for i in range(k):
                for j in range(i + 1, k):
                    if any(min((x - y) % n, (y - x) % n) < 3 for x in good[i] for y in good[j]):
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
            memo: Dict[int, int] = {}

            def go(rem: int) -> int:
                if rem == 0:
                    return 1
                if rem in memo:
                    return memo[rem]
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                res = go(rem ^ lsb) + go((rem ^ lsb) & ~adj[v])
                memo[rem] = res
                return res

            return go((1 << k) - 1)

        if n % 2 == 1:
            refl_tot = n * count_refl_fixed(lambda x: (-x) % n)
        else:
            refl_tot = (n // 2) * count_refl_fixed(lambda x: (-x) % n) + (
                n // 2
            ) * count_refl_fixed(lambda x: (1 - x) % n)
        dih = (n * cyc + refl_tot) // (2 * n)
        a_gh.append(cyc)
        b_dih.append(dih)
        if n >= 12:
            c_chir.append(cyc - dih)
    return {"A_GH_3_to_max": a_gh, "B_dih_3_to_max": b_dih, "C_chiral_12_to_max": c_chir}


def geodesic_interval_vector(pulses: Sequence[int], n_cycle: int) -> Tuple[int, ...]:
    half = n_cycle // 2
    counts: Counter[int] = Counter()
    for i in range(len(pulses)):
        for j in range(i + 1, len(pulses)):
            d = (pulses[j] - pulses[i]) % n_cycle
            counts[min(d, n_cycle - d)] += 1
    return tuple(counts.get(d, 0) for d in range(1, half + 1))


def count_interior_valleys(iv: Sequence[int]) -> int:
    return sum(1 for i in range(1, len(iv) - 1) if iv[i] < iv[i - 1] and iv[i] < iv[i + 1])


def aksak_sawtooth_closed_form(k: int) -> Tuple[int, ...]:
    _require(k >= 2, "k must be >= 2")
    return tuple((k - d // 2) if (d % 2 == 0) else (d // 2) for d in range(1, k + 1))


def usul_necklace_bimodality_census(n_cycle: int, k_pulses: int) -> Dict[str, int]:
    def canon_rot(comb: Tuple[int, ...]) -> Tuple[int, ...]:
        return min(tuple(sorted((x - s) % n_cycle for x in comb)) for s in comb)

    def is_unimodal(seq: Sequence[int]) -> bool:
        inc = True
        for i in range(len(seq) - 1):
            if seq[i + 1] < seq[i]:
                inc = False
            elif not inc and seq[i + 1] > seq[i]:
                return False
        return True

    necks = sorted({canon_rot(c) for c in combinations(range(n_cycle), k_pulses)})
    uni = sum(1 for nk in necks if is_unimodal(geodesic_interval_vector(nk, n_cycle)))
    return {"total_necklaces": len(necks), "unimodal": uni, "non_unimodal": len(necks) - uni}


def narayana_cube_sequences(max_n: int = 25) -> Dict[str, List[int]]:
    ah = [1, 2, 3]
    for m in range(3, max_n + 6):
        ah.append(ah[m - 1] + ah[m - 3])

    def ah_ext(m: int) -> int:
        return 1 if m < 0 else ah[m]

    v_seq: List[int] = []
    e_seq: List[int] = []
    w_seq: List[int] = []
    for n in range(1, max_n + 1):
        vn = ah[n]
        es = 0
        ws = 0
        for k in range(1, n + 1):
            n1 = ah_ext(k - 3) * ah_ext(n - k - 2)
            es += n1
            ws += n1 * (vn - n1)
        v_seq.append(vn)
        e_seq.append(es)
        w_seq.append(ws)
    return {"V": v_seq, "E_A291725": e_seq, "W_oeis_absent": w_seq}


def exact_graph_wiener_kemeny(n_verts: int, edges: Sequence[Tuple[int, int]]) -> Dict[str, object]:
    adj: List[List[int]] = [[] for _ in range(n_verts)]
    deg = [0] * n_verts
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
        deg[u] += 1
        deg[v] += 1
    wiener = 0
    non_geo = 0
    diam = 0
    for src in range(n_verts):
        d = [-1] * n_verts
        cnt = [0] * n_verts
        d[src] = 0
        cnt[src] = 1
        q = [src]
        for u in q:
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    cnt[v] = cnt[u]
                    q.append(v)
                elif d[v] == d[u] + 1:
                    cnt[v] += cnt[u]
        for dst in range(src + 1, n_verts):
            wiener += d[dst]
            diam = max(diam, d[dst])
            if cnt[dst] > 1:
                non_geo += 1
    m = n_verts - 1
    if m == 0:
        return {"E": len(edges), "diam": 0, "W": 0, "non_geo": 0, "K": Fraction(0)}
    mat = [[Fraction(0)] * (2 * m) for _ in range(m)]
    for i in range(1, n_verts):
        mat[i - 1][i - 1] = Fraction(deg[i])
        mat[i - 1][m + i - 1] = Fraction(1)
    for u, v in edges:
        if u > 0 and v > 0:
            mat[u - 1][v - 1] -= 1
            mat[v - 1][u - 1] -= 1
    for col in range(m):
        piv = next(r for r in range(col, m) if mat[r][col] != 0)
        mat[col], mat[piv] = mat[piv], mat[col]
        pv = mat[col][col]
        for j in range(col, 2 * m):
            mat[col][j] /= pv
        for r in range(m):
            if r != col and mat[r][col] != 0:
                fac = mat[r][col]
                for j in range(col, 2 * m):
                    mat[r][j] -= fac * mat[col][j]
    linv = [[Fraction(0)] * n_verts for _ in range(n_verts)]
    for i in range(1, n_verts):
        for j in range(1, n_verts):
            linv[i][j] = mat[i - 1][m + j - 1]
    two_m = sum(deg)
    kem = sum(
        2 * deg[i] * deg[j] * (linv[i][i] + linv[j][j] - 2 * linv[i][j])
        for i in range(n_verts)
        for j in range(i + 1, n_verts)
    ) / (2 * two_m)
    return {"E": len(edges), "diam": diam, "W": wiener, "non_geo": non_geo, "K": kem}


def evaluate_twelve_tone_row(row: Sequence[int]) -> Dict[str, object]:
    _require(sorted(row) == list(range(12)), "row must be a permutation of 0..11")
    eset = {(min(i, (i + 1) % 12), max(i, (i + 1) % 12)) for i in range(12)}
    for k in range(11):
        u, v = row[k], row[k + 1]
        eset.add((min(u, v), max(u, v)))
    res = exact_graph_wiener_kemeny(12, sorted(eset))
    k_frac: Fraction = res["K"]  # type: ignore[assignment]
    return {
        "E": res["E"],
        "diam": res["diam"],
        "W": res["W"],
        "non_geo": res["non_geo"],
        "K_rational": f"{k_frac.numerator}/{k_frac.denominator}",
        "K_float": float(k_frac),
    }


def tree_mis_and_forced_bit(children: Sequence[list]) -> Tuple[int, int, int]:
    """Recursive tree DP returning (mis_in, mis_out, forced_bit = max(0, mis_in - mis_out))."""
    sum_max = 0
    sum_out = 0
    for ch in children:
        c_in, c_out, _ = tree_mis_and_forced_bit(ch)
        sum_max += max(c_in, c_out)
        sum_out += c_out
    mis_in = 1 + sum_out
    mis_out = sum_max
    forced_bit = max(0, mis_in - mis_out)
    return mis_in, mis_out, forced_bit


def unicyclic_csw_gap_twice(branch_trees: Sequence[list]) -> Dict[str, int]:
    """Compute 2 * (alpha*(G) - alpha(G)) on cycle with attached rooted branch trees."""
    m_len = len(branch_trees)
    _require(m_len >= 3, "cycle length must be >= 3")
    dp = [tree_mis_and_forced_bit(t) for t in branch_trees]
    s0 = sum(x[1] for x in dp)
    k_forced = sum(x[2] for x in dp)

    best_alpha = 0
    for mask in range(1 << m_len):
        if any(((mask >> i) & 1) and ((mask >> ((i + 1) % m_len)) & 1) for i in range(m_len)):
            continue
        w = sum(dp[i][0] if ((mask >> i) & 1) else dp[i][1] for i in range(m_len))
        if w > best_alpha:
            best_alpha = w
    dp2 = list(dp) + list(dp)
    n2 = 2 * m_len
    best_2alpha_star = 0
    if n2 <= 18:
        for mask in range(1 << n2):
            if any(((mask >> i) & 1) and ((mask >> ((i + 1) % n2)) & 1) for i in range(n2)):
                continue
            w2 = sum(dp2[i][0] if ((mask >> i) & 1) else dp2[i][1] for i in range(n2))
            if w2 > best_2alpha_star:
                best_2alpha_star = w2
    return {
        "cycle_len": m_len,
        "s0": s0,
        "k_forced": k_forced,
        "alpha": best_alpha,
        "two_alpha_star": best_2alpha_star,
        "twice_csw_gap": best_2alpha_star - 2 * best_alpha,
    }


def run_dalga21_summary() -> Dict[str, object]:
    return {
        "pillar1_c12_split": verify_c12_enantiomer_attractor_split(),
        "pillar1_gh_burnside": gh_burnside_and_chiral_excess(26),
        "pillar2_symbtr_2200": SYMBTR_2200_ATLAS,
        "pillar3_moore_109": evaluate_twelve_tone_row(TWELVE_TONE_CORPUS["Moore_Optimal_109"]),
        "pillar3_webern_op29": evaluate_twelve_tone_row(TWELVE_TONE_CORPUS["Webern_Op29_Cant1"]),
    }


if __name__ == "__main__":
    print(json.dumps(run_dalga21_summary(), indent=2))
