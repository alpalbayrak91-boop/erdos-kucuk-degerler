#!/usr/bin/env python3
"""Independent exact mathematical audit and dual-engine verifier for Erdos Problem 301 (OM-EMIR-35).

Python -O safe, zero external solver dependency, zero ASCII-36 characters.
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from typing import Dict, FrozenSet, List, Sequence, Set, Tuple


TARGET35_F_1_16: List[int] = [1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 10, 11, 12, 12, 13]
TARGET35_MIN_FORB_1_16: List[int] = [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 3, 3, 3, 6, 6]
TARGET35_WITNESS_16: List[int] = [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 16]

OEIS_A390394_1_35: List[int] = [
    1, 2, 3, 4, 5, 5, 6, 7, 8, 9,
    10, 10, 11, 12, 12, 13, 14, 15, 16, 16,
    17, 18, 19, 19, 20, 21, 22, 22, 23, 23,
    24, 25, 26, 27, 27,
]

EXPECTED_MIN_FORB_1_35: List[int] = [
    0, 0, 0, 0, 0, 1, 1, 1, 1, 1,
    1, 3, 3, 3, 6, 6, 6, 10, 10, 15,
    15, 15, 15, 21, 21, 21, 21, 42, 42, 58,
    58, 58, 80, 80, 98,
]

EXPECTED_UNIQ_EQ_1_35: List[int] = [
    0, 0, 0, 0, 0, 2, 2, 2, 2, 2,
    2, 6, 6, 6, 14, 14, 14, 26, 26, 44,
    44, 44, 44, 75, 75, 75, 75, 185, 185, 324,
    324, 324, 526, 526, 787,
]

ALPHAS_M2520: List[int] = [
    1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 10, 11, 11, 12,
    12, 12, 12, 12, 13, 13, 13, 13, 13, 14, 14, 14, 14, 15, 15, 15,
    15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16,
]

ALPHAS_M5040: List[int] = [
    1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 9, 10, 10, 11, 12, 12, 13, 13, 13, 13,
    13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16,
    17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17,
]


def highest_prime_powers(n: int) -> List[int]:
    if n <= 0:
        raise ValueError(f"Expected positive integer, got {n}")
    out: List[int] = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            pk = 1
            while x % d == 0:
                pk *= d
                x //= d
            out.append(pk)
        d += 1
    if x > 1:
        out.append(x)
    return out


def peel_isolated_prime_powers(elems: Sequence[int]) -> List[int]:
    cur = sorted(set(elems))
    pp_map: Dict[int, List[int]] = {x: highest_prime_powers(x) for x in cur}
    while True:
        counts: Dict[int, int] = {}
        for x in cur:
            for pk in pp_map[x]:
                counts[pk] = counts.get(pk, 0) + 1
        nxt = [x for x in cur if all(counts[pk] >= 2 for pk in pp_map[x])]
        if len(nxt) == len(cur):
            return cur
        cur = nxt


def verify_unit_fraction_free_exact(subset: Sequence[int]) -> Tuple[bool, List[int]]:
    """Zero-dependency exact Fraction DFS verifier: returns (True, []) iff unit-fraction-free."""
    arr = sorted(set(subset))
    if len(arr) != len(subset) or any(x <= 0 for x in arr):
        raise ValueError("Subset must consist of distinct positive integers")
    core = peel_isolated_prime_powers(arr)
    n_c = len(core)
    recips = [Fraction(1, x) for x in core]
    for i in range(n_c):
        target = recips[i]
        tail_vals = recips[i + 1 :]
        tail_elems = core[i + 1 :]
        suf: List[Fraction] = [Fraction(0, 1)] * (len(tail_vals) + 1)
        for k in range(len(tail_vals) - 1, -1, -1):
            suf[k] = suf[k + 1] + tail_vals[k]
        viol: List[int] = []

        def dfs(idx: int, rem: Fraction, chosen: List[int]) -> bool:
            if rem == 0 and len(chosen) >= 2:
                viol.extend([core[i]] + chosen)
                return True
            if idx == len(tail_vals) or suf[idx] < rem:
                return False
            if tail_vals[idx] <= rem:
                if dfs(idx + 1, rem - tail_vals[idx], chosen + [tail_elems[idx]]):
                    return True
            return dfs(idx + 1, rem, chosen)

        if dfs(0, target, []):
            return False, viol
    return True, []


def enumerate_forbidden_engine_lcm(n_max: int) -> Tuple[List[FrozenSet[int]], List[FrozenSet[int]], List[int], List[int]]:
    """Engine A: Prime-power peeled exact integer LCM subset-sum enumeration up to n_max."""
    core = peel_isolated_prime_powers(range(1, n_max + 1))
    lcm_val = 1
    for x in core:
        lcm_val = math.lcm(lcm_val, x)
    weights = {x: lcm_val // x for x in core}
    eqs: Set[FrozenSet[int]] = set()
    for idx_a, a in enumerate(core):
        target = weights[a]
        cands = core[idx_a + 1 :]
        suf = [0] * (len(cands) + 1)
        for i in range(len(cands) - 1, -1, -1):
            suf[i] = suf[i + 1] + weights[cands[i]]

        def dfs(idx: int, rem: int, chosen: List[int]) -> None:
            if rem == 0:
                if len(chosen) >= 2:
                    eqs.add(frozenset([a] + chosen))
                return
            if idx == len(cands) or suf[idx] < rem:
                return
            b = cands[idx]
            wb = weights[b]
            if wb <= rem:
                dfs(idx + 1, rem - wb, chosen + [b])
            dfs(idx + 1, rem, chosen)

        dfs(0, target, [])

    uniq = sorted(eqs, key=lambda s: (len(s), sorted(s)))
    minimal: List[FrozenSet[int]] = []
    for s in uniq:
        if not any(m.issubset(s) for m in minimal):
            minimal.append(s)
    eq_counts = [sum(1 for e in uniq if max(e) <= n) for n in range(1, n_max + 1)]
    min_counts = [sum(1 for m in minimal if max(m) <= n) for n in range(1, n_max + 1)]
    return uniq, minimal, eq_counts, min_counts


def enumerate_forbidden_engine_fraction(n_max: int) -> Tuple[List[int], List[int]]:
    """Engine B: Unpeeled pure fractions.Fraction enumeration for independent cross-check."""
    elems = list(range(1, n_max + 1))
    recips = {x: Fraction(1, x) for x in elems}
    eqs: Set[FrozenSet[int]] = set()
    for a in elems:
        target = recips[a]
        cands = list(range(a + 1, n_max + 1))
        suf = [Fraction(0, 1)] * (len(cands) + 1)
        for i in range(len(cands) - 1, -1, -1):
            suf[i] = suf[i + 1] + recips[cands[i]]

        def dfs(idx: int, rem: Fraction, chosen: List[int]) -> None:
            if rem == 0:
                if len(chosen) >= 2:
                    eqs.add(frozenset([a] + chosen))
                return
            if idx == len(cands) or suf[idx] < rem:
                return
            b = cands[idx]
            rb = recips[b]
            if rb <= rem:
                dfs(idx + 1, rem - rb, chosen + [b])
            dfs(idx + 1, rem, chosen)

        dfs(0, target, [])

    uniq = sorted(eqs, key=lambda s: (len(s), sorted(s)))
    minimal: List[FrozenSet[int]] = []
    for s in uniq:
        if not any(m.issubset(s) for m in minimal):
            minimal.append(s)
    eq_counts = [sum(1 for e in uniq if max(e) <= n) for n in range(1, n_max + 1)]
    min_counts = [sum(1 for m in minimal if max(m) <= n) for n in range(1, n_max + 1)]
    return eq_counts, min_counts


def solve_exact_f_via_hitting_set(n_max: int, minimal_sets: Sequence[FrozenSet[int]]) -> Tuple[List[int], Dict[int, List[int]]]:
    """Exact minimum hitting-set branch-and-bound over inclusion-minimal forbidden hypergraph."""
    f_vals: List[int] = []
    witnesses: Dict[int, List[int]] = {}
    for n in range(1, n_max + 1):
        edges = sorted([sorted(m) for m in minimal_sets if max(m) <= n], key=lambda e: (len(e), e))
        if not edges:
            f_vals.append(n)
            witnesses[n] = list(range(1, n + 1))
            continue
        uncovered = [set(e) for e in edges]
        greedy_hit: Set[int] = set()
        while uncovered:
            freq: Dict[int, int] = {}
            for e in uncovered:
                for v in e:
                    freq[v] = freq.get(v, 0) + 1
            best_v = max(freq, key=lambda k: freq[k])
            greedy_hit.add(best_v)
            uncovered = [e for e in uncovered if best_v not in e]

        best_k = [len(greedy_hit)]
        best_hit: List[Set[int]] = [set(greedy_hit)]

        deg: Dict[int, int] = {}
        for e in edges:
            for v in e:
                deg[v] = deg.get(v, 0) + 1
        ordered_edges = [sorted(e, key=lambda v: -deg[v]) for e in edges]

        def bnb(start_idx: int, hit: Set[int]) -> None:
            if len(hit) >= best_k[0]:
                return
            idx = start_idx
            n_edges = len(ordered_edges)
            while idx < n_edges:
                if any(v in hit for v in ordered_edges[idx]):
                    idx += 1
                else:
                    break
            if idx == n_edges:
                best_k[0] = len(hit)
                best_hit[0] = set(hit)
                return
            rem_needed = 0
            used_pack: Set[int] = set()
            for j in range(idx, n_edges):
                ej = ordered_edges[j]
                if not any(v in hit for v in ej) and not any(v in used_pack for v in ej):
                    rem_needed += 1
                    used_pack.update(ej)
                    if len(hit) + rem_needed >= best_k[0]:
                        return
            for v in ordered_edges[idx]:
                hit.add(v)
                bnb(idx + 1, hit)
                hit.remove(v)

        bnb(0, set())
        f_vals.append(n - best_k[0])
        witnesses[n] = [x for x in range(1, n + 1) if x not in best_hit[0]]
    return f_vals, witnesses


def prime_factorization(m: int) -> Dict[int, int]:
    fac: Dict[int, int] = {}
    x = m
    d = 2
    while d * d <= x:
        while x % d == 0:
            fac[d] = fac.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        fac[x] = fac.get(x, 0) + 1
    return fac


def divisor_block_density_and_bound_from_alphas(m: int, alphas: Sequence[int], include_one: bool = True) -> Tuple[Fraction, Fraction, Fraction]:
    divs = [d for d in range(1 if include_one else 2, m + 1) if m % d == 0]
    if len(divs) != len(alphas):
        raise ValueError(f"Expected {len(divs)} alpha values, got {len(alphas)}")
    fac = prime_factorization(m)
    delta = Fraction(1, 1)
    for p, e in fac.items():
        delta *= Fraction(p - 1, p) / (Fraction(1, 1) - Fraction(1, p ** (e + 1)))
    w_sum = Fraction(0, 1)
    for j, d in enumerate(divs):
        nxt_inv = Fraction(0, 1) if j + 1 == len(divs) else Fraction(1, divs[j + 1])
        w_sum += (j + 1 - alphas[j]) * (Fraction(1, d) - nxt_inv)
    c_ub = Fraction(1, 1) - delta * w_sum
    return delta, w_sum, c_ub


def compute_divisor_block_exact(m: int, include_one: bool = True) -> Tuple[List[int], List[int], Fraction, Fraction, Fraction]:
    divs = [d for d in range(1 if include_one else 2, m + 1) if m % d == 0]
    alphas: List[int] = []
    prev_alpha = 0
    for j in range(1, len(divs) + 1):
        sub_d = divs[:j]
        inc_d = sub_d[::-1]
        inc_w = [m // d for d in inc_d]
        mask_cap = (1 << (inc_w[-1] + 1)) - 1
        target = prev_alpha + 1
        found = [False]

        def bdfs(idx: int, chosen_cnt: int, sums_mask: int) -> None:
            if found[0]:
                return
            if chosen_cnt == target:
                found[0] = True
                return
            rem_len = j - idx
            if rem_len <= 0:
                return
            max_add = alphas[rem_len - 1] if rem_len <= len(alphas) else rem_len
            if chosen_cnt + max_add < target:
                return
            w = inc_w[idx]
            if not ((sums_mask >> w) & 1):
                bdfs(idx + 1, chosen_cnt + 1, (sums_mask | (sums_mask << w)) & mask_cap)
                if found[0]:
                    return
            bdfs(idx + 1, chosen_cnt, sums_mask)

        bdfs(0, 0, 1)
        alpha_j = target if found[0] else prev_alpha
        alphas.append(alpha_j)
        prev_alpha = alpha_j

    delta, w_sum, c_ub = divisor_block_density_and_bound_from_alphas(m, alphas, include_one=include_one)
    return divs, alphas, delta, w_sum, c_ub


def top_half_harmonic_sum(n: int) -> Fraction:
    return sum((Fraction(1, k) for k in range(n // 2 + 1, n + 1)), Fraction(0, 1))


def run_full_audit() -> Dict[str, object]:
    ok16, viol16 = verify_unit_fraction_free_exact(TARGET35_WITNESS_16)
    if not ok16 or len(TARGET35_WITNESS_16) != 13:
        raise RuntimeError(f"Target 35 N=16 witness invalid: ok={ok16}, viol={viol16}")

    uniq35, min35, eq_lcm35, min_lcm35 = enumerate_forbidden_engine_lcm(35)
    eq_frac18, min_frac18 = enumerate_forbidden_engine_fraction(18)
    if eq_lcm35[:18] != eq_frac18 or min_lcm35[:18] != min_frac18:
        raise RuntimeError("Dual-engine mismatch on N=1..18")
    if min_lcm35[:16] != TARGET35_MIN_FORB_1_16:
        raise RuntimeError("Target 35 min_forb(1..16) mismatch")
    if min_lcm35 != EXPECTED_MIN_FORB_1_35 or eq_lcm35 != EXPECTED_UNIQ_EQ_1_35:
        raise RuntimeError("N=1..35 hypergraph sequence mismatch")

    f35, wits35 = solve_exact_f_via_hitting_set(35, min35)
    if f35[:16] != TARGET35_F_1_16:
        raise RuntimeError(f"Target 35 f(1..16) mismatch: {f35[:16]}")
    if f35 != OEIS_A390394_1_35:
        raise RuntimeError(f"OEIS A390394 f(1..35) mismatch: {f35}")
    for n in (6, 12, 16, 20, 24, 30, 35):
        ok_n, viol_n = verify_unit_fraction_free_exact(wits35[n])
        if not ok_n or len(wits35[n]) != f35[n - 1]:
            raise RuntimeError(f"Witness verification failed at N={n}: {viol_n}")

    _, _, d12, w12, c12 = compute_divisor_block_exact(12, include_one=True)
    _, _, d60, w60, c60 = compute_divisor_block_exact(60, include_one=True)
    _, a720, d720, w720, c720 = compute_divisor_block_exact(720, include_one=False)
    _, a1680, d1680, w1680, c1680 = compute_divisor_block_exact(1680, include_one=True)
    d2520, w2520, c2520 = divisor_block_density_and_bound_from_alphas(2520, ALPHAS_M2520, include_one=True)
    d5040, w5040, c5040 = divisor_block_density_and_bound_from_alphas(5040, ALPHAS_M5040, include_one=True)

    if (c12, c60, c720, c1680, c2520, c5040) != (
        Fraction(25, 28),
        Fraction(145, 168),
        Fraction(667, 806),
        Fraction(4865, 5952),
        Fraction(839, 1040),
        Fraction(15437, 19344),
    ):
        raise RuntimeError("Divisor-block exact rational constant mismatch")

    max_harm = max(top_half_harmonic_sum(n) for n in range(2, 201))
    if max_harm != Fraction(5, 6):
        raise RuntimeError(f"Expected max top-half harmonic sum 5/6, got {max_harm}")

    return {
        "f_1_35": f35,
        "min_forb_1_35": min_lcm35,
        "uniq_eq_1_35": eq_lcm35,
        "c12": str(c12),
        "c720_wang": str(c720),
        "c1680": str(c1680),
        "c2520": str(c2520),
        "c5040_della_pietra": str(c5040),
        "max_top_half_harmonic_2_200": str(max_harm),
        "alpha_720_no1": a720[-1],
        "alpha_1680": a1680[-1],
        "total_uniq_35": len(uniq35),
        "total_min_35": len(min35),
    }


if __name__ == "__main__":
    summary = run_full_audit()
    print(json.dumps(summary, indent=2))
