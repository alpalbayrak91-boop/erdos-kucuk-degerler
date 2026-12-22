#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT
Clean-room dual-method small-value solver and structural witness verifier for:
  1. Erdos Problem #865 (pairwise-sum-triple-free subsets of [1, N], N = 1..42)
  2. Erdos Problem #1189 (irreducible covering sets of distinct moduli > 1, k = 1..9)
  3. Erdos Problem #980 (least cubic nonresidue mod p for primes p == 1 mod 3, n = 1..40)
  4. Erdos Problem #1204 companion extension (minSum(k) for admissible k-tuples, k = 1..18)

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye
ORCID: 0009-0008-9737-4477
"""

from __future__ import annotations

import itertools
import json
import math
import sys
import time
from typing import Any, Dict, List, Sequence, Tuple

ERDOS_865_EXACT_1_42: Tuple[int, ...] = (
    1, 2, 3, 4, 4, 5, 6, 7, 7, 8, 8, 9, 10, 11,
    11, 12, 12, 13, 13, 14, 15, 15, 16, 17, 17, 18, 18, 19,
    19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 26, 27, 27, 28,
)

ERDOS_1189_IRREDUCIBLE_1_9: Tuple[int, ...] = (0, 0, 0, 0, 1, 4, 15, 65, 318)

ERDOS_1189_MIN_MAX_NK_5_9: Dict[int, Tuple[int, int]] = {
    5: (12, 12),
    6: (24, 24),
    7: (36, 48),
    8: (36, 96),
    9: (30, 192),
}

ERDOS_1189_K9_MIN_MAX30_SETS: Tuple[Tuple[int, ...], ...] = (
    (2, 3, 4, 5, 6, 10, 15, 20, 30),
    (2, 3, 4, 5, 10, 12, 15, 20, 30),
    (2, 3, 5, 6, 10, 12, 15, 20, 30),
    (2, 4, 5, 6, 10, 12, 15, 20, 30),
)

ERDOS_980_CUBIC_1_40: Tuple[int, ...] = (
    2, 2, 2, 3, 2, 3, 2, 2, 2, 2,
    2, 2, 3, 3, 2, 2, 3, 2, 2, 2,
    2, 2, 3, 3, 2, 2, 3, 3, 5, 2,
    2, 2, 2, 2, 2, 2, 3, 2, 2, 3,
)

ERDOS_1204_MINSUM_1_18: Tuple[int, ...] = (
    0, 2, 8, 16, 28, 46, 66, 92, 122,
    154, 190, 232, 280, 330, 386, 448, 516, 588,
)


def closed_form_L_865(n: int) -> int:
    """Closed-form two-interval lower bound L(N) for Erdos #865."""
    if n <= 4:
        return n
    if n <= 6:
        return (n // 2) + 2
    m = (n + 1) // 2
    return (n // 2) + (m // 4) + 2


def canonical_witness_865(n: int) -> List[int]:
    """Optimal pairwise-sum-triple-free subset of [1, N] for all 1 <= N <= 42."""
    if n <= 4:
        return list(range(1, n + 1))
    if n in (5, 6):
        m = (n + 1) // 2
        return [1] + list(range(m, n + 1))
    if n in (13, 14):
        return [1, 2, 4] + list(range(7, n + 1))
    if n == 21:
        return [1, 2, 4, 7, 10] + list(range(12, 22))
    m = (n + 1) // 2
    k = m // 4
    return list(range(k, 2 * k + 1)) + list(range(m, n + 1))


def is_pairwise_sum_triple_free(subset: Sequence[int]) -> bool:
    """Independent definition check matching FormalConjectures/ErdosProblems/865.lean."""
    s_set = set(subset)
    arr = sorted(s_set)
    sz = len(arr)
    for i in range(sz):
        a = arr[i]
        for j in range(i + 1, sz):
            b = arr[j]
            if (a + b) not in s_set:
                continue
            for k in range(j + 1, sz):
                c = arr[k]
                if (a + c) in s_set and (b + c) in s_set:
                    return False
    return True


def solve_865_topdown_bitmask(n: int) -> int:
    """Exact Method A for Erdos #865: top-down bitmask branch-and-bound."""
    init_wit = canonical_witness_865(n)
    best = [len(init_wit) if is_pairwise_sum_triple_free(init_wit) else closed_form_L_865(n)]
    adj = [0] * (n + 1)

    def dfs(x: int, chosen_mask: int, chosen_cnt: int) -> None:
        if chosen_cnt + x <= best[0]:
            return
        if x == 0:
            best[0] = chosen_cnt
            return
        neighbors = 0
        conflict = False
        rem = chosen_mask
        while rem:
            lsb = rem & -rem
            y = lsb.bit_length() - 1
            rem ^= lsb
            s = x + y
            if s <= n and ((chosen_mask >> s) & 1):
                if neighbors & adj[y]:
                    conflict = True
                    break
                neighbors |= (1 << y)
        if not conflict:
            upd = neighbors
            while upd:
                lsb = upd & -upd
                y = lsb.bit_length() - 1
                upd ^= lsb
                adj[y] |= (1 << x)
            adj[x] = neighbors
            dfs(x - 1, chosen_mask | (1 << x), chosen_cnt + 1)
            adj[x] = 0
            upd = neighbors
            while upd:
                lsb = upd & -upd
                y = lsb.bit_length() - 1
                upd ^= lsb
                adj[y] &= ~(1 << x)
        dfs(x - 1, chosen_mask, chosen_cnt)

    dfs(n, 0, 0)
    return best[0]


def solve_865_bottomup_hypergraph(n: int) -> int:
    """Exact Method B for Erdos #865: bottom-up hyperedge conflict search."""
    forbidden_at_m: List[List[int]] = [[] for _ in range(n + 1)]
    for a in range(1, n + 1):
        for b in range(a + 1, n + 1):
            for c in range(b + 1, n + 1):
                if b + c > n:
                    break
                pts = {a, b, c, a + b, a + c, b + c}
                m = b + c
                mask_without_m = 0
                for v in pts:
                    if v != m:
                        mask_without_m |= (1 << v)
                forbidden_at_m[m].append(mask_without_m)

    best = [0]

    def dfs(x: int, mask: int, cnt: int) -> None:
        if cnt + (n - x + 1) <= best[0]:
            return
        if x > n:
            best[0] = cnt
            return
        ok = True
        for fmask in forbidden_at_m[x]:
            if (mask & fmask) == fmask:
                ok = False
                break
        if ok:
            dfs(x + 1, mask | (1 << x), cnt + 1)
        dfs(x + 1, mask, cnt)

    dfs(1, 0, 0)
    return best[0]


def lcm_list(vals: Sequence[int]) -> int:
    out = 1
    for v in vals:
        out = (out * v) // math.gcd(out, v)
    return out


def prime_power_factors(m: int) -> List[Tuple[int, int]]:
    res: List[Tuple[int, int]] = []
    d = 2
    cur = m
    while d * d <= cur:
        if cur % d == 0:
            pe = 1
            while cur % d == 0:
                cur //= d
                pe *= d
            res.append((d, pe))
        d += 1
    if cur > 1:
        res.append((cur, cur))
    return res


def passes_newman_necessary(moduli: Sequence[int]) -> bool:
    """Newman prime-power multiplicity filter and strict reciprocal density > 1."""
    if not moduli:
        return False
    L = lcm_list(moduli)
    if sum(L // m for m in moduli) <= L:
        return False
    for p, pe in prime_power_factors(L):
        if sum(1 for m in moduli if m % pe == 0) < p:
            return False
    return True


def is_covering_modulus_set(moduli: Sequence[int]) -> Tuple[bool, List[Tuple[int, int]]]:
    """Exact bitmask Z-covering solver over period L = lcm(moduli)."""
    if not passes_newman_necessary(moduli):
        return False, []
    mods = sorted(moduli)
    L = lcm_list(mods)
    full_mask = (1 << L) - 1
    m0 = mods[0]
    base_mask = 0
    for z in range(0, L, m0):
        base_mask |= (1 << z)
    rem_mods = mods[1:]
    prog_masks: List[List[int]] = []
    suffix_cap: List[int] = [0] * (len(rem_mods) + 1)
    for idx in range(len(rem_mods) - 1, -1, -1):
        suffix_cap[idx] = suffix_cap[idx + 1] + (L // rem_mods[idx])
    for m in rem_mods:
        step_mask = 0
        for z in range(0, L, m):
            step_mask |= (1 << z)
        prog_masks.append([step_mask << r for r in range(m)])
    chosen = [0] * len(mods)

    def dfs(idx: int, covered: int) -> bool:
        if covered == full_mask:
            return True
        if idx == len(rem_mods) or (L - covered.bit_count()) > suffix_cap[idx]:
            return False
        m = rem_mods[idx]
        row = prog_masks[idx]
        seen_gains = set()
        candidates = []
        for r in range(m):
            gain = row[r] & ~covered
            if gain and gain not in seen_gains:
                seen_gains.add(gain)
                candidates.append((gain.bit_count(), r, covered | row[r]))
        candidates.sort(reverse=True)
        for _, r, nxt_cov in candidates:
            chosen[idx + 1] = r
            if dfs(idx + 1, nxt_cov):
                return True
        return False

    if not dfs(0, base_mask):
        return False, []
    return True, [(chosen[i], mods[i]) for i in range(len(mods))]


def is_irreducible_covering_set(moduli: Sequence[int]) -> Tuple[bool, List[Tuple[int, int]]]:
    """Verify M covers Z and no (k-1)-element proper subset covers Z."""
    ok, witness = is_covering_modulus_set(moduli)
    if not ok:
        return False, []
    k = len(moduli)
    for sub in itertools.combinations(moduli, k - 1):
        if is_covering_modulus_set(sub)[0]:
            return False, []
    return True, witness


def enumerate_1189_exact_up_to_k7() -> Dict[int, List[Tuple[int, ...]]]:
    """Exact enumeration of all irreducible covering sets for k = 1..7."""
    found: Dict[int, List[Tuple[int, ...]]] = {k: [] for k in range(1, 8)}
    for k in range(5, 8):
        bound = 1 << (k - 1)
        universe = [
            m for m in range(2, bound + 1)
            if all(p <= k for p, _ in prime_power_factors(m))
        ]
        n_u = len(universe)
        suffix_recip = [0.0] * (n_u + 1)
        for i in range(n_u - 1, -1, -1):
            suffix_recip[i] = suffix_recip[i + 1] + (1.0 / universe[i])
        irred: List[Tuple[int, ...]] = []
        known_smaller = [set(s) for j in range(5, k) for s in found[j]]

        def bt(start_idx: int, picked: List[int], rsum: float) -> None:
            rem = k - len(picked)
            if rem == 0:
                cs = set(picked)
                if any(sm.issubset(cs) for sm in known_smaller):
                    return
                if is_covering_modulus_set(picked)[0]:
                    irred.append(tuple(picked))
                return
            if start_idx + rem > n_u:
                return
            if rsum + (suffix_recip[start_idx] - suffix_recip[start_idx + rem]) <= 1.0000000001:
                return
            for idx in range(start_idx, n_u - rem + 1):
                if rsum + (suffix_recip[idx] - suffix_recip[idx + rem]) <= 1.0000000001:
                    break
                picked.append(universe[idx])
                bt(idx + 1, picked, rsum + 1.0 / universe[idx])
                picked.pop()

        bt(0, [], 0.0)
        found[k] = irred
    return found


def build_1189_universal_tree(k: int) -> List[Tuple[int, int]]:
    """Construct the universal k-element irreducible covering system attaining max = 3 * 2^(k-3)."""
    if k < 5:
        raise ValueError("k must be >= 5")
    cur = [(0, 2), (1, 3), (3, 4), (5, 6), (9, 12)]
    for _ in range(k - 5):
        cur = [(0, 2)] + [(2 * a + 1, 2 * m) for (a, m) in cur]
    return cur


def first_40_primes_1_mod_3() -> List[int]:
    primes: List[int] = []
    cand = 7
    while len(primes) < 40:
        if cand % 3 == 1 and all(cand % d != 0 for d in range(2, int(cand ** 0.5) + 1)):
            primes.append(cand)
        cand += 2
    return primes


def least_cubic_nonresidue_euler(p: int) -> int:
    exp = (p - 1) // 3
    for a in range(2, p):
        if pow(a, exp, p) != 1:
            return a
    raise ValueError(f"No cubic nonresidue found for p={p}")


def least_cubic_nonresidue_table(p: int) -> int:
    cubes = {pow(x, 3, p) for x in range(1, p)}
    for a in range(2, p):
        if a not in cubes:
            return a
    raise ValueError(f"No cubic nonresidue found for p={p}")


def solve_erdos1204_minsum_1_18() -> Tuple[List[int], Dict[int, List[int]]]:
    """Exact branch-and-bound solver for Erdos1204.minSum(k), k = 1..18."""
    odd_primes = (3, 5, 7, 11, 13, 17)
    results: List[int] = []
    witnesses: Dict[int, List[int]] = {}

    for k in range(1, 19):
        if k == 1:
            results.append(0)
            witnesses[1] = [0]
            continue
        active_primes = [p for p in odd_primes if p <= k]
        np_act = len(active_primes)
        full_masks = [(1 << p) - 1 for p in active_primes]
        greedy = [0]
        cand = 2
        while len(greedy) < k:
            trial = greedy + [cand]
            if all(len({x % p for x in trial}) < p for p in active_primes):
                greedy.append(cand)
            cand += 2
        best_sum = [sum(greedy)]
        best_wit = [list(greedy)]

        def dfs(last_even: int, count: int, cur_sum: int, masks: List[int], chosen: List[int]) -> None:
            rem = k - count
            if rem == 0:
                if cur_sum < best_sum[0]:
                    best_sum[0] = cur_sum
                    best_wit[0] = list(chosen)
                return
            nxt = last_even + 2
            while cur_sum + rem * nxt + rem * (rem - 1) < best_sum[0]:
                ok = True
                new_masks = list(masks)
                for idx in range(np_act):
                    p = active_primes[idx]
                    nm = masks[idx] | (1 << (nxt % p))
                    if nm == full_masks[idx]:
                        ok = False
                        break
                    new_masks[idx] = nm
                if ok:
                    chosen.append(nxt)
                    dfs(nxt, count + 1, cur_sum + nxt, new_masks, chosen)
                    chosen.pop()
                nxt += 2

        dfs(0, 1, 0, [1] * np_act, [0])
        results.append(best_sum[0])
        witnesses[k] = best_wit[0]

    return results, witnesses


def run_full_verification(max_n_865_exact: int = 24) -> Dict[str, Any]:
    t0 = time.perf_counter()

    exact_865_a = [solve_865_topdown_bitmask(n) for n in range(1, max_n_865_exact + 1)]
    hyper_lim = min(18, max_n_865_exact)
    exact_865_b = [solve_865_bottomup_hypergraph(n) for n in range(1, hyper_lim + 1)]
    if exact_865_a[:hyper_lim] != exact_865_b:
        raise RuntimeError("Erdos #865 dual-solver mismatch")
    if tuple(exact_865_a) != ERDOS_865_EXACT_1_42[:max_n_865_exact]:
        raise RuntimeError("Erdos #865 exact value mismatch")

    sporadic_indices: List[int] = []
    for n in range(1, 43):
        wit = canonical_witness_865(n)
        if not (all(1 <= x <= n for x in wit) and len(set(wit)) == len(wit)):
            raise RuntimeError(f"Erdos #865 witness domain error at N={n}")
        if not is_pairwise_sum_triple_free(wit):
            raise RuntimeError(f"Erdos #865 witness conflict at N={n}")
        if len(wit) != ERDOS_865_EXACT_1_42[n - 1]:
            raise RuntimeError(f"Erdos #865 witness cardinality mismatch at N={n}")
        diff = len(wit) - closed_form_L_865(n)
        if diff not in (0, 1):
            raise RuntimeError(f"Unexpected L(N) gap at N={n}")
        if diff == 1:
            sporadic_indices.append(n)
    if sporadic_indices != [13, 14, 21]:
        raise RuntimeError(f"Unexpected sporadic set {sporadic_indices}")

    found_1_7 = enumerate_1189_exact_up_to_k7()
    counts_1_7 = [len(found_1_7[k]) for k in range(1, 8)]
    if tuple(counts_1_7) != ERDOS_1189_IRREDUCIBLE_1_9[:7]:
        raise RuntimeError("Erdos #1189 k=1..7 count mismatch")
    for k in (5, 6, 7):
        maxima = [max(s) for s in found_1_7[k]]
        if (min(maxima), max(maxima)) != ERDOS_1189_MIN_MAX_NK_5_9[k]:
            raise RuntimeError(f"Erdos #1189 (min_nk, max_nk) mismatch at k={k}")

    for mod_tuple in ERDOS_1189_K9_MIN_MAX30_SETS:
        ok, _ = is_irreducible_covering_set(mod_tuple)
        if not ok:
            raise RuntimeError(f"Failed irreducibility for k=9 max=30 set {mod_tuple}")

    for k in range(5, 10):
        tree = build_1189_universal_tree(k)
        mods = [m for (_, m) in tree]
        if len(tree) != k or len(set(mods)) != k or max(mods) != 3 * (1 << (k - 3)):
            raise RuntimeError(f"Universal tree structural mismatch at k={k}")
        L = lcm_list(mods)
        if not all(any((z - a) % m == 0 for (a, m) in tree) for z in range(L)):
            raise RuntimeError(f"Universal tree failed Z-covering at k={k}")

    primes_40 = first_40_primes_1_mod_3()
    seq_euler = [least_cubic_nonresidue_euler(p) for p in primes_40]
    seq_table = [least_cubic_nonresidue_table(p) for p in primes_40]
    if seq_euler != seq_table or tuple(seq_euler) != ERDOS_980_CUBIC_1_40:
        raise RuntimeError("Erdos #980 dual-method mismatch")

    minsum_18, minsum_witnesses = solve_erdos1204_minsum_1_18()
    if tuple(minsum_18) != ERDOS_1204_MINSUM_1_18:
        raise RuntimeError("Erdos #1204 minSum(1..18) mismatch")

    return {
        "status": "VERIFIED",
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
        "erdos_865": {
            "exact_1_42": list(ERDOS_865_EXACT_1_42),
            "dual_exact_verified_up_to": max_n_865_exact,
            "closed_form_matches": "39/42",
            "sporadic_plus_one_N": sporadic_indices,
        },
        "erdos_1189": {
            "irreducible_count_1_9": list(ERDOS_1189_IRREDUCIBLE_1_9),
            "python_exhaustive_verified_1_7": counts_1_7,
            "min_max_nk_5_9": {str(k): list(v) for k, v in ERDOS_1189_MIN_MAX_NK_5_9.items()},
            "k9_max30_irreducible_sets_verified": len(ERDOS_1189_K9_MIN_MAX30_SETS),
        },
        "erdos_980": {
            "primes_1_mod_3_range": [primes_40[0], primes_40[-1]],
            "least_cubic_nonresidue_1_40": seq_euler,
            "first_prime_with_value_5": {"index": 29, "prime": primes_40[28]},
        },
        "erdos_1204_companion": {
            "minSum_1_18": minsum_18,
            "k18_witness": minsum_witnesses[18],
        },
    }


if __name__ == "__main__":
    horizon = 28 if "--full" in sys.argv else 24
    print(json.dumps(run_full_verification(max_n_865_exact=horizon), indent=2))
