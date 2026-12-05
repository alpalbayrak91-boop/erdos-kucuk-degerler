"""
Independent blind referee verification (Neon) for OEIS-72220-E624E8-1:
Maximum order N_max(d) of a maximal triangle-free circulant graph Cay(Z_n, S)
of degree d (d >= 2).

Method 1 (Bitmask clique backtracking, d = 2..11):
  A circulant graph Cay(Z_n, S) with S = -S subset Z_n \ {0}, |S| = d,
  is triangle-free iff S cap (S + S) = empty, and maximal triangle-free
  (as a graph, i.e., diameter <= 2) iff S cup (S + S) cup {0} = Z_n.
  Upper bound on n:
    - Even d = 2k: n <= 1 + d + d^2 / 2
    - Odd d = 2k+1: n must be even (n/2 in S), n <= (d + 1)^2 / 2

Method 2 (Independent naive combinations check, d = 2..6):
  Direct brute-force enumeration of symmetric generating sets S without bitmasks.
"""

import hashlib
import itertools
import json
import sys
import time


def theoretical_upper_bound(d: int) -> int:
    if d % 2 == 0:
        return 1 + d + (d * d) // 2
    return ((d + 1) ** 2) // 2


def verify_mtf_witness(n: int, d: int, S: list[int]) -> bool:
    s_set = set(S)
    if len(s_set) != d or 0 in s_set:
        return False
    if not all((n - x) % n in s_set for x in s_set):
        return False
    ss = {(a + b) % n for a in s_set for b in s_set}
    if s_set & ss:
        return False
    if len(s_set | ss | {0}) != n:
        return False
    return True


def find_mtf_circulant_bitmask(n: int, d: int):
    full_mask = (1 << n) - 1
    if d % 2 == 1:
        if n % 2 != 0:
            return None
        half = n // 2
        k = (d - 1) // 2
        base_s = 1 << half
        base_ss = 1
        cands = []
        for x in range(1, half):
            s_mask = (1 << x) | (1 << (n - x))
            ss_mask = (
                1
                | (1 << ((2 * x) % n))
                | (1 << ((n - 2 * x) % n))
                | (1 << ((half + x) % n))
                | (1 << ((half - x) % n))
            )
            if (base_s | s_mask) & ss_mask:
                continue
            cands.append((x, s_mask, ss_mask))
    else:
        k = d // 2
        half = (n - 1) // 2
        base_s = 0
        base_ss = 0
        cands = []
        for x in range(1, half + 1):
            s_mask = (1 << x) | (1 << (n - x))
            ss_mask = 1 | (1 << ((2 * x) % n)) | (1 << ((n - 2 * x) % n))
            if s_mask & ss_mask:
                continue
            cands.append((x, s_mask, ss_mask))

    m = len(cands)
    if m < k:
        return None

    compat = [0] * m
    pair_ss = [[0] * m for _ in range(m)]
    for i in range(m):
        xi, si, ssi = cands[i]
        for j in range(i + 1, m):
            xj, sj, ssj = cands[j]
            p_ss = (
                (1 << ((xi + xj) % n))
                | (1 << ((xi - xj) % n))
                | (1 << ((xj - xi) % n))
                | (1 << ((n - xi - xj) % n))
            )
            tot_s = base_s | si | sj
            tot_ss = base_ss | ssi | ssj | p_ss
            if (tot_s & tot_ss) == 0:
                compat[i] |= 1 << j
                compat[j] |= 1 << i
                pair_ss[i][j] = p_ss
                pair_ss[j][i] = p_ss

    chosen = []

    def backtrack(start_idx: int, avail: int, cur_s: int, cur_ss: int):
        rem = k - len(chosen)
        if rem == 0:
            if (cur_s | cur_ss) == full_mask:
                return [cands[idx][0] for idx in chosen]
            return None
        if avail.bit_count() < rem:
            return None
        mask = avail
        while mask:
            lsb = mask & -mask
            idx = lsb.bit_length() - 1
            mask ^= lsb
            if idx < start_idx:
                continue
            if (avail >> idx).bit_count() < rem:
                break
            _, si, ssi = cands[idx]
            if si & cur_ss:
                continue
            new_ss = cur_ss | ssi
            for prev in chosen:
                new_ss |= pair_ss[prev][idx]
            new_s = cur_s | si
            if new_s & new_ss:
                continue
            chosen.append(idx)
            res = backtrack(idx + 1, avail & compat[idx], new_s, new_ss)
            if res is not None:
                return res
            chosen.pop()
        return None

    res = backtrack(0, (1 << m) - 1, base_s, base_ss)
    if res is None:
        return None
    if d % 2 == 1:
        return sorted([n // 2] + res + [n - x for x in res])
    return sorted(res + [n - x for x in res])


def find_mtf_circulant_naive(n: int, d: int):
    if d % 2 == 1:
        if n % 2 != 0:
            return None
        half = n // 2
        pool = list(range(1, half))
        k = (d - 1) // 2
        base = {half}
    else:
        pool = list(range(1, (n + 1) // 2))
        k = d // 2
        base = set()
    for comb in itertools.combinations(pool, k):
        s_set = set(base)
        for x in comb:
            s_set.add(x)
            s_set.add(n - x)
        if verify_mtf_witness(n, d, list(s_set)):
            return sorted(s_set)
    return None


def compute_n_max(d: int, solver) -> tuple[int, list[int]]:
    ub = theoretical_upper_bound(d)
    for n in range(ub, d, -1):
        if d % 2 == 1 and n % 2 != 0:
            continue
        witness = solver(n, d)
        if witness is not None:
            assert verify_mtf_witness(n, d, witness)
            return n, witness
    raise RuntimeError(f"No MTF circulant found for d={d}")


def main():
    t0 = time.time()
    claimed = [5, 8, 13, 16, 21, 26, 35, 40]
    terms_d2_d9 = []
    witnesses = {}
    for d in range(2, 10):
        n_max, w = compute_n_max(d, find_mtf_circulant_bitmask)
        terms_d2_d9.append(n_max)
        witnesses[d] = {"n_max": n_max, "upper_bound": theoretical_upper_bound(d), "S": w}

    naive_terms = [compute_n_max(d, find_mtf_circulant_naive)[0] for d in range(2, 7)]
    assert naive_terms == terms_d2_d9[:5], f"Naive mismatch: {naive_terms} vs {terms_d2_d9[:5]}"

    extended = []
    for d in [10, 11]:
        n_max, w = compute_n_max(d, find_mtf_circulant_bitmask)
        extended.append(n_max)
        witnesses[d] = {"n_max": n_max, "upper_bound": theoretical_upper_bound(d), "S": w}

    assert terms_d2_d9 == claimed, f"Claimed mismatch: {terms_d2_d9} != {claimed}"
    out = {
        "aday_id": "OEIS-72220-E624E8-1",
        "d_range_claimed": "2..9",
        "verified_terms_d2_d9": terms_d2_d9,
        "extended_terms_d10_d11": extended,
        "all_terms_d2_d11": terms_d2_d9 + extended,
        "naive_crosscheck_d2_d6": naive_terms,
        "matches_claimed": terms_d2_d9 == claimed,
        "elapsed_sec": round(time.time() - t0, 4),
        "witnesses": witnesses,
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
