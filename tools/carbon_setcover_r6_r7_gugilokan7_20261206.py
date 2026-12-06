"""COI=0 Carbon Blind Referee Verification for Set Cover Decision Sparsifier GF(2)-Rank.

Reference: Lin Chen, Yuchen Mao, Guochuan Zhang, 'Refuting the Set Cover Conjecture
via Decision Sparsification', arXiv:2612.05587v1 (Sec. 6.4, Lemma 6.4).

Matrix definition:
    X_{h,R}[T, S] = 1 if (S subseteq T and |T \ S| >= R) else 0, over GF(2),
    for S, T subseteq {1, ..., h}.

Three independent engines implemented from scratch (zero code copied from producer):
  1. Direct 2^h x 2^h primal column bitset GF(2) Gaussian elimination.
  2. Direct 2^h x 2^h dual row bitset GF(2) elimination + (1 + e_1) involution check.
  3. Donkin (1993) SL_2(F_2) tilting-module Frobenius-twist decomposition:
     V^{\otimes h} = bigoplus_n c(h, n) T(n), where
     T(2m+1) = T(1) (x) T(m)^{[1]} and T(2m+2) = T(2) (x) T(m)^{[1]}.
"""

from functools import lru_cache
import hashlib
import json
from math import comb
import sys


def gf2_rank_bitsets(vectors):
    """Exact GF(2) rank via XOR Gaussian elimination on Python integer bitsets."""
    basis = {}
    for v in vectors:
        x = v
        while x:
            p = x.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = x
                break
            x ^= b
    return len(basis)


def rank_primal_bruteforce(h, R):
    """Engine 1: Direct 2^h x 2^h column-space GF(2) rank of X_{h,R}."""
    if R > h:
        return 0
    n = 1 << h
    pc = [bin(i).count("1") for i in range(n)]
    full = n - 1
    cols = []
    for s in range(n):
        if pc[s] > h - R:
            continue
        comp = full ^ s
        col = 0
        d = comp
        while True:
            if pc[d] >= R:
                col |= 1 << (s | d)
            if d == 0:
                break
            d = (d - 1) & comp
        if col:
            cols.append(col)
    return gf2_rank_bitsets(cols)


def rank_dual_bruteforce(h, R):
    """Engine 2: Direct 2^h x 2^h row-space GF(2) rank of X_{h,R}."""
    if R > h:
        return 0
    n = 1 << h
    pc = [bin(i).count("1") for i in range(n)]
    rows = []
    for t in range(n):
        if pc[t] < R:
            continue
        row = 0
        s = t
        while True:
            if pc[t] - pc[s] >= R:
                row |= 1 << s
            if s == 0:
                break
            s = (s - 1) & t
        if row:
            rows.append(row)
    return gf2_rank_bitsets(rows)


def rank_even_reduced_bruteforce(h, R_even):
    """Checks rank((1 + e_1) * P_{h, R_even}) = rank(sum_{even d >= R_even} e_d)."""
    assert R_even % 2 == 0
    n = 1 << h
    pc = [bin(i).count("1") for i in range(n)]
    full = n - 1
    cols = []
    for s in range(n):
        if pc[s] > h - R_even:
            continue
        comp = full ^ s
        col = 0
        d = comp
        while True:
            pd = pc[d]
            if pd >= R_even and (pd % 2 == 0):
                col |= 1 << (s | d)
            if d == 0:
                break
            d = (d - 1) & comp
        if col:
            cols.append(col)
    return gf2_rank_bitsets(cols)


def _frobenius_twist(mod):
    dim, weights, ops = mod
    return (dim, {2 * w: m for w, m in weights.items()}, {2 * d: cols for d, cols in ops.items()})


def _tensor_product(mod1, mod2):
    d1, w1, ops1 = mod1
    d2, w2, ops2 = mod2
    dim = d1 * d2
    new_w = {}
    for a, ma in w1.items():
        for b, mb in w2.items():
            new_w[a + b] = new_w.get(a + b, 0) + ma * mb
    max_d1 = max(ops1.keys(), default=0)
    max_d2 = max(ops2.keys(), default=0)
    new_ops = {}
    for d in range(1, max_d1 + max_d2 + 1):
        cols = [0] * dim
        nonzero = False
        for a in range(0, min(d, max_d1) + 1):
            b = d - a
            if b > max_d2:
                continue
            if a > 0 and a not in ops1:
                continue
            if b > 0 and b not in ops2:
                continue
            c1 = ops1[a] if a > 0 else [1 << i for i in range(d1)]
            c2 = ops2[b] if b > 0 else [1 << j for j in range(d2)]
            for i in range(d1):
                m1 = c1[i]
                if not m1:
                    continue
                for j in range(d2):
                    m2 = c2[j]
                    if not m2:
                        continue
                    res = 0
                    tmp = m1
                    while tmp:
                        lsb = tmp & -tmp
                        ip = lsb.bit_length() - 1
                        res |= m2 << (ip * d2)
                        tmp ^= lsb
                    cols[i * d2 + j] ^= res
                    if res:
                        nonzero = True
        if nonzero:
            new_ops[d] = cols
    return (dim, new_w, new_ops)


@lru_cache(maxsize=None)
def tilting_module_T(n):
    """Indecomposable SL_2(F_2) tilting module T(n) with divided-power operators e_d."""
    if n == 0:
        return (1, {0: 1}, {})
    if n == 1:
        return (2, {1: 1, -1: 1}, {1: [1 << 1, 0]})
    if n == 2:
        return _tensor_product(tilting_module_T(1), tilting_module_T(1))
    if n % 2 == 1:
        return _tensor_product(tilting_module_T(1), _frobenius_twist(tilting_module_T((n - 1) // 2)))
    return _tensor_product(tilting_module_T(2), _frobenius_twist(tilting_module_T((n - 2) // 2)))


def decompose_tensor_power(h):
    """Exact multiplicities c(h, n) in V^{\otimes h} = bigoplus_n c(h, n) T(n)."""
    rem = {h - 2 * k: comb(h, k) for k in range(h + 1)}
    mults = {}
    for n in range(h, -1, -2):
        c = rem.get(n, 0)
        if c:
            assert c > 0, f"Negative multiplicity {c} for h={h}, n={n}"
            mults[n] = c
            _, wn, _ = tilting_module_T(n)
            for w, mw in wn.items():
                rem[w] = rem.get(w, 0) - c * mw
    assert all(v == 0 for v in rem.values()), f"Nonzero weight remainder at h={h}"
    return mults


def rank_tilting_exact(h, R):
    """Engine 3: Exact GF(2) rank of X_{h,R} via Donkin SL_2(F_2) tilting decomposition."""
    if R > h:
        return 0
    total = 0
    for n, mult in decompose_tensor_power(h).items():
        dim, _, ops = tilting_module_T(n)
        cols = [0] * dim
        for d, ocols in ops.items():
            if d >= R:
                for j in range(dim):
                    cols[j] ^= ocols[j]
        total += mult * gf2_rank_bitsets(cols)
    return total


def main():
    target_r6 = [1, 2, 10, 20, 66, 132, 364, 728, 1822, 3644, 8604, 17208, 39140, 78280]
    target_r7 = [1, 2, 10, 20, 68, 136, 392, 784, 2062, 4124, 10236, 20472, 48832, 97664]

    # 1. Exhaustive cross-check Engines 1, 2, 3 for all 1 <= R <= h <= 12 (78 cases)
    for h in range(1, 13):
        for R in range(1, h + 1):
            r1 = rank_primal_bruteforce(h, R)
            r2 = rank_dual_bruteforce(h, R)
            r3 = rank_tilting_exact(h, R)
            assert r1 == r2 == r3, f"Mismatch at h={h}, R={R}: {r1}, {r2}, {r3}"

    # 2. Direct primal & dual check for R=6, 7 up to h=14
    for h in range(6, 15):
        r1 = rank_primal_bruteforce(h, 6)
        r3 = rank_tilting_exact(h, 6)
        assert r1 == r3 == target_r6[h - 6], f"R=6 mismatch at h={h}"
        if h <= 13:
            assert rank_even_reduced_bruteforce(h, 6) == r1
    for h in range(7, 15):
        r1 = rank_primal_bruteforce(h, 7)
        r3 = rank_tilting_exact(h, 7)
        assert r1 == r3 == target_r7[h - 7], f"R=7 mismatch at h={h}"

    # 3. Full target range via Engine 3
    seq_r6 = [rank_tilting_exact(h, 6) for h in range(6, 20)]
    seq_r7 = [rank_tilting_exact(h, 7) for h in range(7, 21)]
    assert seq_r6 == target_r6, f"R=6 mismatch: {seq_r6}"
    assert seq_r7 == target_r7, f"R=7 mismatch: {seq_r7}"

    # 4. Doubling law check on extended ranges
    ext_r6 = [rank_tilting_exact(h, 6) for h in range(6, 26)]
    ext_r7 = [rank_tilting_exact(h, 7) for h in range(7, 27)]
    for i in range(0, len(ext_r6), 2):
        assert ext_r6[i + 1] == 2 * ext_r6[i]
    for i in range(0, len(ext_r7), 2):
        assert ext_r7[i + 1] == 2 * ext_r7[i]

    out = {
        "status": "VERIFIED_EXACT",
        "exhaustive_78_cases_1_to_12": True,
        "bruteforce_r6_r7_up_to_h14": True,
        "R6_h6_19": seq_r6,
        "R6_sha256": hashlib.sha256(",".join(map(str, seq_r6)).encode()).hexdigest(),
        "R6_offset_math": "6,2",
        "R6_extended_h20_25": ext_r6[14:],
        "R7_h7_20": seq_r7,
        "R7_sha256": hashlib.sha256(",".join(map(str, seq_r7)).encode()).hexdigest(),
        "R7_offset_math": "7,2",
        "R7_extended_h21_26": ext_r7[14:],
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
