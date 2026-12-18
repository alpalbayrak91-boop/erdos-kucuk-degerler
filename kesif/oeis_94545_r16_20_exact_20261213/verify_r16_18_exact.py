"""
Independent Pure-Python 3 Exact 3x3 Schur-Block GF(2) Verifier for OEIS-94545-B97CC5-2
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Date: 2026-12-13
"""

from itertools import combinations
from math import comb
import time


def insert_basis(basis: dict[int, int], row: int) -> bool:
    while row:
        b = row.bit_length() - 1
        if b in basis:
            row ^= basis[b]
        else:
            basis[b] = row
            return True
    return False


def method1_direct_gf2(h: int, R: int) -> int:
    g = h - R
    cols = [b for b in range(1 << h) if b.bit_count() <= g]
    rows_sets = [a for a in range(1 << h) if a.bit_count() >= R]
    col_idx = {b: i for i, b in enumerate(cols)}
    basis: dict[int, int] = {}
    for a in rows_sets:
        max_b = a.bit_count() - R
        row = 0
        b = a
        while True:
            if b.bit_count() <= max_b:
                row |= 1 << col_idx[b]
            if b == 0:
                break
            b = (b - 1) & a
        insert_basis(basis, row)
    return len(basis)


def method2_schur_3x3_exact(h: int, brute_c7: bool = False) -> tuple[int, int, int, int, int, int]:
    S = []
    size_bounds = []
    for k in range(4):
        start = len(S)
        for t in combinations(range(h), k):
            m = 0
            for x in t:
                m |= 1 << x
            S.append(m)
        size_bounds.append((start, len(S)))
    nS = len(S)
    all_S = (1 << nS) - 1
    not_has_S = [0] * h
    for i, m in enumerate(S):
        bit = 1 << i
        for x in range(h):
            if not ((m >> x) & 1):
                not_has_S[x] |= bit
    mask_le = [(1 << size_bounds[k][1]) - 1 for k in range(4)]

    basis_LS: dict[int, int] = {}
    insert_basis(basis_LS, 1)
    if brute_c7:
        for t in combinations(range(h), 7):
            r = mask_le[1]
            for x in t:
                r &= not_has_S[x]
            insert_basis(basis_LS, r)
    else:
        c0_mask = mask_le[1]
        for x in range(7):
            c0_mask &= not_has_S[x]
        insert_basis(basis_LS, c0_mask)
        for u in range(h - 1):
            insert_basis(basis_LS, (1 << (1 + u)) | (1 << (1 + u + 1)))

    for t in combinations(range(h), 5):
        r = (mask_le[3] & not_has_S[t[0]] & not_has_S[t[1]]
             & not_has_S[t[2]] & not_has_S[t[3]] & not_has_S[t[4]])
        insert_basis(basis_LS, r)
        if len(basis_LS) == nS:
            break
    if len(basis_LS) < nS:
        for t in combinations(range(h), 6):
            r = (mask_le[2] & not_has_S[t[0]] & not_has_S[t[1]]
                 & not_has_S[t[2]] & not_has_S[t[3]] & not_has_S[t[4]] & not_has_S[t[5]])
            insert_basis(basis_LS, r)
            if len(basis_LS) == nS:
                break

    rL = len(basis_LS)
    pivots = sorted(basis_LS.keys(), reverse=True)
    rref = dict(basis_LS)
    for p in pivots:
        rp = rref[p]
        for q in pivots:
            if q > p and ((rref[q] >> p) & 1):
                rref[q] ^= rp
    piv_set = set(pivots)
    free_cols = [j for j in range(nS) if j not in piv_set]
    K_vecs = []
    for f in free_cols:
        v = 1 << f
        for p, row in rref.items():
            if (row >> f) & 1:
                v |= 1 << p
        K_vecs.append(v)
    nK = len(K_vecs)

    M_tuples = list(combinations(range(h), 4))
    nM = len(M_tuples)
    not_has_M = [0] * h
    for j, t in enumerate(M_tuples):
        bit = 1 << j
        m_mask = (1 << t[0]) | (1 << t[1]) | (1 << t[2]) | (1 << t[3])
        for x in range(h):
            if not ((m_mask >> x) & 1):
                not_has_M[x] |= bit
    all_M = (1 << nM) - 1

    K_SM = [0] * nK
    K_SS_vec = [0] * nK
    if nK > 0:
        row_SM = [0] * nS
        row_SS = [0] * nS
        for a, m in enumerate(S):
            rm = all_M
            rs = all_S
            mm = m
            while mm:
                lsb = mm & -mm
                x = lsb.bit_length() - 1
                rm &= not_has_M[x]
                rs &= not_has_S[x]
                mm ^= lsb
            row_SM[a] = rm
            row_SS[a] = rs
        for i, v in enumerate(K_vecs):
            rm = 0
            rs = 0
            vv = v
            while vv:
                lsb = vv & -vv
                a = lsb.bit_length() - 1
                rm ^= row_SM[a]
                rs ^= row_SS[a]
                vv ^= lsb
            K_SM[i] = rm
            K_SS_vec[i] = rs

    basis_red: dict[int, int] = {}
    for i in range(nK):
        r_k = 0
        rs = K_SS_vec[i]
        for j in range(nK):
            if (rs & K_vecs[j]).bit_count() & 1:
                r_k |= 1 << j
        insert_basis(basis_red, r_k | (K_SM[i] << nK))

    M_K_col = [0] * nM
    for i in range(nK):
        km = K_SM[i]
        bit_i = 1 << i
        while km:
            lsb = km & -km
            j = lsb.bit_length() - 1
            M_K_col[j] |= bit_i
            km ^= lsb

    for j, t in enumerate(M_tuples):
        r_mm = not_has_M[t[0]] & not_has_M[t[1]] & not_has_M[t[2]] & not_has_M[t[3]]
        insert_basis(basis_red, M_K_col[j] | (r_mm << nK))

    return 2 * rL + len(basis_red), nS, rL, nK, nM, len(basis_red)


COEFFS = {
    1: (1, 1, 1, 1, 1),
    2: (1, 0, 1, 2, 1),
    3: (1, 2, 2, 1, 1),
    4: (1, 2, 2, 2, 1),
    5: (2, 1, 1, 1, 1),
    6: (2, 0, 1, 2, 1),
    7: (2, 2, 2, 1, 1),
    0: (2, 2, 2, 2, 1),
}


def quasipoly(R: int) -> int:
    h = R + 8
    cs = COEFFS[R % 8]
    return sum(cs[k] * comb(h, k) for k in range(5))


def expected_nK(R: int) -> int:
    h = R + 8
    m = R % 4
    if m == 0:
        return 0
    if m == 1:
        return 1 + comb(h, 2)
    if m == 2:
        return h + 1
    return comb(h, 2)


def main() -> None:
    for R in range(1, 7):
        h = R + 8
        fast = method2_schur_3x3_exact(h, brute_c7=False)
        brute = method2_schur_3x3_exact(h, brute_c7=True)
        if fast != brute:
            raise RuntimeError(f"Brute vs fast mismatch at R={R}")
        if R <= 4:
            direct = method1_direct_gf2(h, R)
            if direct != fast[0]:
                raise RuntimeError(f"Direct vs Schur mismatch at R={R}")
    for R in (16, 17, 18):
        h = R + 8
        t0 = time.time()
        rank, nS, rL, nK, nM, rred = method2_schur_3x3_exact(h, brute_c7=False)
        dt = time.time() - t0
        q = quasipoly(R)
        ek = expected_nK(R)
        if rank != q or nK != ek:
            raise RuntimeError(f"Mismatch at R={R}")
        print(f"R={R} h={h}: rank={rank} qp={q} nS={nS} rL={rL} nK={nK} nM={nM} rred={rred} [{dt:.2f}s]")
    print("ALL PURE-PYTHON CHECKS PASSED.")


if __name__ == "__main__":
    main()
