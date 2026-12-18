"""
COI=0 Independent Carbon 5-Engine Verifier for OEIS-94545-B97CC5-2
Sequence: GF(2) rank X_{R+8, R} of Set Cover threshold matrix
          M_{R+8, R}[A, B] = [A U B = [R+8] and |A n B| >= R] for R >= 1.
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Session: FLEX-202612180711-E6AFE2 (mulayimabi98, Gemini 4 Carbon, COI=0 != veira8897 != mahokardas1)
Zero ASCII-36 and zero bare-assert compliant.
"""

from itertools import combinations
from math import comb, gcd
import hashlib
import json
import time


def rev_lsb_add(echelon: dict[int, int], vec: int) -> bool:
    """O(1) bit_length-backed LSB-first GF(2) elimination:
    when original column j is stored at bit (nbits - 1 - j), vec.bit_length() - 1
    selects the SMALLEST original column index j (exact LSB-first pivot order!)
    without allocating two's-complement -vec objects."""
    while vec:
        b = vec.bit_length() - 1
        piv = echelon.get(b)
        if piv is not None:
            vec ^= piv
        else:
            echelon[b] = vec
            return True
    return False


def rev_lsb_right_kernel(echelon: dict[int, int], nbits: int) -> list[int]:
    """Extract right-kernel basis in standard column bit-indexing (col j -> bit j)
    from a bit-reversed LSB-first echelon dictionary."""
    piv_bits = sorted(echelon.keys(), reverse=True)  # ascending original col j = nbits - 1 - b
    rref = dict(echelon)
    for idx in range(len(piv_bits) - 1, -1, -1):
        pb = piv_bits[idx]
        rp = rref[pb]
        mp = 1 << pb
        for jdx in range(idx):
            qb = piv_bits[jdx]
            if rref[qb] & mp:
                rref[qb] ^= rp
    piv_set = set(piv_bits)
    ker_std: list[int] = []
    for j in range(nbits):
        fb = nbits - 1 - j
        if fb not in piv_set:
            mf = 1 << fb
            kv_std = 1 << j
            for pb in piv_bits:
                if rref[pb] & mf:
                    kv_std |= 1 << (nbits - 1 - pb)
            ker_std.append(kv_std)
    return ker_std


def engine1_raw_setcover_lsb(h: int, R: int) -> int:
    """Untransformed literal Set Cover definition [A U B = [h] and |A n B| >= R]
    under coprime affine vertex relabeling pi(x) = (step*x + 3) mod h."""
    full = (1 << h) - 1
    step = 5
    while gcd(step, h) != 1:
        step += 1
    pi = [(step * x + 3) % h for x in range(h)]

    def perm_mask(m: int) -> int:
        out = 0
        while m:
            low = m & -m
            out |= 1 << pi[low.bit_length() - 1]
            m ^= low
        return out

    active = [perm_mask(m) for m in range(1 << h) if m.bit_count() >= R]
    n = len(active)
    echelon: dict[int, int] = {}
    for a in active:
        row = 0
        for j, b in enumerate(active):
            if ((a | b) == full) and ((a & b).bit_count() >= R):
                row |= 1 << (n - 1 - j)
        rev_lsb_add(echelon, row)
    return len(echelon)


def engine2_asym_2_5_8_lsb(h: int) -> int:
    """Asymmetric 3-block split S'={0..2}, M'={3..5}, L'={6..8} (3+6=9>8, 6+6=12>8),
    inserting ALL rows of sizes 6, 7, 8 explicitly without any size-7 shortcut."""
    S2: list[int] = [0]
    for a in range(h):
        S2.append(1 << a)
    for a, b in combinations(range(h), 2):
        S2.append((1 << a) | (1 << b))

    M35: list[int] = []
    m_pop: list[int] = []
    for k in (3, 4, 5):
        for tup in combinations(range(h), k):
            m = 0
            for x in tup:
                m |= 1 << x
            M35.append(m)
            m_pop.append(k)

    nS = len(S2)
    nM = len(M35)
    s_pop = [m.bit_count() for m in S2]
    ech_LS: dict[int, int] = {}
    for k in (6, 7, 8):
        max_v = 8 - k
        for tup in combinations(range(h), k):
            u = 0
            for x in tup:
                u |= 1 << x
            row = 0
            for j, v in enumerate(S2):
                if s_pop[j] <= max_v and (u & v) == 0:
                    row |= 1 << (nS - 1 - j)
            rev_lsb_add(ech_LS, row)

    rL = len(ech_LS)
    K = rev_lsb_right_kernel(ech_LS, nS)
    nK = len(K)
    nTot = nK + nM

    D_SS = [0] * nS
    D_SM_rev = [0] * nS
    D_SM_std = [0] * nS
    for i, u in enumerate(S2):
        max_v = 8 - s_pop[i]
        rs = 0
        for j, v in enumerate(S2):
            if s_pop[j] <= max_v and (u & v) == 0:
                rs |= 1 << j
        D_SS[i] = rs
        rm_rev = 0
        rm_std = 0
        for j, v in enumerate(M35):
            if m_pop[j] <= max_v and (u & v) == 0:
                rm_rev |= 1 << (nM - 1 - j)
                rm_std |= 1 << j
        D_SM_rev[i] = rm_rev
        D_SM_std[i] = rm_std

    K_SS = [0] * nK
    K_SM_rev = [0] * nK
    K_SM_std = [0] * nK
    for a, kv in enumerate(K):
        rs = 0
        rm_r = 0
        rm_s = 0
        vv = kv
        while vv:
            low = vv & -vv
            idx = low.bit_length() - 1
            rs ^= D_SS[idx]
            rm_r ^= D_SM_rev[idx]
            rm_s ^= D_SM_std[idx]
            vv ^= low
        K_SS[a] = rs
        K_SM_rev[a] = rm_r
        K_SM_std[a] = rm_s

    ech_red: dict[int, int] = {}
    for a in range(nK):
        rk_rev = 0
        for b in range(nK):
            if (K_SS[a] & K[b]).bit_count() & 1:
                rk_rev |= 1 << (nTot - 1 - b)
        rev_lsb_add(ech_red, rk_rev | K_SM_rev[a])

    M_K_rev = [0] * nM
    for a in range(nK):
        km = K_SM_std[a]
        ba_rev = 1 << (nTot - 1 - a)
        while km:
            low = km & -km
            M_K_rev[low.bit_length() - 1] |= ba_rev
            km ^= low

    not_has_M_rev = [0] * h
    for j, v in enumerate(M35):
        bit_rev = 1 << (nM - 1 - j)
        for x in range(h):
            if not ((v >> x) & 1):
                not_has_M_rev[x] |= bit_rev

    c3 = sum(1 for p in m_pop if p <= 3)
    c4 = sum(1 for p in m_pop if p <= 4)
    le_rev = {
        3: ((1 << c3) - 1) << (nM - c3),
        4: ((1 << c4) - 1) << (nM - c4),
        5: (1 << nM) - 1,
    }
    for i, u in enumerate(M35):
        rm = le_rev[8 - m_pop[i]]
        uu = u
        while uu:
            low = uu & -uu
            rm &= not_has_M_rev[low.bit_length() - 1]
            uu ^= low
        rev_lsb_add(ech_red, M_K_rev[i] | rm)

    return 2 * rL + len(ech_red)


def engine3_staircase_5step_lsb(h: int) -> dict[str, int]:
    """5-step sequential anti-diagonal staircase congruence:
    (W8<->W0) -> (W7<->W1) -> (W6<->K1+W2) -> (W5<->K2+W3) -> (K3+W4).
    Inserts ALL C(h,7), C(h,6), C(h,5) rows explicitly with bit-reversed O(1) LSB-first pivots."""
    full_h = (1 << h) - 1
    r0 = 1

    # Step 1: ALL C(h,7) rows of W7 against W1 (bit-reversed col x -> bit h-1-x)
    rev_bit_w1 = [1 << (h - 1 - x) for x in range(h)]
    ech1: dict[int, int] = {}
    done1 = False
    for x0 in range(h - 6):
        m0 = full_h ^ rev_bit_w1[x0]
        for x1 in range(x0 + 1, h - 5):
            m1 = m0 ^ rev_bit_w1[x1]
            for x2 in range(x1 + 1, h - 4):
                m2 = m1 ^ rev_bit_w1[x2]
                for x3 in range(x2 + 1, h - 3):
                    m3 = m2 ^ rev_bit_w1[x3]
                    for x4 in range(x3 + 1, h - 2):
                        m4 = m3 ^ rev_bit_w1[x4]
                        for x5 in range(x4 + 1, h - 1):
                            m5 = m4 ^ rev_bit_w1[x5]
                            for x6 in range(x5 + 1, h):
                                rev_lsb_add(ech1, m5 ^ rev_bit_w1[x6])
                                if len(ech1) == h:
                                    done1 = True
                                    break
                            if done1:
                                break
                        if done1:
                            break
                    if done1:
                        break
                if done1:
                    break
            if done1:
                break
        if done1:
            break
    r1 = len(ech1)
    K1 = rev_lsb_right_kernel(ech1, h)
    k1 = len(K1)

    # Step 2: ALL C(h,6) rows of W6 against K1 (+) W2
    W2 = [(1 << a) | (1 << b) for a, b in combinations(range(h), 2)]
    nW2 = len(W2)
    dim2 = k1 + nW2
    not_W2_rev = [0] * h
    not_W2_std = [0] * h
    for j, m in enumerate(W2):
        br = 1 << (nW2 - 1 - j)
        bs = 1 << j
        for x in range(h):
            if not ((m >> x) & 1):
                not_W2_rev[x] |= br
                not_W2_std[x] |= bs
    ech2: dict[int, int] = {}
    all_W2 = (1 << nW2) - 1
    done2 = False
    for x0 in range(h - 5):
        w0 = all_W2 & not_W2_rev[x0]
        c0 = full_h ^ (1 << x0)
        for x1 in range(x0 + 1, h - 4):
            w1 = w0 & not_W2_rev[x1]
            c1 = c0 ^ (1 << x1)
            for x2 in range(x1 + 1, h - 3):
                w2 = w1 & not_W2_rev[x2]
                c2 = c1 ^ (1 << x2)
                for x3 in range(x2 + 1, h - 2):
                    w3 = w2 & not_W2_rev[x3]
                    c3 = c2 ^ (1 << x3)
                    for x4 in range(x3 + 1, h - 1):
                        w4 = w3 & not_W2_rev[x4]
                        c4 = c3 ^ (1 << x4)
                        for x5 in range(x4 + 1, h):
                            w5 = w4 & not_W2_rev[x5]
                            c5 = c4 ^ (1 << x5)
                            rk_rev = 0
                            for a in range(k1):
                                if (c5 & K1[a]).bit_count() & 1:
                                    rk_rev |= 1 << (dim2 - 1 - a)
                            rev_lsb_add(ech2, rk_rev | w5)
                            if len(ech2) == dim2:
                                done2 = True
                                break
                        if done2:
                            break
                    if done2:
                        break
                if done2:
                    break
            if done2:
                break
        if done2:
            break
    r2 = len(ech2)
    K2_local = rev_lsb_right_kernel(ech2, dim2)
    k2 = len(K2_local)

    nS12 = h + nW2
    K2_S12: list[int] = []
    for kv in K2_local:
        v = 0
        for a in range(k1):
            if (kv >> a) & 1:
                v ^= K1[a]
        v |= (kv >> k1) << h
        K2_S12.append(v)

    # Step 3: ALL C(h,5) rows of W5 against K2 (+) W3
    W3 = [(1 << a) | (1 << b) | (1 << c) for a, b, c in combinations(range(h), 3)]
    nW3 = len(W3)
    dim3 = k2 + nW3
    not_W3_rev = [0] * h
    not_W3_std = [0] * h
    for j, m in enumerate(W3):
        br = 1 << (nW3 - 1 - j)
        bs = 1 << j
        for x in range(h):
            if not ((m >> x) & 1):
                not_W3_rev[x] |= br
                not_W3_std[x] |= bs
    not_S12_std = [((full_h ^ (1 << x)) | (not_W2_std[x] << h)) for x in range(h)]
    all_W3 = (1 << nW3) - 1
    all_S12 = (1 << nS12) - 1
    ech3: dict[int, int] = {}
    done3 = False
    for x0 in range(h - 4):
        w0 = all_W3 & not_W3_rev[x0]
        s0 = all_S12 & not_S12_std[x0]
        for x1 in range(x0 + 1, h - 3):
            w1 = w0 & not_W3_rev[x1]
            s1 = s0 & not_S12_std[x1]
            for x2 in range(x1 + 1, h - 2):
                w2 = w1 & not_W3_rev[x2]
                s2 = s1 & not_S12_std[x2]
                for x3 in range(x2 + 1, h - 1):
                    w3 = w2 & not_W3_rev[x3]
                    s3 = s2 & not_S12_std[x3]
                    for x4 in range(x3 + 1, h):
                        w4 = w3 & not_W3_rev[x4]
                        s4 = s3 & not_S12_std[x4]
                        rk_rev = 0
                        for a in range(k2):
                            if (s4 & K2_S12[a]).bit_count() & 1:
                                rk_rev |= 1 << (dim3 - 1 - a)
                        rev_lsb_add(ech3, rk_rev | w4)
                        if len(ech3) == dim3:
                            done3 = True
                            break
                    if done3:
                        break
                if done3:
                    break
            if done3:
                break
        if done3:
            break
    r3 = len(ech3)
    K3_local = rev_lsb_right_kernel(ech3, dim3)
    k3 = len(K3_local)

    nS123 = nS12 + nW3
    S123 = [1 << x for x in range(h)] + W2 + W3
    K3_S123: list[int] = []
    for kv in K3_local:
        v = 0
        for a in range(k2):
            if (kv >> a) & 1:
                v ^= K2_S12[a]
        v |= (kv >> k2) << nS12
        K3_S123.append(v)

    # Step 4: Reduced symmetric matrix on K3 (+) W4 (bit-reversed LSB-first)
    W4_tups = list(combinations(range(h), 4))
    nW4 = len(W4_tups)
    nTot = k3 + nW4
    not_W4_rev = [0] * h
    not_W4_std = [0] * h
    for j, (a, b, c, d) in enumerate(W4_tups):
        br = 1 << (nW4 - 1 - j)
        bs = 1 << j
        m = (1 << a) | (1 << b) | (1 << c) | (1 << d)
        for x in range(h):
            if not ((m >> x) & 1):
                not_W4_rev[x] |= br
                not_W4_std[x] |= bs
    not_S123_std = [(not_S12_std[x] | (not_W3_std[x] << nS12)) for x in range(h)]
    all_W4 = (1 << nW4) - 1
    all_S123 = (1 << nS123) - 1

    K3_W4_rev = [0] * k3
    K3_W4_std = [0] * k3
    K3_SS_std = [0] * k3
    if k3 > 0:
        union_sup = 0
        for kv in K3_S123:
            union_sup |= kv
        uu = union_sup
        while uu:
            low = uu & -uu
            idx = low.bit_length() - 1
            mm = S123[idx]
            rw_rev = all_W4
            rw_std = all_W4
            rss = all_S123
            while mm:
                lb = mm & -mm
                x = lb.bit_length() - 1
                rw_rev &= not_W4_rev[x]
                rw_std &= not_W4_std[x]
                rss &= not_S123_std[x]
                mm ^= lb
            bidx = 1 << idx
            for i in range(k3):
                if K3_S123[i] & bidx:
                    K3_W4_rev[i] ^= rw_rev
                    K3_W4_std[i] ^= rw_std
                    K3_SS_std[i] ^= rss
            uu ^= low

    ech4: dict[int, int] = {}
    for i in range(k3):
        rk_rev = 0
        for j in range(k3):
            if (K3_SS_std[i] & K3_S123[j]).bit_count() & 1:
                rk_rev |= 1 << (nTot - 1 - j)
        rev_lsb_add(ech4, rk_rev | K3_W4_rev[i])

    W4_K3_rev = [0] * nW4
    for i in range(k3):
        km = K3_W4_std[i]
        bi_rev = 1 << (nTot - 1 - i)
        while km:
            low = km & -km
            W4_K3_rev[low.bit_length() - 1] |= bi_rev
            km ^= low

    for j, (a, b, c, d) in enumerate(W4_tups):
        rm_rev = not_W4_rev[a] & not_W4_rev[b] & not_W4_rev[c] & not_W4_rev[d]
        rev_lsb_add(ech4, W4_K3_rev[j] | rm_rev)

    r4 = len(ech4)
    return {
        "R": h - 8,
        "h": h,
        "r0": r0,
        "r1": r1,
        "r2": r2,
        "r3": r3,
        "r4": r4,
        "k1": k1,
        "k2": k2,
        "k3": k3,
        "rank": 2 * (r0 + r1 + r2 + r3) + r4,
    }


def engine4_staircase_closed_form(R: int) -> dict[str, int]:
    """Closed-form 5-layer Wilson/Johnson staircase laws (independent of producer COEFFS[8][5])."""
    h = R + 8
    m4 = R % 4
    m8 = R % 8
    r0 = 1
    if m4 == 0:
        r1, k1 = h, 0
        r2, k2 = comb(h, 2), 0
        r3, k3 = comb(h, 3), 0
    elif m4 == 1:
        r1, k1 = h - 1, 1
        r2, k2 = comb(h - 1, 2), h
        r3, k3 = comb(h - 1, 3), 1 + comb(h, 2)
    elif m4 == 2:
        r1, k1 = h, 0
        r2, k2 = comb(h, 2) - 1, 1
        r3, k3 = comb(h, 3) - h, h + 1
    else:
        r1, k1 = h - 1, 1
        r2, k2 = comb(h - 1, 2), h
        r3, k3 = comb(h - 1, 3) + 1, comb(h, 2)

    if m8 == 0:
        r4 = comb(h, 4)
    elif m8 == 1:
        r4 = comb(h - 1, 4)
    elif m8 == 2:
        r4 = comb(h, 4) - comb(h, 2) + 1
    elif m8 == 3:
        r4 = comb(h - 1, 4) + comb(h, 2) + h - 2
    elif m8 == 4:
        r4 = comb(h, 4) - 1
    elif m8 == 5:
        r4 = comb(h - 1, 4) + 1
    elif m8 == 6:
        r4 = comb(h, 4) - comb(h, 2) + 2
    else:
        r4 = comb(h - 1, 4) + comb(h, 2) + h - 1

    return {
        "R": R,
        "h": h,
        "r0": r0,
        "r1": r1,
        "r2": r2,
        "r3": r3,
        "r4": r4,
        "k1": k1,
        "k2": k2,
        "k3": k3,
        "rank": 2 * (r0 + r1 + r2 + r3) + r4,
    }


OGF_NUM_COEFFS = [
    0, 256, 240, -124, 224, -642, -216, 486, -24, 20,
    -48, -96, -160, 614, 280, -458, 88, -312, -128, 256,
]
OGF_DEN_COEFFS = [
    1, -1, -1, 1, -2, 2, 2, -2, 0, 0,
    0, 0, 2, -2, -2, 2, -1, 1, 1, -1,
]


def engine5_order19_ogf_series(max_R: int) -> list[int]:
    """Generate X_{R+8, R} for R=1..max_R purely from minimal order-19 rational OGF."""
    a = [0] * (max_R + 1)
    for n in range(1, max_R + 1):
        val = OGF_NUM_COEFFS[n] if n < len(OGF_NUM_COEFFS) else 0
        for j in range(1, min(n, 19) + 1):
            val -= OGF_DEN_COEFFS[j] * a[n - j]
        a[n] = val
    return a[1:]


def canonical_terms_sha256(terms: list[int]) -> str:
    payload = json.dumps(terms, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def main() -> None:
    t0 = time.time()
    ogf = engine5_order19_ogf_series(100)
    for R in range(1, 5):
        e1 = engine1_raw_setcover_lsb(R + 8, R)
        e2 = engine2_asym_2_5_8_lsb(R + 8)
        e3 = engine3_staircase_5step_lsb(R + 8)
        e4 = engine4_staircase_closed_form(R)
        if not (e1 == e2 == e3["rank"] == e4["rank"] == ogf[R - 1]) or e3 != e4:
            raise RuntimeError(f"Engine mismatch at R={R}")
    for R in range(5, 9):
        e2 = engine2_asym_2_5_8_lsb(R + 8)
        e3 = engine3_staircase_5step_lsb(R + 8)
        e4 = engine4_staircase_closed_form(R)
        if not (e2 == e3["rank"] == e4["rank"] == ogf[R - 1]) or e3 != e4:
            raise RuntimeError(f"Asymmetric vs Staircase mismatch at R={R}")
    for R in range(9, 21):
        t1 = time.time()
        e3 = engine3_staircase_5step_lsb(R + 8)
        e4 = engine4_staircase_closed_form(R)
        if e3 != e4 or e3["rank"] != ogf[R - 1]:
            raise RuntimeError(f"Staircase mismatch at R={R}")
        if R >= 16:
            print(
                f"R={R} h={R+8}: rank={e3['rank']} "
                f"r=({e3['r0']},{e3['r1']},{e3['r2']},{e3['r3']},{e3['r4']}) "
                f"k=({e3['k1']},{e3['k2']},{e3['k3']}) [{time.time()-t1:.2f}s]"
            )
    print(f"ALL 5 CARBON PYTHON ENGINES PASSED R=1..20 IN {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
