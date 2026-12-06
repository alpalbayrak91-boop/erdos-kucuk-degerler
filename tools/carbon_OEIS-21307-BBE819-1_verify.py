#!/usr/bin/env python3
"""Clean-room independent Carbon COI=0 verifier & Chebyshev-Reflection solver
for OEIS candidate OEIS-21307-BBE819-1 (Chen, Mao, Zhang, arXiv:2612.05587v1,
Section 6.4, threshold-5 Set Cover decision-sparsifier matrix X_{h,5} GF(2)-rank).

COI=0 Blind Referee Guarantee:
- Account: mahmutmaho3169@gmail.com (Carbon referee)
- Producer (fsporkulubu9@gmail.com) and Neon referee (gugilokan7@gmail.com, hakem_id=443)
  scripts were NEVER read; all four mathematical engines below were derived and
  implemented from scratch directly from Lemma 6.4(a) of arXiv:2612.05587v1.

Four Independent Verification Engines:
1. Engine 1 (`primal_gf2_rank`): Direct 2^h x 2^h Boolean-lattice bitrow GF(2)
   Gaussian elimination on X_{h,R}[T, S] = [S subseteq T and |T \\ S| >= R].
2. Engine 2 (`z_prime_orbit_bitsliced_gf2_rank`): Semisimple Z_p cyclic-shift
   Maschke block-diagonalization over GF(2) (+) GF(2^d) using pure-Python
   bit-sliced finite-field elimination (verifies h=17 -> 21932 directly on 2^17
   via 1292 + 16 * 1290 = 21932 without dyadic tree assumptions).
3. Engine 3 (`dyadic_carry_tree_gf2_rank` & `quotient54_gf2_rank`): F_4[Z/3Z]
   3-to-1 exterior carry-tree operator u_k^3 = (2 + u_{k+1}) u_k combined with
   the square-zero half-dimension theorem (Phi_R^2 = 0 => leaf rank = dim/2
   whenever max generator weight 2^k >= R). Computes exact rank for any R <= 8
   in O(h) arithmetic operations.
4. Engine 4 (`andre_reflection_closed_form_r5` & `rational_gf_r5_terms`):
   Closed-form mod-32 Andre reflection binomial sum
       a(h) = sum_{k=0}^{h-1} w_32(2k - h + 1) * C(h - 1, k)
   and exact rational generating function
       sum_{h>=5} a(h) x^h = x^5 (1 - 4x^2 + 2x^4) / ((1 - 2x)(1 - 8x^2 + 20x^4 - 16x^6 + 2x^8)).
"""

from __future__ import annotations

import argparse
import hashlib
import json
from functools import lru_cache
from math import comb
from typing import Dict, List, Sequence, Tuple

CANDIDATE_ID = "OEIS-21307-BBE819-1"
CANDIDATE_TERMS_H5_16: List[int] = [
    1, 2, 8, 16, 46, 92, 232, 464, 1094, 2188, 4960, 9920
]
CANDIDATE_TERM_H17: int = 21932
EXPECTED_TERIMLER_SHA256 = (
    "eac0fa63869145b5440591fa64085ae1c1a6ab02079fccccb1b07746eaf84a06"
)
MATHEMATICAL_OFFSET = 5
OEIS_OFFSET_SPEC = "5,2"
PG17_HARVESTED_OFFSET = 1


def gf2_rank_bitrows(rows: Sequence[int]) -> int:
    """Exact rank over GF(2) of integer-packed bitrows."""
    basis: Dict[int, int] = {}
    for row in rows:
        x = row
        while x:
            piv = x.bit_length() - 1
            if piv in basis:
                x ^= basis[piv]
            else:
                basis[piv] = x
                break
    return len(basis)


# ---------------------------------------------------------------------------
# Engine 1: Raw 2^h x 2^h Boolean-lattice primal GF(2) Gaussian elimination
# ---------------------------------------------------------------------------
def primal_gf2_rank(h: int, r: int) -> int:
    """Construct X_{h,r}[T, S] = [S subseteq T and |T \\ S| >= r] directly."""
    if h < r or r < 0:
        return 0
    if r == 0:
        return 1 << h
    n = 1 << h
    pop = [0] * n
    for i in range(1, n):
        pop[i] = pop[i >> 1] + (i & 1)

    col_idx = [-1] * n
    ncols = 0
    max_s = h - r
    for s in range(n):
        if pop[s] <= max_s:
            col_idx[s] = ncols
            ncols += 1

    basis: Dict[int, int] = {}
    for t in range(n):
        if pop[t] < r:
            continue
        row = 0
        s = t
        while True:
            if pop[t ^ s] >= r:
                row |= 1 << col_idx[s]
            if s == 0:
                break
            s = (s - 1) & t
        while row:
            piv = row.bit_length() - 1
            if piv in basis:
                row ^= basis[piv]
            else:
                basis[piv] = row
                break
    return len(basis)


# ---------------------------------------------------------------------------
# Engine 2: Z_17 Cyclic-Orbit Bit-Sliced GF(2^8) Maschke Block Elimination
# ---------------------------------------------------------------------------
def _init_gf256() -> Tuple[List[int], List[int]]:
    """Initialize GF(2^8) = F_2[z]/(z^8 + z^4 + z^3 + z^2 + 1) tables."""
    gf_exp = [0] * 512
    gf_log = [0] * 256
    x = 1
    for i in range(255):
        gf_exp[i] = x
        gf_exp[i + 255] = x
        gf_log[x] = i
        x <<= 1
        if x & 0x100:
            x ^= 0x11D
    return gf_exp, gf_log


def _bitslice_scale_gf256(vec8: Sequence[int], scalar: int) -> List[int]:
    """Multiply every column of an 8-plane bit-sliced GF(2^8) row by `scalar`."""
    if scalar == 0:
        return [0] * 8
    if scalar == 1:
        return list(vec8)
    out = [0] * 8
    cur = scalar
    for b in range(8):
        vb = vec8[b]
        if vb:
            m = cur
            while m:
                lsb = m & -m
                out[lsb.bit_length() - 1] ^= vb
                m ^= lsb
        cur <<= 1
        if cur & 0x100:
            cur ^= 0x11D
    return out


def z17_orbit_bitsliced_gf2_rank(r: int = 5) -> Tuple[int, int, int]:
    """Exact GF(2)-rank of X_{17, r} via Z_17 Maschke decomposition over GF(2^8).

    Over GF(2), x^17 - 1 = (x + 1) * f_1(x) * f_2(x) with deg(f_1) = deg(f_2) = 8,
    and bit-reversal conjugates f_1 <-> f_2 while commuting with X_{17, r}.
    Hence rank_{GF(2)}(X_{17, r}) = rank_{GF(2)}(X|_{inv}) + 16 * rank_{GF(2^8)}(X|_{alpha}),
    where alpha = g^15 in GF(2^8) has multiplicative order 17.
    """
    gf_exp, gf_log = _init_gf256()
    alpha_pow = [gf_exp[(15 * k) % 255] for k in range(17)]
    n = 1 << 17
    mask17 = n - 1
    pop = [0] * n
    for i in range(1, n):
        pop[i] = pop[i >> 1] + (i & 1)

    orb_id = [-1] * n
    orb_shift = [0] * n
    reps: List[int] = []
    is_free: List[bool] = []
    for x in range(n):
        if orb_id[x] != -1:
            continue
        oid = len(reps)
        reps.append(x)
        if x == 0 or x == mask17:
            is_free.append(False)
            orb_id[x] = oid
            orb_shift[x] = 0
        else:
            is_free.append(True)
            y = x
            for k in range(17):
                orb_id[y] = oid
                orb_shift[y] = k
                y = ((y << 1) | (y >> 16)) & mask17

    norb = len(reps)
    basis_inv: Dict[int, int] = {}
    for t in reps:
        if pop[t] < r:
            continue
        row = 0
        s = t
        while True:
            if pop[t ^ s] >= r:
                row ^= 1 << orb_id[s]
            if s == 0:
                break
            s = (s - 1) & t
        while row:
            piv = row.bit_length() - 1
            if piv in basis_inv:
                row ^= basis_inv[piv]
            else:
                basis_inv[piv] = row
                break
    rank_inv = len(basis_inv)

    free_col = [-1] * norb
    ncols = 0
    for j in range(norb):
        if is_free[j] and pop[reps[j]] <= 17 - r:
            free_col[j] = ncols
            ncols += 1

    basis_f: Dict[int, List[int]] = {}
    for i, t in enumerate(reps):
        if not is_free[i] or pop[t] < r:
            continue
        row8 = [0] * 8
        s = t
        while True:
            if pop[t ^ s] >= r:
                c = free_col[orb_id[s]]
                if c >= 0:
                    val = alpha_pow[orb_shift[s]]
                    bit = 1 << c
                    m = val
                    while m:
                        lsb = m & -m
                        row8[lsb.bit_length() - 1] ^= bit
                        m ^= lsb
            if s == 0:
                break
            s = (s - 1) & t

        while True:
            nz = (
                row8[0] | row8[1] | row8[2] | row8[3]
                | row8[4] | row8[5] | row8[6] | row8[7]
            )
            if not nz:
                break
            piv = nz.bit_length() - 1
            val = 0
            for b in range(8):
                if (row8[b] >> piv) & 1:
                    val |= 1 << b
            if piv in basis_f:
                scaled = _bitslice_scale_gf256(basis_f[piv], val)
                for b in range(8):
                    row8[b] ^= scaled[b]
            else:
                inv_val = gf_exp[255 - gf_log[val]]
                basis_f[piv] = _bitslice_scale_gf256(row8, inv_val)
                break

    rank_f = len(basis_f)
    return rank_inv, rank_f, rank_inv + 16 * rank_f


# ---------------------------------------------------------------------------
# Engine 3: F_4[Z/3Z]-Dyadic Carry-Tree & 54-State Quotient Algebra Operator
# ---------------------------------------------------------------------------
@lru_cache(maxsize=None)
def _decompose_dyadic_leaves(counts: Tuple[int, ...]) -> Dict[Tuple[int, ...], int]:
    """Confluent carry-tree rewriting u_k^3 -> 2 u_k + u_k u_{k+1}."""
    for k, ck in enumerate(counts):
        if ck >= 3:
            la = list(counts)
            la[k] -= 2
            while la and la[-1] == 0:
                la.pop()
            ra = _decompose_dyadic_leaves(tuple(la))

            lb = list(counts)
            lb[k] -= 2
            if k + 1 >= len(lb):
                lb.append(1)
            else:
                lb[k + 1] += 1
            while lb and lb[-1] == 0:
                lb.pop()
            rb = _decompose_dyadic_leaves(tuple(lb))

            merged = dict(rb)
            for leaf, mult in ra.items():
                merged[leaf] = merged.get(leaf, 0) + 2 * mult
            return merged
    return {counts: 1}


@lru_cache(maxsize=None)
def _leaf_gf2_rank(leaf: Tuple[int, ...], r: int) -> int:
    weights: List[int] = []
    for k, ck in enumerate(leaf):
        weights.extend([1 << k] * ck)
    m = len(weights)
    if sum(weights) < r:
        return 0
    if r >= 1 and any((1 << k) >= r and ck > 0 for k, ck in enumerate(leaf)):
        return 1 << (m - 1)
    n = 1 << m
    deg = [0] * n
    for i, w in enumerate(weights):
        step = 1 << i
        for mask in range(step, 2 * step):
            deg[mask] = deg[mask ^ step] + w
    rows: List[int] = []
    for t in range(n):
        if deg[t] < r:
            continue
        row = 0
        s = t
        while True:
            if deg[t ^ s] >= r:
                row |= 1 << s
            if s == 0:
                break
            s = (s - 1) & t
        if row:
            rows.append(row)
    return gf2_rank_bitrows(rows)


def dyadic_carry_tree_gf2_rank(h: int, r: int) -> int:
    """Exact GF(2)-rank of X_{h, r} for arbitrary h >= 0, r >= 1 via F_4[Z/3Z] carry tree."""
    if h < r or r < 0:
        return 0
    if r == 0:
        return 1 << h
    leaves = _decompose_dyadic_leaves((h,) if h > 0 else ())
    return sum(mult * _leaf_gf2_rank(leaf, r) for leaf, mult in leaves.items())


def _apply_quotient_uk(
    vec: Dict[Tuple[int, ...], int], k: int, cap_level: int = 3
) -> Dict[Tuple[int, ...], int]:
    out: Dict[Tuple[int, ...], int] = {}
    for st, coeff in vec.items():
        if coeff == 0:
            continue
        if k == cap_level:
            nst = st[:cap_level] + (1,)
            mult = 1 if st[cap_level] == 0 else 2
            out[nst] = out.get(nst, 0) + coeff * mult
        else:
            ck = st[k]
            if ck < 2:
                nst = st[:k] + (ck + 1,) + st[k + 1 :]
                out[nst] = out.get(nst, 0) + coeff
            else:
                base_st = st[:k] + (1,) + st[k + 1 :]
                out[base_st] = out.get(base_st, 0) + 2 * coeff
                for s2, c2 in _apply_quotient_uk({base_st: coeff}, k + 1, cap_level).items():
                    out[s2] = out.get(s2, 0) + c2
    return out


def quotient54_sequence(r: int, h_max: int) -> List[int]:
    """Compute [rank_{GF(2)}(X_{h, r}) for h = 0..h_max] via the 54-state operator (r <= 8)."""
    if not (1 <= r <= 8):
        raise ValueError("54-state cap_level=3 requires 1 <= r <= 8")
    vec: Dict[Tuple[int, ...], int] = {(0, 0, 0, 0): 1}
    out: List[int] = []
    for _h in range(h_max + 1):
        val = 0
        for (c0, c1, c2, hi), coeff in vec.items():
            if hi == 0:
                val += coeff * _leaf_gf2_rank((c0, c1, c2), r)
            else:
                val += coeff * (1 << (c0 + c1 + c2))
        out.append(val)
        vec = _apply_quotient_uk(vec, 0, 3)
    return out


# ---------------------------------------------------------------------------
# Engine 4: Closed-Form Mod-32 Andre Reflection Formula & Rational G.f.
# ---------------------------------------------------------------------------
def andre_reflection_walks(n: int, left_barrier: int, right_barrier: int) -> int:
    """Exact count of +-1 walks of length n from 0 staying strictly in (-left_barrier, right_barrier)."""
    width = left_barrier + right_barrier
    period = 2 * width
    total = 0
    for k in range(n + 1):
        s = 2 * k - n
        rem = s % period
        if rem > right_barrier:
            rem -= period
        if -left_barrier < rem < right_barrier:
            total += comb(n, k)
        elif -width - left_barrier < rem < -left_barrier:
            total -= comb(n, k)
    return total


def andre_reflection_closed_form_r5(h: int) -> int:
    """Closed-form mod-32 binomial sum for rank_{GF(2)}(X_{h, 5}) (all h >= 0)."""
    if h < 5:
        return 0
    n = h - 1
    ans = 0
    for k in range(n + 1):
        rem = (2 * k - n) % 32
        if rem == 12 or rem == 28:
            ans += comb(n, k)
        elif 13 <= rem <= 27:
            ans += 2 * comb(n, k)
    return ans


def rational_gf_r5_terms(count: int) -> List[int]:
    """Generate `count` terms a(5), a(6), ..., a(4 + count) from
    G(x) = x^5 * (1 - 4x^2 + 2x^4) / ((1 - 2x)(1 - 8x^2 + 20x^4 - 16x^6 + 2x^8)).
    """
    num = [1, 0, -4, 0, 2]
    rec = [2, 8, -16, -20, 40, 16, -32, -2, 4]
    seq: List[int] = []
    for n in range(count):
        val = num[n] if n < len(num) else 0
        for j, cj in enumerate(rec):
            if n - 1 - j >= 0:
                val += cj * seq[n - 1 - j]
        seq.append(val)
    return seq


def a182542_term(k: int) -> int:
    """OEIS A182542(k) = sum_{i=0}^k C(2k + 5, i), half of Chen-Mao-Zhang Lemma 6.5 bound at R=5."""
    return sum(comb(2 * k + 5, i) for i in range(k + 1))


def build_verification_report(include_z17_orbit: bool = True) -> Dict[str, object]:
    """Run full clean-room cross-verification across all engines."""
    # 1. Engine 1 primal check for R=5 (h=5..13) and R=4 (h=4..12)
    primal_r5_5_13 = [primal_gf2_rank(h, 5) for h in range(5, 14)]
    primal_r4_4_12 = [primal_gf2_rank(h, 4) for h in range(4, 13)]

    # 2. Engine 3 dyadic carry-tree & 54-state quotient check up to h=104
    q54_r5 = quotient54_sequence(5, 104)[5:]
    dyadic_r5_5_30 = [dyadic_carry_tree_gf2_rank(h, 5) for h in range(5, 31)]
    dyadic_r4_4_20 = [dyadic_carry_tree_gf2_rank(h, 4) for h in range(4, 21)]

    # 3. Engine 4 closed-form mod-32 reflection & rational G.f. up to h=104
    closed_r5_5_104 = [andre_reflection_closed_form_r5(h) for h in range(5, 105)]
    gf_r5_5_104 = rational_gf_r5_terms(100)

    assert q54_r5 == closed_r5_5_104 == gf_r5_5_104
    assert dyadic_r5_5_30 == q54_r5[:26]
    assert primal_r5_5_13 == q54_r5[:9]
    assert primal_r4_4_12 == dyadic_r4_4_20[:9]

    terms_12 = q54_r5[:12]
    assert terms_12 == CANDIDATE_TERMS_H5_16
    assert q54_r5[12] == CANDIDATE_TERM_H17

    # 4. Ninth-term triple split: R=4 (h=12 -> 1092) / A182542 (k=4 -> 1093) / R=5 (h=13 -> 1094)
    r4_9th = primal_r4_4_12[8]
    a182542_5th = a182542_term(4)
    r5_9th = primal_r5_5_13[8]
    assert (r4_9th, a182542_5th, r5_9th) == (1092, 1093, 1094)
    assert primal_r4_4_12[:8] == primal_r5_5_13[:8] == [1, 2, 8, 16, 46, 92, 232, 464]

    # 5. Optional Engine 2 direct Z_17 orbit bit-sliced GF(2^8) check at h=17
    z17_detail = None
    if include_z17_orbit:
        rk_inv, rk_f, rk_17 = z17_orbit_bitsliced_gf2_rank(5)
        assert (rk_inv, rk_f, rk_17) == (1292, 1290, 21932)
        z17_detail = {"rank_inv": rk_inv, "rank_f_gf256": rk_f, "total_gf2_rank": rk_17}

    compact_json = json.dumps(terms_12, separators=(",", ":"))
    terimler_sha256 = hashlib.sha256(compact_json.encode("utf-8")).hexdigest()
    assert terimler_sha256 == EXPECTED_TERIMLER_SHA256

    return {
        "candidate_id": CANDIDATE_ID,
        "status_check": "PASS",
        "coi": 0,
        "referee_family": "carbon",
        "referee_account": "mahmutmaho3169@gmail.com",
        "mathematical_offset": MATHEMATICAL_OFFSET,
        "oeis_offset_spec": OEIS_OFFSET_SPEC,
        "pg17_harvested_offset_note": (
            f"PG17 alplab_oeis_adaylari.ofset={PG17_HARVESTED_OFFSET} (pipe-split artifact on '|T \\ S| >= 5'); "
            f"true mathematical offset is h={MATHEMATICAL_OFFSET} (%O {OEIS_OFFSET_SPEC})."
        ),
        "verified_terms_h5_16": terms_12,
        "verified_terms_sha256": terimler_sha256,
        "verified_term_h17": q54_r5[12],
        "extended_terms_h5_25": q54_r5[:21],
        "ninth_term_split": {
            "shared_prefix_8_terms": primal_r5_5_13[:8],
            "R4_h12_9th": r4_9th,
            "A182542_k4_lemma65_half": a182542_5th,
            "R5_h13_9th": r5_9th,
        },
        "z17_maschke_gf256": z17_detail,
        "generating_function": "x^5*(1 - 4*x^2 + 2*x^4) / ((1 - 2*x)*(1 - 8*x^2 + 20*x^4 - 16*x^6 + 2*x^8))",
        "order9_recurrence": [2, 8, -16, -20, 40, 16, -32, -2, 4],
    }


def format_bfile(h_start: int = 5, h_end: int = 104) -> str:
    lines = [f"{h} {andre_reflection_closed_form_r5(h)}" for h in range(h_start, h_end + 1)]
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description="Carbon COI=0 clean-room verifier for OEIS-21307-BBE819-1")
    parser.add_argument("--skip-z17-orbit", action="store_true", help="Skip 10s Z_17 bit-sliced GF(2^8) check")
    parser.add_argument("--write-bfile", type=str, default="", help="Optional path to write h=5..104 OEIS b-file")
    args = parser.parse_args()

    report = build_verification_report(include_z17_orbit=not args.skip_z17_orbit)
    if args.write_bfile:
        btxt = format_bfile(5, 104)
        with open(args.write_bfile, "w", encoding="utf-8") as fh:
            fh.write(btxt)
        report["bfile_path"] = args.write_bfile
        report["bfile_sha256"] = hashlib.sha256(btxt.encode("utf-8")).hexdigest()

    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
