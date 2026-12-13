"""6p-EDO Homometry Spectral Lifting Verifier and Affine Free-Action Refutation.

Package: KOMUTAN-DALGA-20261213-08-hortazork | Topic: KONU-10-DISIPLINLERARASI-BILIM
Python -O compliant: zero ast.Assert nodes, zero chr(36) symbols.
"""

from __future__ import annotations

import cmath
import hashlib
import json
import math
from typing import Dict, List, Sequence, Set, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def poly_div_exact(a: Sequence[int], b: Sequence[int]) -> List[int]:
    aa = list(a)
    bb = list(b)
    while len(aa) > 1 and aa[-1] == 0:
        aa.pop()
    while len(bb) > 1 and bb[-1] == 0:
        bb.pop()
    da = len(aa) - 1
    db = len(bb) - 1
    require(db >= 0 and bb[-1] != 0, "Divisor polynomial must be non-zero")
    require(da >= db, "Dividend degree smaller than divisor degree")
    q = [0] * (da - db + 1)
    lc = bb[-1]
    for i in range(da - db, -1, -1):
        c = aa[i + db]
        require(c % lc == 0, "Non-exact integer polynomial division")
        qi = c // lc
        q[i] = qi
        if qi != 0:
            for j in range(db + 1):
                aa[i + j] -= qi * bb[j]
    require(not any(aa), "Non-zero polynomial division remainder")
    return q


def cyclotomic_poly(n: int) -> List[int]:
    require(n >= 1, "Cyclotomic index n must be positive")
    phis: Dict[int, List[int]] = {}
    divs = [d for d in range(1, n + 1) if n % d == 0]
    for d in divs:
        num = [-1] + [0] * (d - 1) + [1]
        for k in divs:
            if k < d and d % k == 0:
                num = poly_div_exact(num, phis[k])
        phis[d] = num
    return phis[n]


def poly_mod_monic(a: Sequence[int], mod_p: Sequence[int]) -> List[int]:
    require(len(mod_p) >= 2 and mod_p[-1] == 1, "Modulus polynomial must be monic")
    res = list(a)
    dm = len(mod_p) - 1
    for i in range(len(res) - 1, dm - 1, -1):
        c = res[i]
        if c != 0:
            for j in range(dm + 1):
                res[i - dm + j] -= c * mod_p[j]
    out = res[:dm]
    if len(out) < dm:
        out.extend([0] * (dm - len(out)))
    return out


def set_poly_mod_phi(S: Sequence[int], phi: Sequence[int]) -> List[int]:
    require(len(S) > 0, "Subset S must be non-empty")
    a = [0] * (max(S) + 1)
    for s in S:
        a[s] += 1
    return poly_mod_monic(a, phi)


def lift_hex_split(J: Sequence[int], p: int) -> List[int]:
    n = 6 * p
    js = set(J)
    require(1 <= len(js) <= p - 1, "J must be a proper non-empty subset of Z_p")
    out: List[int] = []
    for i in range(p):
        if i not in js:
            out.append((6 * i) % n)
        else:
            out.append((6 * i + p) % n)
            out.append((6 * i - p) % n)
    out.sort()
    return out


def icv_direct(S: Sequence[int], n: int) -> List[int]:
    h = n // 2
    c = [0] * h
    m = len(S)
    for i in range(m):
        for j in range(i + 1, m):
            d = (S[j] - S[i]) % n
            if d > h:
                d = n - d
            c[d - 1] += 1
    return c


def icv_6p_from_icv_p(icv_p: Sequence[int], j_card: int, p: int) -> List[int]:
    h = (p - 1) // 2
    require(len(icv_p) == h, "Invalid ICV_p length")
    inv6 = pow(6, -1, p)
    out = [0] * (3 * p)
    for d in range(1, 3 * p + 1):
        if d % p == 0:
            out[d - 1] = j_card if d == 2 * p else 0
        else:
            r0 = (inv6 * d) % p
            r = p - r0 if r0 > h else r0
            cr = icv_p[r - 1]
            m6 = d % 6
            if m6 == 0:
                out[d - 1] = p - 2 * j_card + 3 * cr
            elif m6 in (1, 5):
                out[d - 1] = 2 * (j_card - cr)
            elif m6 in (2, 4):
                out[d - 1] = cr
            else:
                out[d - 1] = 0
    return out


def polygon_free(S: Sequence[int], n: int, prime_divs: Sequence[int]) -> bool:
    ss = set(S)
    for q in prime_divs:
        step = n // q
        for r in range(step):
            if all(((r + m * step) % n) in ss for m in range(q)):
                return False
    return True


def canon_dihedral(S: Sequence[int], n: int) -> Tuple[int, ...]:
    best: Tuple[int, ...] = tuple(sorted(s % n for s in S))
    for t in range(n):
        r1 = tuple(sorted((s + t) % n for s in S))
        if r1 < best:
            best = r1
        r2 = tuple(sorted((n - s + t) % n for s in S))
        if r2 < best:
            best = r2
    return best


def dihedral_equiv(A: Sequence[int], B: Sequence[int], n: int) -> bool:
    if len(A) != len(B):
        return False
    bs = set(B)
    for t in range(n):
        if {(a + t) % n for a in A} == bs:
            return True
        if {(n - a + t) % n for a in A} == bs:
            return True
    return False


def dft_spectrum(S: Sequence[int], n: int) -> List[float]:
    w = 2.0 * math.pi / n
    out: List[float] = []
    for m in range(n):
        re = sum(math.cos(w * m * s) for s in S)
        im = sum(math.sin(w * m * s) for s in S)
        out.append(re * re + im * im)
    return out


def verify_2d_dft_tensor_identity(J: Sequence[int], p: int) -> float:
    n = 6 * p
    S = lift_hex_split(J, p)
    c_slice = (1, 0, -2, -3, -2, 0)
    max_err = 0.0
    for m in range(n):
        a = m % 6
        b = m % p
        lhs = sum(cmath.exp(2j * math.pi * m * s / n) for s in S)
        j_hat_b = sum(cmath.exp(2j * math.pi * b * i / p) for i in J)
        rhs = (p if b == 0 else 0) + c_slice[a] * j_hat_b
        err = abs(lhs - rhs)
        if err > max_err:
            max_err = err
    return max_err


def enumerate_dp_bracelets(p: int) -> List[Tuple[int, ...]]:
    reps: Set[Tuple[int, ...]] = set()
    for mask_hi in range(0, (1 << (p - 1)) - 1):
        mask = (mask_hi << 1) | 1
        J = [i for i in range(p) if (mask >> i) & 1]
        reps.add(canon_dihedral(J, p))
    return sorted(reps)


def primitive_root_prime(p: int) -> int:
    divs = [d for d in range(1, p - 1) if (p - 1) % d == 0]
    for g in range(2, p):
        if all(pow(g, d, p) != 1 for d in divs):
            return g
    raise ValueError(f"No primitive root found for p={p}")


def verify_small_primes_bijection() -> Dict[int, Dict[str, int]]:
    summary: Dict[int, Dict[str, int]] = {}
    for p in (5, 7, 11, 13):
        phi6p = cyclotomic_poly(6 * p)
        reps = enumerate_dp_bracelets(p)
        lifted_canons: Set[Tuple[int, ...]] = set()
        icvp_to_id: Dict[Tuple[int, ...], int] = {}
        icv6p_to_id: Dict[Tuple[int, ...], int] = {}
        icvp_freq: Dict[Tuple[int, ...], int] = {}
        max_dft_err = 0.0
        for J in reps:
            S = lift_hex_split(J, p)
            require(not any(set_poly_mod_phi(S, phi6p)), f"Phi_{6*p} vanishing failed at p={p}")
            require(polygon_free(S, 6 * p, (2, 3, p)), f"Polygon-free failed at p={p}")
            lifted_canons.add(canon_dihedral(S, 6 * p))
            vp = tuple(icv_direct(J, p))
            v6 = tuple(icv_direct(S, 6 * p))
            v6_formula = tuple(icv_6p_from_icv_p(vp, len(J), p))
            require(v6 == v6_formula, f"Spatial ICV lifting formula mismatch at p={p}")
            id1 = icvp_to_id.setdefault(vp, len(icvp_to_id))
            id2 = icv6p_to_id.setdefault(v6, len(icv6p_to_id))
            require(id1 == id2, f"ICV_p <-> ICV_6p equivalence failed at p={p}")
            icvp_freq[vp] = icvp_freq.get(vp, 0) + 1
            if p <= 7:
                err = verify_2d_dft_tensor_identity(J, p)
                if err > max_dft_err:
                    max_dft_err = err
        require(len(lifted_canons) == len(reps), f"Dihedral bijection failed at p={p}")
        require(max_dft_err < 1e-11, f"2D DFT identity error too large at p={p}")
        summary[p] = {
            "dp_bracelets": len(reps),
            "d6p_lifted_bracelets": len(lifted_canons),
            "distinct_icv": len(icvp_to_id),
            "z_classes": sum(1 for c in icvp_freq.values() if c >= 2),
        }
    require(summary[5]["dp_bracelets"] == 6 and summary[5]["z_classes"] == 0, "p=5 mismatch")
    require(summary[7]["dp_bracelets"] == 16 and summary[7]["z_classes"] == 0, "p=7 mismatch")
    require(summary[11]["dp_bracelets"] == 124 and summary[11]["z_classes"] == 0, "p=11 mismatch")
    require(summary[13]["dp_bracelets"] == 378 and summary[13]["z_classes"] == 6, "p=13 mismatch")
    return summary


def permute_icv(v: Sequence[int], m: int, p: int) -> Tuple[int, ...]:
    h = (p - 1) // 2
    out = [0] * h
    for d in range(1, h + 1):
        md = (m * d) % p
        if md > h:
            md = p - md
        out[md - 1] = v[d - 1]
    return tuple(out)


def verify_p13_p17_nonfree_orbits() -> Dict[int, Dict[str, object]]:
    results: Dict[int, Dict[str, object]] = {}
    for p in (13, 17):
        h = (p - 1) // 2
        g = primitive_root_prime(p)
        mults = [pow(g, k, p) for k in range(h)]
        reps = enumerate_dp_bracelets(p)
        by_icv: Dict[Tuple[int, ...], List[Tuple[int, ...]]] = {}
        for J in reps:
            by_icv.setdefault(tuple(icv_direct(J, p)), []).append(J)
        z_icvs = [v for v, arr in by_icv.items() if len(arr) >= 2]
        visited: Set[Tuple[int, ...]] = set()
        orb_hist: Dict[int, int] = {}
        for v in z_icvs:
            if v in visited:
                continue
            orb = {permute_icv(v, m, p) for m in mults}
            visited.update(orb)
            orb_hist[len(orb)] = orb_hist.get(len(orb), 0) + 1
        results[p] = {"h": h, "a_p": len(z_icvs), "orbit_hist": orb_hist}
    require(results[13]["orbit_hist"] == {1: 2, 2: 2}, "p=13 orbit histogram mismatch")
    require(results[17]["orbit_hist"] == {4: 2, 8: 22}, "p=17 orbit histogram mismatch")
    return results


def build_paley_hall_31() -> Dict[str, List[int]]:
    p = 31
    g = 3
    cosets = [sorted(pow(g, 6 * t + r, p) for t in range(5)) for r in range(6)]
    return {
        "J_Paley": sorted(cosets[0] + cosets[2] + cosets[4]),
        "J_Hall_1": sorted(cosets[0] + cosets[1] + cosets[3]),
        "J_Hall_2": sorted(cosets[1] + cosets[2] + cosets[4]),
        "J_Hall_3": sorted(cosets[2] + cosets[3] + cosets[5]),
    }


def verify_186_edo_paley_hall_and_singer() -> Dict[str, object]:
    p = 31
    n = 186
    phi186 = cyclotomic_poly(n)
    require(len(phi186) - 1 == 60, "Phi_186 degree must be 60")
    require(not any(poly_mod_monic([-1] + [0] * 185 + [1], phi186)), "x^186 - 1 must vanish mod Phi_186")
    for prop_div in (93, 62, 31, 6):
        require(any(poly_mod_monic([-1] + [0] * (prop_div - 1) + [1], phi186)), f"x^{prop_div} - 1 must not vanish mod Phi_186")

    fam = build_paley_hall_31()
    names = ["J_Paley", "J_Hall_1", "J_Hall_2", "J_Hall_3"]
    js = [fam[nm] for nm in names]
    ss = [lift_hex_split(J, p) for J in js]

    target_icv31 = [7] * 15
    for idx, J in enumerate(js):
        require(len(J) == 15, f"{names[idx]} cardinality must be 15")
        require(icv_direct(J, p) == target_icv31, f"{names[idx]} ICV_31 must be [7]*15")
        err_2d = verify_2d_dft_tensor_identity(J, p)
        require(err_2d < 1e-10, f"2D DFT tensor error too large for {names[idx]}")

    mults31 = [pow(3, k, p) for k in range(15)]
    paley_borb = {canon_dihedral([(m * x) % p for x in fam["J_Paley"]], p) for m in mults31}
    hall_borb = {canon_dihedral([(m * x) % p for x in fam["J_Hall_1"]], p) for m in mults31}
    require(len(paley_borb) == 1, "Paley bracelet orbit under G_31 must have size 1")
    require(len(hall_borb) == 3, "Hall bracelet orbit under G_31 must have size 3")
    require(paley_borb.isdisjoint(hall_borb), "Paley and Hall bracelet orbits must be disjoint")

    z_icv_orb = {permute_icv(target_icv31, m, p) for m in mults31}
    require(len(z_icv_orb) == 1, "Z-quadruple ICV orbit under G_31 must have size 1 (stabilizer 15)")

    icv186_ref = icv_direct(ss[0], n)
    require(icv186_ref == icv_6p_from_icv_p(target_icv31, 15, p), "ICV_186 closed-form mismatch")
    specs = [dft_spectrum(S, n) for S in ss]
    for idx, S in enumerate(ss):
        require(len(S) == 46, "Lifted S186 cardinality must be 46")
        require(icv_direct(S, n) == icv186_ref, f"ICV_186 mismatch on member {idx}")
        require(not any(set_poly_mod_phi(S, phi186)), f"Phi_186 vanishing failed on member {idx}")
        require(polygon_free(S, n, (2, 3, 31)), f"Polygon-free check failed on member {idx}")
        require(specs[idx][1] < 1e-24, f"Fundamental harmonic balance error too large on member {idx}")

    for i in range(4):
        for j in range(i + 1, 4):
            require(not dihedral_equiv(js[i], js[j], p), f"D_31 collision between {i} and {j}")
            require(not dihedral_equiv(ss[i], ss[j], n), f"D_186 collision between {i} and {j}")

    max_dft_diff = max(
        max(abs(a - b) for a, b in zip(specs[i], specs[j]))
        for i in range(4)
        for j in range(i + 1, 4)
    )
    require(max_dft_diff < 1e-10, "DFT power spectrum mismatch across Z-quadruple")

    js_47 = [sorted(set(range(p)) - set(J)) for J in js]
    ss_47 = [lift_hex_split(J, p) for J in js_47]
    icv186_47_ref = icv_direct(ss_47[0], n)
    for idx, S in enumerate(ss_47):
        require(len(S) == 47, "Complementary S186 cardinality must be 47")
        require(icv_direct(js_47[idx], p) == [8] * 15, "Complementary ICV_31 must be [8]*15")
        require(icv_direct(S, n) == icv186_47_ref, "Complementary ICV_186 mismatch")
        require(not any(set_poly_mod_phi(S, phi186)), "Complementary Phi_186 vanishing failed")
        require(polygon_free(S, n, (2, 3, 31)), "Complementary polygon-free failed")

    j_singer_0 = [0, 1, 4, 10, 12, 17]
    singer_js = [sorted((pow(2, r, p) * x) % p for x in j_singer_0) for r in range(5)]
    singer_ss = [lift_hex_split(J, p) for J in singer_js]
    icv186_37_ref = icv_direct(singer_ss[0], n)
    for idx, S in enumerate(singer_ss):
        require(icv_direct(singer_js[idx], p) == [1] * 15, "Singer ICV_31 must be [1]*15")
        require(icv_direct(S, n) == icv186_37_ref, "Singer ICV_186 mismatch")
        require(not any(set_poly_mod_phi(S, phi186)), "Singer Phi_186 vanishing failed")
        require(polygon_free(S, n, (2, 3, 31)), "Singer polygon-free failed")
    for i in range(5):
        for j in range(i + 1, 5):
            require(not dihedral_equiv(singer_ss[i], singer_ss[j], n), "Singer D_186 collision")

    j29_gal_1 = [0, 2, 4, 7, 9, 13, 15, 18, 23]
    j29_gal_2 = sorted((12 * x) % 29 for x in j29_gal_1)
    require(icv_direct(j29_gal_1, 29) == icv_direct(j29_gal_2, 29), "p=29 Galois pair ICV mismatch")
    require(not dihedral_equiv(j29_gal_1, j29_gal_2, 29), "p=29 Galois pair unexpectedly D_29-equiv")
    j29_s7_1 = [0, 1, 5, 6, 11, 13, 14, 15, 17, 18, 20, 21, 22, 24]
    j29_s7_2 = [0, 1, 2, 4, 5, 6, 8, 9, 11, 14, 18, 22, 23, 24]
    v29_s7 = icv_direct(j29_s7_1, 29)
    require(v29_s7 == icv_direct(j29_s7_2, 29), "p=29 Stab=7 pair ICV mismatch")
    require(not dihedral_equiv(j29_s7_1, j29_s7_2, 29), "p=29 Stab=7 pair unexpectedly D_29-equiv")
    require(permute_icv(v29_s7, 4, 29) == tuple(v29_s7), "p=29 Stab=7 pair must be invariant under m=4")

    canonical = json.dumps({"S186": ss, "icv186": icv186_ref}, sort_keys=True)
    return {
        "phi186_degree": len(phi186) - 1,
        "paley_hall_J": fam,
        "S186_k46": {
            "S186_Paley": ss[0],
            "S186_Hall_1": ss[1],
            "S186_Hall_2": ss[2],
            "S186_Hall_3": ss[3],
        },
        "icv31_k46": target_icv31,
        "icv186_k46": icv186_ref,
        "paley_G31_bracelet_orbit_size": len(paley_borb),
        "hall_G31_bracelet_orbit_size": len(hall_borb),
        "zquad_G31_orbit_size": len(z_icv_orb),
        "zquad_G31_stabilizer_order": 15 // len(z_icv_orb),
        "max_dft_diff_k46": max_dft_diff,
        "complementary_k47_verified": True,
        "singer_k37_zquintuple_verified": True,
        "p29_galois_and_stab7_verified": True,
        "witness_sha256": hashlib.sha256(canonical.encode("utf-8")).hexdigest(),
    }


def run_verification() -> Dict[str, object]:
    part_a = verify_small_primes_bijection()
    part_b1 = verify_p13_p17_nonfree_orbits()
    part_b23 = verify_186_edo_paley_hall_and_singer()
    return {
        "status": "OK",
        "part_A_small_primes": part_a,
        "part_B1_nonfree_orbits": part_b1,
        "part_B23_186_edo": part_b23,
    }


if __name__ == "__main__":
    print(json.dumps(run_verification(), indent=2))
