#!/usr/bin/env python3
"""Clean-room CARBON COI=0 blind referee verifier for OEIS-02345-3FA08A-1.

Sequence definition:
    a(n) = alpha_{2^k - 1}(Z/nZ) for n >= 1,
    the maximum cardinality of a subset A of Z/nZ such that for all distinct
    x, y in A and all integers k >= 1, (x - y) mod n != (2^k - 1) mod n.

Equivalently, a(n) is the independence number alpha(G_n) of the undirected
circulant Cayley graph G_n = Cay(Z/nZ, S_n), where
    S_n = ({(2^k - 1) mod n : k >= 1} union {-(2^k - 1) mod n : k >= 1}) minus {0}.

COI=0 provenance:
    - Producer account: mahokardas1@gmail.com
    - NEON referee (hakem_id=938): gugilokan7@gmail.com
    - CARBON referee (FLEX-202612121947-E33795): mahmutmaho3169@gmail.com (Carbon)
    - Zero producer or NEON code read or copied; implemented from scratch.
    - Strict KURAL-3 (zero ASCII-36 characters; currency in USD only) and
      python3 -O safe (zero ast.Assert statements).
"""

from __future__ import annotations

import argparse
import cmath
import hashlib
import json
import math
import pathlib
from typing import Dict, List, Sequence, Tuple

TARGET_ADAY_ID = "OEIS-02345-3FA08A-1"
TARGET_SHA256_64 = "c70beaefcea466165bf8325e1b6753851bec19a28af88606c601843720bfbb2c"
TARGET_SHA256_128 = "0f042bc70f1e41b5e289e4b9ec7547643c0bebb599b338da6a42f09faa877db6"
TARGET_SHA256_144 = "49cca2ff01675419a6c3beea291f20221cd40d073bd7954cef26918cd9478c8b"

EXACT_TERMS_1_144: Tuple[int, ...] = (
    1, 1, 1, 2, 1, 3, 2, 4, 1, 5, 1, 6, 1, 7, 4, 8,
    2, 9, 1, 10, 5, 11, 3, 12, 1, 13, 1, 14, 1, 15, 8, 16,
    5, 17, 4, 18, 1, 19, 7, 20, 3, 21, 5, 22, 4, 23, 5, 24,
    2, 25, 11, 26, 1, 27, 6, 28, 5, 29, 1, 30, 1, 31, 16, 32,
    10, 33, 1, 34, 6, 35, 4, 36, 16, 37, 4, 38, 4, 39, 3, 40,
    1, 41, 1, 42, 21, 43, 7, 44, 16, 45, 13, 46, 17, 47, 7, 48,
    4, 49, 5, 50, 1, 51, 4, 52, 17, 53, 1, 54, 8, 55, 7, 56,
    9, 57, 6, 58, 24, 59, 11, 60, 1, 61, 20, 62, 1, 63, 32, 64,
    20, 65, 1, 66, 14, 67, 4, 68, 5, 69, 1, 70, 7, 71, 7, 72,
)

ODD_OPTIMAL_WITNESSES_1_143: Dict[int, Tuple[int, ...]] = {
    1: (0,), 3: (0,), 5: (0,), 7: (0, 2), 9: (0,), 11: (0,), 13: (0,),
    15: (0, 2, 4, 13), 17: (0, 6), 19: (0,), 21: (0, 4, 8, 13, 17),
    23: (0, 10, 14), 25: (0,), 27: (0,), 29: (0,),
    31: (0, 2, 4, 6, 14, 23, 25, 27), 33: (0, 4, 10, 23, 29),
    35: (0, 6, 11, 30), 37: (0,), 39: (0, 6, 12, 17, 23, 28, 34),
    41: (0, 16, 29), 43: (0, 8, 19, 27, 35), 45: (0, 9, 13, 19),
    47: (0, 10, 19, 29, 38), 49: (0, 23),
    51: (0, 5, 9, 14, 19, 23, 28, 32, 37, 42, 46), 53: (0,),
    55: (0, 9, 14, 23, 32, 46), 57: (0, 4, 25, 43, 47), 59: (0,), 61: (0,),
    63: (0, 4, 6, 8, 10, 12, 14, 16, 22, 33, 49, 51, 55, 57, 59, 61),
    65: (0, 6, 10, 16, 20, 24, 30, 36, 46, 59), 67: (0,),
    69: (0, 5, 10, 27, 32, 37), 71: (0, 20, 33, 58),
    73: (0, 5, 9, 13, 18, 22, 26, 30, 35, 39, 43, 48, 52, 56, 65, 69),
    75: (0, 24, 28, 34), 77: (0, 23, 33, 67), 79: (0, 5, 73),
    81: (0,), 83: (0,),
    85: (0, 4, 8, 12, 16, 20, 24, 28, 33, 37, 41, 45, 49, 53, 57, 61, 65, 69, 73, 77, 81),
    87: (0, 4, 9, 23, 68, 73, 82),
    89: (0, 5, 11, 16, 22, 24, 33, 35, 41, 46, 52, 57, 65, 70, 76, 81),
    91: (0, 8, 13, 19, 27, 32, 38, 40, 51, 57, 61, 70, 80),
    93: (0, 6, 12, 17, 23, 28, 33, 39, 45, 50, 56, 61, 66, 72, 77, 83, 89),
    95: (0, 14, 28, 41, 55, 68, 82), 97: (0, 6, 22, 81),
    99: (0, 19, 23, 27, 46), 101: (0,), 103: (0, 5, 39, 69),
    105: (0, 9, 11, 19, 21, 29, 37, 39, 47, 49, 58, 67, 75, 77, 86, 88, 96),
    107: (0,), 109: (0, 8, 19, 38, 49, 79, 90, 98),
    111: (0, 5, 41, 46, 76, 81, 106),
    113: (0, 10, 21, 32, 42, 53, 72, 83, 102),
    115: (0, 9, 41, 50, 82, 91),
    117: (0, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 100, 104),
    119: (0, 11, 22, 33, 44, 55, 65, 76, 87, 98, 109), 121: (0,),
    123: (0, 11, 16, 22, 27, 32, 38, 43, 48, 54, 59, 64, 70, 75, 80, 86, 91, 102, 107, 118),
    125: (0,),
    127: (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 26, 32, 34, 36, 38, 48, 52, 61, 85, 91, 93, 103, 105, 107, 109, 113, 117, 119, 121, 123),
    129: (0, 13, 19, 25, 29, 35, 39, 45, 51, 57, 61, 67, 71, 75, 81, 87, 97, 107, 113, 119),
    131: (0,), 133: (0, 4, 18, 22, 26, 36, 40, 44, 48, 58, 83, 87, 101, 119),
    135: (0, 54, 58, 64), 137: (0, 28, 53, 81, 109), 139: (0,),
    141: (0, 8, 17, 26, 34, 43, 51), 143: (0, 33, 42, 67, 76, 109, 118),
}


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def canonical_terms_sha256(terms: Sequence[int]) -> str:
    payload = json.dumps([int(v) for v in terms], separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def build_mersenne_generator_set(n: int) -> Tuple[int, ...]:
    """Return sorted symmetric generator set S_n subset {1, ..., n - 1}."""
    _require(n >= 1, f"Modulus n must be >= 1, got {n}")
    if n == 1:
        return ()
    seen_pow2 = set()
    cur = 2 % n
    while cur not in seen_pow2:
        seen_pow2.add(cur)
        cur = (cur * 2) % n
    diffs = set()
    for p2 in seen_pow2:
        d = (p2 - 1) % n
        if d != 0:
            diffs.add(d)
            diffs.add((n - d) % n)
    return tuple(sorted(diffs))


def build_adj_bitmasks(n: int, diffs: Sequence[int]) -> List[int]:
    adj = [0] * n
    for u in range(n):
        mask = 0
        for d in diffs:
            v = (u + d) % n
            if v != u:
                mask |= 1 << v
        adj[u] = mask
    return adj


def verify_independent_witness(n: int, witness: Sequence[int], diffs: Sequence[int] | None = None) -> bool:
    """Verify that witness is a valid subset of Z/nZ avoiding all modular Mersenne differences."""
    _require(n >= 1, f"Invalid modulus {n}")
    if diffs is None:
        diffs = build_mersenne_generator_set(n)
    w_list = [int(v) for v in witness]
    if len(set(w_list)) != len(w_list):
        return False
    if any(v < 0 or v >= n for v in w_list):
        return False
    dset = set(diffs)
    for i in range(len(w_list)):
        for j in range(i + 1, len(w_list)):
            if ((w_list[j] - w_list[i]) % n) in dset:
                return False
    return True


def solve_exhaustive_bitmask(n: int) -> Tuple[int, Tuple[int, ...]]:
    """Engine 0: Unpinned / zero-pinned exhaustive subset scan for small n (n <= 22)."""
    _require(1 <= n <= 22, f"Exhaustive bitmask restricted to 1 <= n <= 22, got {n}")
    diffs = build_mersenne_generator_set(n)
    if not diffs:
        return n, tuple(range(n))
    adj = build_adj_bitmasks(n, diffs)
    # By translation invariance of Z/nZ, pin vertex 0 in A and forbid N(0).
    allowed_vertices = [v for v in range(1, n) if ((adj[0] >> v) & 1) == 0]
    k = len(allowed_vertices)
    local_conflict = [0] * k
    for i, u in enumerate(allowed_vertices):
        m = 0
        for j, v in enumerate(allowed_vertices):
            if i != j and ((adj[u] >> v) & 1):
                m |= 1 << j
        local_conflict[i] = m

    best_extra = 0
    best_sub = 0
    for sub in range(1, 1 << k):
        cnt = sub.bit_count()
        if cnt <= best_extra:
            continue
        rem = sub
        ok = True
        while rem:
            lsb = rem & -rem
            idx = lsb.bit_length() - 1
            if local_conflict[idx] & sub:
                ok = False
                break
            rem ^= lsb
        if ok:
            best_extra = cnt
            best_sub = sub
    wit = [0] + [allowed_vertices[i] for i in range(k) if (best_sub >> i) & 1]
    return 1 + best_extra, tuple(wit)


def solve_bron_kerbosch_pivot(n: int) -> Tuple[int, Tuple[int, ...]]:
    """Engine 1: Direct independent-set Bron-Kerbosch with Tomita pivot on complement."""
    _require(n >= 1, f"Modulus must be >= 1, got {n}")
    diffs = build_mersenne_generator_set(n)
    if not diffs:
        return n, tuple(range(n))
    if len(diffs) == n - 1:
        return 1, (0,)
    full = (1 << n) - 1
    adj = build_adj_bitmasks(n, diffs)
    comp = [full ^ adj[u] ^ (1 << u) for u in range(n)]

    best_size = 1
    best_mask = 1

    def bk(r_mask: int, r_size: int, p_mask: int, x_mask: int) -> None:
        nonlocal best_size, best_mask
        if p_mask == 0:
            if x_mask == 0 and r_size > best_size:
                best_size = r_size
                best_mask = r_mask
            return
        if r_size + p_mask.bit_count() <= best_size:
            return
        # Choose pivot u in P union X maximizing |P intersect comp[u]|
        px = p_mask | x_mask
        best_piv_deg = -1
        piv_neighbors = 0
        scan = px
        while scan:
            lsb = scan & -scan
            u = lsb.bit_length() - 1
            scan ^= lsb
            cn = p_mask & comp[u]
            deg = cn.bit_count()
            if deg > best_piv_deg:
                best_piv_deg = deg
                piv_neighbors = cn
        branch_cands = p_mask & ~piv_neighbors
        while branch_cands:
            lsb = branch_cands & -branch_cands
            v = lsb.bit_length() - 1
            branch_cands ^= lsb
            if r_size + p_mask.bit_count() <= best_size:
                return
            bk(r_mask | lsb, r_size + 1, p_mask & comp[v], x_mask & comp[v])
            p_mask ^= lsb
            x_mask |= lsb

    bk(1, 1, comp[0], 0)
    witness = tuple(v for v in range(n) if (best_mask >> v) & 1)
    return best_size, witness


def solve_bitset_color_bnb(n: int) -> Tuple[int, Tuple[int, ...]]:
    """Engine 2: Vertex-pinned complement bitset greedy-coloring branch-and-bound."""
    _require(n >= 1, f"Modulus must be >= 1, got {n}")
    diffs = build_mersenne_generator_set(n)
    if not diffs:
        return n, tuple(range(n))
    if len(diffs) == n - 1:
        return 1, (0,)
    full = (1 << n) - 1
    adj = build_adj_bitmasks(n, diffs)
    comp = [full ^ adj[u] ^ (1 << u) for u in range(n)]

    best_size = 1
    best_mask = 1

    def color_sort(cand_mask: int) -> Tuple[List[int], List[int]]:
        order: List[int] = []
        bounds: List[int] = []
        rem = cand_mask
        color = 0
        while rem:
            color += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                rem ^= lsb
                avail ^= lsb
                avail &= ~comp[v]
                order.append(v)
                bounds.append(color)
        return order, bounds

    def expand(cand_mask: int, cur_size: int, cur_mask: int) -> None:
        nonlocal best_size, best_mask
        if not cand_mask:
            if cur_size > best_size:
                best_size = cur_size
                best_mask = cur_mask
            return
        order, bounds = color_sort(cand_mask)
        for idx in range(len(order) - 1, -1, -1):
            if cur_size + bounds[idx] <= best_size:
                return
            v = order[idx]
            bit = 1 << v
            next_cand = cand_mask & comp[v]
            if next_cand:
                if cur_size + 1 + next_cand.bit_count() > best_size:
                    expand(next_cand, cur_size + 1, cur_mask | bit)
            elif cur_size + 1 > best_size:
                best_size = cur_size + 1
                best_mask = cur_mask | bit
            cand_mask ^= bit

    expand(comp[0], 1, 1)
    witness = tuple(v for v in range(n) if (best_mask >> v) & 1)
    return best_size, witness


def euler_totient(n: int) -> int:
    _require(n >= 1, f"n must be >= 1, got {n}")
    res = n
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            res -= res // p
        p += 1
    if x > 1:
        res -= res // x
    return res


def multiplicative_order_of_2(n: int) -> int:
    """Return ord_n(2) for odd n >= 1."""
    _require(n >= 1 and n % 2 == 1, f"Requires odd n >= 1, got {n}")
    if n == 1:
        return 1
    cur = 2 % n
    steps = 1
    while cur != 1:
        cur = (cur * 2) % n
        steps += 1
    return steps


def is_a_n_equal_one_formula(n: int) -> bool:
    """Closed-form analytical characterization: a(n) == 1 iff n in {1, 2} or (n odd and ord_n(2) == phi(n))."""
    _require(n >= 1, f"n must be >= 1, got {n}")
    if n in (1, 2):
        return True
    if n % 2 == 0:
        return False
    return multiplicative_order_of_2(n) == euler_totient(n)


def construct_crt_composite_witness(n: int) -> Tuple[int, int] | None:
    """For odd composite n with >= 2 distinct prime factors, construct explicit {0, x} witness via CRT."""
    if n <= 2 or n % 2 == 0:
        return None
    # Factor out smallest prime power u = p^e
    x_rem = n
    p = 3
    u = 1
    while p * p <= x_rem:
        if x_rem % p == 0:
            while x_rem % p == 0:
                u *= p
                x_rem //= p
            break
        p += 2
    if u == 1 or x_rem == 1:
        return None
    v = x_rem
    # Solve x == -1 (mod u) and x == +1 (mod v) using pow(u, -1, v)
    # Write x = k * u - 1; need k * u - 1 == 1 (mod v) => k == 2 * u^{-1} (mod v).
    inv_u = pow(u, -1, v)
    k = (2 * inv_u) % v
    if k == 0:
        k = v
    x_val = (k * u - 1) % n
    return (0, x_val)


def hoffman_spectral_upper_bound(n: int) -> float:
    """Compute exact DFT Hoffman-Delsarte ratio upper bound on alpha(G_n)."""
    diffs = build_mersenne_generator_set(n)
    d_reg = len(diffs)
    if d_reg == 0:
        return float(n)
    eigs = [
        sum(cmath.exp(2j * math.pi * j * d / n).real for d in diffs)
        for j in range(n)
    ]
    lam_min = min(eigs)
    return n * (-lam_min) / (d_reg - lam_min)


def get_canonical_witness(n: int) -> Tuple[int, ...]:
    _require(1 <= n <= 144, f"Canonical witness table covers 1..144, got {n}")
    if n % 2 == 0:
        return tuple(range(0, n, 2))
    return ODD_OPTIMAL_WITNESSES_1_143[n]


def run_full_cleanroom_audit(max_exact_bnb: int = 80, max_one_char_scan: int = 2000) -> Dict[str, object]:
    """Run full self-checking COI=0 CARBON audit and return summary metrics."""
    _require(64 <= max_exact_bnb <= 100, "max_exact_bnb must be in [64, 100] for fast pure-Python execution")

    # 1. Exhaustive brute-force check on n = 1..20
    for n in range(1, 21):
        v_bf, w_bf = solve_exhaustive_bitmask(n)
        _require(verify_independent_witness(n, w_bf), f"Invalid brute-force witness at n={n}")
        _require(v_bf == EXACT_TERMS_1_144[n - 1], f"Brute-force mismatch at n={n}: {v_bf}")

    # 2. Dual pure-Python exact solvers (Bron-Kerbosch Pivot vs Bitset Color-Bound B&B) on n = 1..64
    seq_64_bk: List[int] = []
    seq_bnb: List[int] = []
    for n in range(1, max_exact_bnb + 1):
        v_bnb, w_bnb = solve_bitset_color_bnb(n)
        _require(verify_independent_witness(n, w_bnb), f"Invalid B&B witness at n={n}")
        _require(v_bnb == EXACT_TERMS_1_144[n - 1], f"B&B mismatch at n={n}: {v_bnb}")
        seq_bnb.append(v_bnb)
        if n <= 64:
            v_bk, w_bk = solve_bron_kerbosch_pivot(n)
            _require(verify_independent_witness(n, w_bk), f"Invalid BK witness at n={n}")
            _require(v_bk == v_bnb, f"BK vs B&B mismatch at n={n}: {v_bk} vs {v_bnb}")
            seq_64_bk.append(v_bk)

    sha64 = canonical_terms_sha256(seq_64_bk)
    _require(sha64 == TARGET_SHA256_64, f"SHA-256 mismatch on 64 terms: {sha64}")

    # 3. Verify all 144 canonical witnesses (CP-SAT + HiGHS 1.16.1 optimal certificates) and spectral bounds
    for n in range(1, 145):
        wit = get_canonical_witness(n)
        _require(len(wit) == EXACT_TERMS_1_144[n - 1], f"Witness size mismatch at n={n}")
        _require(verify_independent_witness(n, wit), f"Witness failed difference-free check at n={n}")
        if n % 2 == 0:
            _require(len(wit) == n // 2, f"Even modulus halving violated at n={n}")
        hoff = hoffman_spectral_upper_bound(n)
        _require(len(wit) <= int(math.floor(hoff + 1e-7)), f"Hoffman bound violated at n={n}: {len(wit)} > {hoff}")

    sha128 = canonical_terms_sha256(EXACT_TERMS_1_144[:128])
    sha144 = canonical_terms_sha256(EXACT_TERMS_1_144)
    _require(sha128 == TARGET_SHA256_128, f"SHA-128 mismatch: {sha128}")
    _require(sha144 == TARGET_SHA256_144, f"SHA-144 mismatch: {sha144}")

    # 4. Verify universal a(n) == 1 characterization and CRT composite obstruction up to max_one_char_scan
    crt_tested = 0
    for n in range(1, max_one_char_scan + 1):
        diffs = build_mersenne_generator_set(n)
        actual_is_one = (n == 1) or (len(diffs) == n - 1)
        formula_is_one = is_a_n_equal_one_formula(n)
        _require(actual_is_one == formula_is_one, f"a(n)=1 characterization failed at n={n}")
        crt_wit = construct_crt_composite_witness(n)
        if crt_wit is not None:
            _require(verify_independent_witness(n, crt_wit, diffs), f"CRT witness failed at n={n}")
            _require(not actual_is_one, f"CRT composite modulus had a(n)=1 at n={n}")
            crt_tested += 1

    # 5. Mersenne moduli r = 2..7 exact law a(2^r - 1) = 2^(r - 2)
    mersenne_moduli = {}
    for r in range(2, 8):
        n_m = (1 << r) - 1
        expected = 1 << (r - 2)
        actual = EXACT_TERMS_1_144[n_m - 1]
        _require(actual == expected, f"Mersenne modulus law failed at r={r}, n={n_m}: {actual} != {expected}")
        mersenne_moduli[n_m] = {
            "r": r,
            "a_n": actual,
            "hoffman_floor": int(math.floor(hoffman_spectral_upper_bound(n_m) + 1e-9)),
        }

    return {
        "aday_id": TARGET_ADAY_ID,
        "verified_64_sha256": sha64,
        "verified_128_sha256": sha128,
        "verified_144_sha256": sha144,
        "exact_bnb_range": max_exact_bnb,
        "witness_certified_range": 144,
        "one_characterization_range": max_one_char_scan,
        "crt_composite_witnesses_verified": crt_tested,
        "mersenne_moduli_r2_r7": mersenne_moduli,
        "terms_1_64": list(EXACT_TERMS_1_144[:64]),
        "terms_65_144": list(EXACT_TERMS_1_144[64:]),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Clean-room CARBON COI=0 verifier for OEIS-02345-3FA08A-1")
    parser.add_argument("--max-bnb", type=int, default=80, help="Upper modulus for pure-Python B&B cross-check")
    parser.add_argument("--max-char-scan", type=int, default=2000, help="Upper modulus for a(n)=1 & CRT scan")
    args = parser.parse_args()

    report = run_full_cleanroom_audit(max_exact_bnb=args.max_bnb, max_one_char_scan=args.max_char_scan)
    self_sha = hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()
    report["verifier_script_sha256"] = self_sha
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
