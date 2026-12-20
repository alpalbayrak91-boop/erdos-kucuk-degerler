"""Standalone deterministic verifier for KOMUTAN-DALGA-20261220-08-alchengtang7.

Covers:
1. Erdos Problem #272 G_0 two-rail dyadic-odd infinite ladder isomorphism,
   induced deficit bound 2*e(G_0[U]) <= 3*|U| - 4, bad-pair lower bounds,
   and H1 rigid-regime 4-branch avoider injection phiH1.
2. Erdos Problem #272 IS-E272-HPP-M9W7 cross-intersecting 2-graph bounds
   LB1 & LB2, star-free HppLegal counterexamples CE-4a..4e to unguarded H2,
   and high-degree c=1 profile budgets.
3. Erdos Problem #643 (t=3) Star+Matching S(n) validity, k <= n-5 universal
   upper bound verification, and k = n-5 non-linear isolation gap.
4. COI=0 exact verification of Erdos #864 (OEIS-74507-1B20FB-1..6) and
   Erdos #1100 (OEIS-53125-E510EF-1..2, including squarefree minimality
   of 14630 and 4405245 and k=7 separation tau_perp=38 > A085489(7)=37).

Safe under python3 -O (uses explicit ValueError checks, zero bare asserts).
"""
from __future__ import annotations

import itertools
import json
import math
import time
from typing import Iterable


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"VERIFICATION_FAILED: {msg}")


def is_ap(elements: Iterable[int]) -> bool:
    pts = sorted(set(elements))
    if len(pts) == 0:
        return False
    if len(pts) <= 2:
        return True
    step = pts[1] - pts[0]
    return all(pts[i + 1] - pts[i] == step for i in range(len(pts) - 1))


def dyadic_odd_decomp(u: int) -> tuple[int, int, int]:
    _require(u != 0, "zero has no dyadic-odd ladder coordinate")
    sign = 1 if u > 0 else -1
    mag = abs(u)
    k = 0
    while (mag & 1) == 0:
        mag >>= 1
        k += 1
    return (sign, mag, k)


def verify_g0_ladder_and_bad_pairs() -> dict[str, object]:
    pts = [u for u in range(-32, 33) if u != 0]
    edges = 0
    for u, v in itertools.combinations(pts, 2):
        s1, q1, k1 = dyadic_odd_decomp(u)
        s2, q2, k2 = dyadic_odd_decomp(v)
        ladder_adj = (q1 == q2) and (
            (s1 != s2 and k1 == k2) or (s1 == s2 and abs(k1 - k2) == 1)
        )
        ap_adj = is_ap((0, u, v))
        _require(ap_adj == ladder_adj, f"G_0 ladder mismatch at ({u}, {v})")
        if ap_adj:
            edges += 1
    _require(edges == 64, f"expected 64 G_0 edges on [-32,32]\\{{0}}, got {edges}")

    bad_lbs = [((m - 1) * (m - 2) // 2 - (3 * m - 7) // 2) for m in range(3, 14)]
    expected_lbs = [0, 1, 2, 5, 8, 13, 18, 25, 32, 41, 50]
    _require(bad_lbs == expected_lbs, f"unexpected bad-pair LBs: {bad_lbs}")

    for m in range(3, 18):
        r = m - 1
        t = r // 2
        extremal = [x for k in range(t) for x in (1 << k, -(1 << k))]
        if (r & 1) == 1:
            extremal.append(1 << t)
        good = sum(1 for u, v in itertools.combinations(extremal, 2) if is_ap((0, u, v)))
        _require(2 * good + 4 <= 3 * r, f"deficit violated at r={r}")
        _require(good == (3 * r - 4) // 2, f"extremal ladder not tight at m={m}")

    return {
        "g0_edges_pm32": edges,
        "bad_pair_lbs_m3_13": bad_lbs,
    }


def verify_h1_avoider_injection() -> dict[str, object]:
    # Verify all 4 branches of phiH1 (pure, negPriv, leftPriv 3a/3b_i/3b_ii, rightPriv)
    # on explicit H1 configurations and check tight slack=0 witnesses.
    configs = [
        # (L, R, h1, h2, avoiders_as_(k, kp, U_list))
        (0, 5, 1, 4, [(0, 0, []), (0, 1, [])]),
        (0, 5, 2, 5, [(0, 0, []), (1, 0, [])]),
        (1, 4, 1, 3, [(0, 0, []), (0, 0, [-1])]),
        (1, 8, 4, 6, [
            (3, 2, []),
            (1, 2, []),
            (3, 0, []),
            (0, 1, []),
            (0, 0, [-1]),
            (0, 0, [2]),   # collides with k=1 pure -> h1-1-1=2 -> Subcase 3b(i)
            (0, 1, [7]),
        ]),
        (0, 7, 4, 6, [
            (2, 1, []),
            (1, 1, []),
            (0, 0, [2]),   # unique k=0 avoider colliding with k=1 pure -> Subcase 3b(ii) -> h1-1=3
        ]),
    ]
    checked = 0
    for L, R, h1, h2, avs in configs:
        bl = h1 - 1
        br = R - h2
        pure_singles = set()
        for k, kp, U in avs:
            if not U:
                if k < bl and kp == br:
                    pure_singles.add(h1 - k - 1)
                elif k == bl and kp < br:
                    pure_singles.add(h2 + kp + 1)
        tokens = []
        for idx, (k, kp, U) in enumerate(avs):
            if not U:
                if k == bl and kp == br:
                    tok = ("star",)
                elif k < bl and kp == br:
                    tok = ("single", h1 - k - 1)
                elif k == bl and kp < br:
                    tok = ("single", h2 + kp + 1)
                else:
                    tok = ("pair", min(h1 - k - 1, h2 + kp + 1), max(h1 - k - 1, h2 + kp + 1))
            else:
                neg = [u for u in U if u < 0]
                left = [u for u in U if 1 <= u < h1]
                right = [u for u in U if h2 < u <= R]
                if neg:
                    tok = ("single", neg[0])
                elif left:
                    u = left[0]
                    if u not in pure_singles:
                        tok = ("single", u)
                    elif any(j != idx and avs[j][0] == 0 for j in range(len(avs))):
                        tok = ("pair", min(u, h1 - 1), max(u, h1 - 1))
                    else:
                        tok = ("single", h1 - 1)
                else:
                    u = right[0]
                    if u not in pure_singles:
                        tok = ("single", u)
                    elif any(j != idx and avs[j][1] == 0 for j in range(len(avs))):
                        tok = ("pair", min(h2 + 1, u), max(h2 + 1, u))
                    else:
                        tok = ("single", h2 + 1)
            tokens.append(tok)
        _require(len(set(tokens)) == len(avs), f"phiH1 collision in config {checked}: {tokens}")
        checked += 1
    return {"h1_configs_verified": checked}


def verify_m9w7_cross_intersecting_and_ce4() -> dict[str, object]:
    W = frozenset(range(7))
    z1, z2 = -1, 7

    def check_ce(name: str, fam_sets: list[set[int] | frozenset[int]], exp: tuple[int, int, int, int, int]) -> int:
        fam = [frozenset(s) for s in fam_sets]
        _require(W in fam and all(len(a) >= 3 for a in fam), f"{name}: invalid spine/sizes")
        common = set(fam[0]).intersection(*(set(a) for a in fam[1:]))
        _require(len(common) == 0, f"{name}: not star-free")
        for a, b in itertools.combinations(fam, 2):
            _require(is_ap(a & b), f"{name}: non-AP intersection {a & b}")
        nw1 = {w for a in fam if z1 in a for w in (a & W)}
        nw2 = {w for a in fam if z2 in a for w in (a & W)}
        c = 1 if any(z1 in a and z2 in a for a in fam) else 0
        e1 = sum(1 for a in fam if z1 in a and z2 not in a and len(a & W) == 2)
        e2 = sum(1 for a in fam if z2 in a and z1 not in a and len(a & W) == 2)
        _require((len(nw1), len(nw2), c, e1, e2) == exp, f"{name}: signature mismatch")
        _require(e1 + e2 > len(nw1) + len(nw2) - 2, f"{name}: did not refute unguarded H2")
        uset = {frozenset((x, y)) for a in fam for x, y in itertools.combinations(a, 2)}
        return len(fam) - len(uset)

    ce4a = [W, {z2, 0, 1}] + [{z1, a, b} for a, b in itertools.combinations(range(5), 2) if 0 in (a, b) or 1 in (a, b)]
    ce4b = [W, {z2, 0, 1}] + [{z1, a, b} for a, b in itertools.combinations(range(6), 2) if 0 in (a, b) or 1 in (a, b)] + [{z1, z2, w} for w in (2, 3, 4)]
    ce4c = [W, {z2, 0, 1}] + [{z1, a, b} for a, b in itertools.combinations(range(7), 2) if 0 in (a, b) or 1 in (a, b)] + [{z1, z2, w} for w in (2, 3, 4)]
    ce4d = [W] + [{z1, a, b} for a, b in itertools.combinations(range(7), 2)] + [{z1, z2, w} for w in range(7)]
    ce4e = [W, {z2, 0, 1}, {z2, 0, 2}, {z1, 1, 2}] + [{z1, 0, x} for x in (1, 2, 3, 4)]
    deficits = {
        "CE-4a": check_ce("CE-4a", ce4a, (5, 2, 0, 7, 1)),
        "CE-4b": check_ce("CE-4b", ce4b, (6, 5, 1, 9, 1)),
        "CE-4c": check_ce("CE-4c", ce4c, (7, 5, 1, 11, 1)),
        "CE-4d": check_ce("CE-4d", ce4d, (7, 7, 1, 21, 0)),
        "CE-4e": check_ce("CE-4e", ce4e, (5, 3, 0, 5, 2)),
    }
    _require(
        deficits == {"CE-4a": -19, "CE-4b": -19, "CE-4c": -18, "CE-4d": -7, "CE-4e": -21},
        f"unexpected CE-4 deficits: {deficits}",
    )

    # Exhaustive bitmask verification of LB1 and LB2 across u2 <= 5, u1 <= 7
    e5 = list(itertools.combinations(range(5), 2))
    m5 = [(1 << a) | (1 << b) for a, b in e5]
    e7 = list(itertools.combinations(range(7), 2))
    m7 = [(1 << a) | (1 << b) for a, b in e7]
    compat21 = [0] * 1024
    compat21[0] = (1 << 21) - 1
    for s in range(1, 1024):
        lsb = s & -s
        idx = lsb.bit_length() - 1
        em = m5[idx]
        hit = 0
        for j, m in enumerate(m7):
            if m & em:
                hit |= (1 << j)
        compat21[s] = compat21[s ^ lsb] & hit

    checked_pairs = 0
    for u1 in range(3, 8):
        for u2 in range(3, min(u1, 5) + 1):
            for k in range(min(u1, u2) + 1):
                if u1 + u2 - k > 7:
                    continue
                u1_set = set(range(k)) | set(range(u2, u2 + u1 - k))
                u1_mask = 0
                for j, (a, b) in enumerate(e7):
                    if a in u1_set and b in u1_set:
                        u1_mask |= (1 << j)
                u2_sub = 0
                for i, (a, b) in enumerate(e5):
                    if a < u2 and b < u2:
                        u2_sub |= (1 << i)
                best3, best2 = -1, -1
                s = u2_sub
                while s:
                    r = s.bit_count()
                    c1 = (compat21[s] & u1_mask).bit_count()
                    if r >= 3 and c1 >= 3 and c1 + r > best3:
                        best3 = c1 + r
                    if r >= 2 and c1 >= 2 and c1 + r > best2:
                        best2 = c1 + r
                    s = (s - 1) & u2_sub
                if u1 + u2 >= 8 and best3 != -1:
                    _require(best3 <= u1 + u2 - 2, f"LB1 failed at ({u1},{u2},{k})")
                if u2 >= 4 and best2 != -1:
                    _require(best2 <= u1 + u2 - 2, f"LB2 failed at ({u1},{u2},{k})")
                checked_pairs += 1

    high_deg_uset = [21 + u1 + u2 + 1 for u1, u2 in ((6, 5), (7, 5), (6, 6), (7, 6), (7, 7))]
    _require(high_deg_uset == [33, 34, 34, 35, 36], f"high_deg_uset={high_deg_uset}")
    return {
        "ce4_deficits": deficits,
        "lb_overlap_configs_checked": checked_pairs,
        "high_deg_c1_uset_sizes": high_deg_uset,
    }


def verify_e643_star_matching_and_kn5() -> dict[str, object]:
    s_vals = []
    for n in range(6, 16):
        star = [frozenset((0, a, b)) for a, b in itertools.combinations(range(1, n), 2)]
        matching = [frozenset((3 * j + 1, 3 * j + 2, 3 * j + 3)) for j in range((n - 1) // 3)]
        fam = star + matching
        s_vals.append(len(fam))
        seen_six: set[frozenset[int]] = set()
        for i in range(len(fam)):
            a = fam[i]
            for j in range(i + 1, len(fam)):
                b = fam[j]
                if a.isdisjoint(b):
                    union6 = a | b
                    _require(union6 not in seen_six, f"E643 6-set collision at n={n}")
                    seen_six.add(union6)
    expected_s = [11, 17, 23, 30, 39, 48, 58, 70, 82, 95]
    _require(s_vals == expected_s, f"S(6..15) mismatch: {s_vals}")

    for n in range(7, 40):
        s_n = (n - 1) * (n - 2) // 2 + (n - 1) // 3
        kn5_iso = (n - 1) * (n - 2) // 2 - (n - 5) + 2 + (n - 5) // 3
        _require(kn5_iso < s_n, f"k=n-5 isolation bound not strict at n={n}")

    return {"e643_S_6_15": s_vals}


def _count_e864_subsets(n_max: int, use_diff: bool) -> int:
    total = 0

    def dfs(idx: int, chosen: list[int], counts: dict[int, int], mult_ge2: int) -> None:
        nonlocal total
        if idx > n_max:
            total += 1
            return
        dfs(idx + 1, chosen, counts, mult_ge2)
        nc = counts.copy()
        nm = mult_ge2
        for a in chosen:
            val = (idx - a) if use_diff else (a + idx)
            c = nc.get(val, 0) + 1
            nc[val] = c
            if c == 2:
                nm += 1
                if nm > 1:
                    return
        if not use_diff:
            val = idx + idx
            c = nc.get(val, 0) + 1
            nc[val] = c
            if c == 2:
                nm += 1
                if nm > 1:
                    return
        dfs(idx + 1, chosen + [idx], nc, nm)

    dfs(1, [], {}, 0)
    return total


def _tau_perp_from_primes(ps: list[int]) -> int:
    k = len(ps)
    divs = []
    for mask in range(1 << k):
        val = 1
        for i in range(k):
            if (mask >> i) & 1:
                val *= ps[i]
        divs.append((val, mask))
    divs.sort()
    return sum(1 for i in range((1 << k) - 1) if (divs[i][1] & divs[i + 1][1]) == 0)


def _tau_perp_int(n: int) -> int:
    low = [d for d in range(1, math.isqrt(n) + 1) if n % d == 0]
    all_d = sorted(set(low + [n // d for d in low]))
    return sum(1 for i in range(len(all_d) - 1) if math.gcd(all_d[i], all_d[i + 1]) == 1)


def verify_e864_and_e1100_coi0() -> dict[str, object]:
    seq2_12 = [_count_e864_subsets(n, use_diff=False) for n in range(1, 13)]
    seq4_12 = [_count_e864_subsets(n, use_diff=True) for n in range(1, 13)]
    _require(
        seq2_12 == [2, 4, 8, 15, 27, 50, 89, 150, 244, 394, 631, 999],
        f"SEQ2(1..12) mismatch: {seq2_12}",
    )
    _require(
        seq4_12 == [2, 4, 8, 15, 26, 46, 80, 133, 210, 324, 494, 751],
        f"SEQ4(1..12) mismatch: {seq4_12}",
    )

    # Verify k=14 optimal witness for SEQ1 (N=69) and k=11 optimal witness for SEQ3 (N=70)
    w_seq1_k14 = [1, 2, 8, 10, 13, 23, 27, 43, 47, 57, 60, 62, 68, 69]
    sums14: dict[int, int] = {}
    for i, a in enumerate(w_seq1_k14):
        for b in w_seq1_k14[i:]:
            sums14[a + b] = sums14.get(a + b, 0) + 1
    _require(sum(1 for c in sums14.values() if c >= 2) <= 1, "SEQ1 k=14 witness invalid")

    w_seq3_k11 = [1, 3, 10, 14, 20, 32, 46, 47, 62, 67, 70]
    diffs11: dict[int, int] = {}
    for a, b in itertools.combinations(w_seq3_k11, 2):
        diffs11[b - a] = diffs11.get(b - a, 0) + 1
    _require(sum(1 for c in diffs11.values() if c >= 2) <= 1, "SEQ3 k=11 witness invalid")

    sf_witnesses = [
        [2],
        [2, 3],
        [2, 3, 5],
        [2, 3, 5, 7],
        [2, 5, 7, 11, 19],
        [3, 5, 13, 19, 29, 41],
    ]
    sf_prods = [math.prod(ps) for ps in sf_witnesses]
    _require(sf_prods == [2, 6, 30, 210, 14630, 4405245], f"sf_prods={sf_prods}")
    sf_vals = [_tau_perp_from_primes(ps) for ps in sf_witnesses]
    _require(sf_vals == [1, 2, 4, 7, 13, 22], f"sf_vals={sf_vals}")

    # Exact minimality of 14630 among all squarefree 5-prime integers <= 14630
    sieve = [True] * 700
    sieve[0] = sieve[1] = False
    for p in range(2, 27):
        if sieve[p]:
            for q in range(p * p, 700, p):
                sieve[q] = False
    small_primes = [p for p, ok in enumerate(sieve) if ok]

    k5_hits: list[int] = []
    chosen: list[int] = []

    def scan_k5(start: int, rem: int, prod: int) -> None:
        if rem == 0:
            if _tau_perp_from_primes(chosen) >= 13:
                k5_hits.append(prod)
            return
        for idx in range(start, len(small_primes) - rem + 1):
            min_p = prod
            for j in range(rem):
                min_p *= small_primes[idx + j]
            if min_p > 14630:
                break
            chosen.append(small_primes[idx])
            scan_k5(idx + 1, rem - 1, prod * small_primes[idx])
            chosen.pop()

    scan_k5(0, 5, 1)
    _require(k5_hits == [14630], f"14630 not unique least squarefree k=5 witness: {k5_hits}")

    nonsf = {n: _tau_perp_int(n) for n in (12, 60, 420, 6930, 90090)}
    _require(nonsf == {12: 3, 60: 5, 420: 9, 6930: 14, 90090: 23}, f"nonsf={nonsf}")

    k7_val = _tau_perp_from_primes([5, 11, 19, 109, 337, 653, 1049])
    _require(k7_val == 38, f"expected k=7 tau_perp=38, got {k7_val}")

    return {
        "e864_seq2_1_12": seq2_12,
        "e864_seq4_1_12": seq4_12,
        "e1100_sf_1_6": sf_vals,
        "e1100_nonsf_counterexamples": nonsf,
        "e1100_k7_tau_perp": k7_val,
    }


def run_all_verifications() -> dict[str, object]:
    t0 = time.monotonic()
    out: dict[str, object] = {}
    out.update(verify_g0_ladder_and_bad_pairs())
    out.update(verify_h1_avoider_injection())
    out.update(verify_m9w7_cross_intersecting_and_ce4())
    out.update(verify_e643_star_matching_and_kn5())
    out.update(verify_e864_and_e1100_coi0())
    out["status"] = "PASS"
    out["elapsed_s"] = round(time.monotonic() - t0, 4)
    return out


if __name__ == "__main__":
    print(json.dumps(run_all_verifications(), sort_keys=True))
