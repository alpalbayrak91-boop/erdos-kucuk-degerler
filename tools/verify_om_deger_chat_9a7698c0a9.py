#!/usr/bin/env python3
"""
Independent clean-room mathematical verification for Open Math UltraMath #73
(session chat-9a7698c0a9, Erdos Problem 301: unit-fraction-free subsets).

Zero floating-point reliance in proofs/certificates (`fractions.Fraction` + exact
integer bitmask / LCM arithmetic); `-O` safe (no bare `assert` statements).
"""

from __future__ import annotations
import functools
import json
import math
from fractions import Fraction
from typing import Dict, List, Tuple

OEIS_A390394_1_63: List[int] = [
    1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 10, 11, 12, 12, 13,
    14, 15, 16, 16, 17, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 25,
    26, 27, 27, 27, 28, 29, 30, 30, 31, 32, 33, 34, 34, 35, 36, 36,
    37, 38, 39, 40, 41, 41, 41, 41, 42, 43, 44, 44, 45, 46, 46,
]

EXACT_I_1_48: List[int] = [
    1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10, 10, 11, 12, 12, 13,
    14, 14, 15, 15, 16, 17, 18, 18, 19, 20, 21, 20, 21, 21, 22, 23,
    23, 24, 24, 24, 25, 26, 27, 27, 28, 28, 29, 30, 30, 31, 32, 32,
]

EXACT_MAX_COUNTS_1_48: List[int] = [
    1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 7, 7, 7, 18, 18,
    18, 2, 2, 5, 5, 5, 5, 25, 25, 25, 25, 29, 29, 55, 55, 55,
    3, 3, 6, 81, 81, 81, 81, 165, 165, 8, 8, 8, 22, 22, 22, 53,
]

MIN_DIST_N48_EXACT: Dict[int, int] = {
    3: 23, 4: 43, 5: 58, 6: 68, 7: 65, 8: 62, 9: 53,
    10: 44, 11: 27, 12: 14, 13: 9, 14: 4, 15: 1,
}

MIN_MAXIMAL_WITNESSES_45_48: Dict[int, List[int]] = {
    45: [3, 4, 5, 8, 9, 13, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 44],
    46: [3, 4, 5, 8, 9, 13, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 44, 46],
    47: [3, 4, 5, 8, 9, 13, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 44, 46, 47],
    48: [3, 4, 5, 8, 9, 13, 15, 17, 18, 19, 21, 22, 23, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48],
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"Verification failure: {msg}")


def is_padic_inactive_simple(n: int, N: int) -> bool:
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            q = 1
            while x % p == 0:
                x //= p
                q *= p
            if q * p > N:
                M = N // q
                if M == 1 or (M == 2 and p >= 5):
                    return True
        p += 1
    if x > 1:
        p = x
        if p * p > N:
            M = N // p
            if M == 1 or (M == 2 and p >= 5):
                return True
    return False


@functools.lru_cache(maxsize=8)
def _enumerate_relations_core(N: int, max_sz: int) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[Tuple[int, int], ...]]:
    active = [i for i in range(1, N + 1) if not is_padic_inactive_simple(i, N)]
    L = 1
    for v in active:
        L = (L * v) // math.gcd(L, v)

    all_rels: List[Tuple[int, int]] = []
    m_act = len(active)
    for ai in range(m_act):
        a = active[ai]
        cand = active[ai + 1 :]
        if len(cand) < 2:
            continue
        wt = [L // b for b in cand]
        cbits = [1 << (b - 1) for b in cand]
        m = len(cand)
        suf_sum = [0] * (m + 1)
        suf_gcd = [0] * (m + 1)
        for i in range(m - 1, -1, -1):
            suf_sum[i] = suf_sum[i + 1] + wt[i]
            suf_gcd[i] = math.gcd(suf_gcd[i + 1], wt[i])
        wt_map = {w: (i, cbits[i]) for i, w in enumerate(wt)}

        w_last = wt[m - 1]
        min2 = wt[m - 1] + wt[m - 2]

        def dfs(idx: int, rem: int, mask: int, cnt: int) -> None:
            slots = max_sz - (cnt + 1)
            if slots <= 0 or idx >= m or rem > suf_sum[idx] or rem % suf_gcd[idx] != 0:
                return
            end_slot = idx + slots if idx + slots < m else m
            if rem > suf_sum[idx] - suf_sum[end_slot]:
                return
            if cnt >= 1 and rem in wt_map:
                wi, wb = wt_map[rem]
                if wi >= idx:
                    all_rels.append((cnt + 2, mask | wb))
            if slots == 1 or idx >= m - 1 or rem < min2:
                return
            max_wj = rem - w_last
            lo, hi = idx, m - 2
            if wt[lo] > max_wj:
                while lo < hi:
                    mid = (lo + hi) >> 1
                    if wt[mid] > max_wj:
                        lo = mid + 1
                    else:
                        hi = mid
                if wt[lo] > max_wj:
                    return
            for j in range(lo, m - 1):
                if rem > suf_sum[j] or rem % suf_gcd[j] != 0:
                    break
                dfs(j + 1, rem - wt[j], mask | cbits[j], cnt + 1)

        dfs(0, L // a, 1 << (a - 1), 0)

    inv_wt = [0] + [L // i if L % i == 0 else 0 for i in range(1, N + 1)]
    for sz, mask in all_rels:
        require(mask.bit_count() == sz and sz >= 3, "invalid relation size")
        lsb = mask & -mask
        a_val = lsb.bit_length()
        rem_m = mask ^ lsb
        acc = 0
        while rem_m:
            b_lsb = rem_m & -rem_m
            acc += inv_wt[b_lsb.bit_length()]
            rem_m ^= b_lsb
        require(acc == inv_wt[a_val], f"L-scaled sum mismatch on mask={mask}")

    all_rels.sort()
    min_masks: List[int] = []
    min_dist: Dict[int, int] = {}
    for sz, mask in all_rels:
        if any((mm & mask) == mm for mm in min_masks):
            continue
        min_masks.append(mask)
        min_dist[sz] = min_dist.get(sz, 0) + 1

    return (
        tuple(m for _, m in all_rels),
        tuple(min_masks),
        tuple(sorted(min_dist.items())),
    )


def enumerate_relations_exact(N: int, max_sz: int = 64) -> Tuple[List[int], List[int], Dict[int, int]]:
    if max_sz >= 48 and N <= 48:
        all48, min48, _ = _enumerate_relations_core(48, 64)
        cap = 1 << N
        all_n = [m for m in all48 if m < cap]
        min_n = [m for m in min48 if m < cap]
        dist_n: Dict[int, int] = {}
        for m in min_n:
            c = m.bit_count()
            dist_n[c] = dist_n.get(c, 0) + 1
        return all_n, min_n, dist_n
    all_t, min_t, dist_t = _enumerate_relations_core(N, max_sz)
    return list(all_t), list(min_t), dict(dist_t)


def is_set_unit_fraction_free_exact(S: List[int]) -> bool:
    cur = sorted(set(S))
    require(len(cur) == len(S) and all(v >= 1 for v in cur), "S must consist of distinct positive integers")
    while True:
        changed = False
        keep: List[int] = []
        for x in cur:
            dead = False
            t = x
            p = 2
            pf: List[Tuple[int, int]] = []
            while p * p <= t:
                if t % p == 0:
                    q = 1
                    while t % p == 0:
                        t //= p
                        q *= p
                    pf.append((p, q))
                p += 1
            if t > 1:
                pf.append((t, t))
            for pr, q in pf:
                mults = [y for y in cur if y % q == 0]
                if any((y // q) % pr == 0 for y in mults):
                    continue
                if len(mults) == 1:
                    dead = True
                    break
                if len(mults) == 2 and pr >= 5:
                    m1, m2 = mults[0] // q, mults[1] // q
                    if (m1 + m2) % pr != 0 and (m1 - m2) % pr != 0:
                        dead = True
                        break
            if dead:
                changed = True
            else:
                keep.append(x)
        cur = keep
        if not changed:
            break

    n = len(cur)
    if n < 3:
        return True
    L = 1
    for v in cur:
        L = (L * v) // math.gcd(L, v)
    wt = [L // v for v in cur]
    for ai in range(n):
        target = wt[ai]
        rem_w = wt[ai + 1 :]
        m = len(rem_w)
        if m < 2 or sum(rem_w) < target:
            continue
        h1 = m // 2
        h2 = m - h1
        left: Dict[int, int] = {0: 0}
        for b in range(h1):
            w = rem_w[b]
            updates: List[Tuple[int, int]] = []
            for s_val, cnt in left.items():
                ns = s_val + w
                if ns <= target:
                    updates.append((ns, cnt + 1))
            for ns, ncnt in updates:
                if ns not in left or ncnt > left[ns]:
                    left[ns] = ncnt
        right: Dict[int, int] = {0: 0}
        for b in range(h2):
            w = rem_w[h1 + b]
            updates = []
            for s_val, cnt in right.items():
                ns = s_val + w
                if ns <= target:
                    updates.append((ns, cnt + 1))
            for ns, ncnt in updates:
                if ns not in right or ncnt > right[ns]:
                    right[ns] = ncnt
        for rs, rcnt in right.items():
            need = target - rs
            if need in left and left[need] + rcnt >= 2:
                return False
    return True


def solve_exact_f_prefix(N_max: int) -> List[int]:
    _, min_masks, _ = enumerate_relations_exact(N_max, 64)
    edges_by_max: List[Tuple[int, int]] = [(mask.bit_length(), mask) for mask in min_masks]
    res: List[int] = []
    for N in range(1, N_max + 1):
        edges = [mask for mx, mask in edges_by_max if mx <= N]
        if not edges:
            res.append(N)
            continue
        edges.sort(key=lambda m: m.bit_count())
        best_hit = N

        def hit_bnb(rem_edges: List[int], hit_cnt: int) -> None:
            nonlocal best_hit
            if hit_cnt >= best_hit:
                return
            if not rem_edges:
                best_hit = hit_cnt
                return
            lb = 0
            used = 0
            for e in rem_edges:
                if (e & used) == 0:
                    used |= e
                    lb += 1
            if hit_cnt + lb >= best_hit:
                return
            e0 = rem_edges[0]
            verts = [v for v in range(N) if (e0 >> v) & 1]
            verts.sort(key=lambda v: sum(1 for e in rem_edges if (e >> v) & 1), reverse=True)
            excl = 0
            for v in verts:
                vb = 1 << v
                nxt = [e & ~excl for e in rem_edges if not (e & vb)]
                if all(ne != 0 for ne in nxt):
                    nxt.sort(key=lambda m: m.bit_count())
                    hit_bnb(nxt, hit_cnt + 1)
                excl |= vb

        hit_bnb(edges, 0)
        res.append(N - best_hit)
    return res


def delta_divisor_box(M: int) -> Fraction:
    x = M
    res = Fraction(1, 1)
    p = 2
    while p * p <= x:
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            res *= Fraction(p ** (e + 1) - p ** e, p ** (e + 1) - 1)
        p += 1
    if x > 1:
        res *= Fraction(x ** 2 - x, x ** 2 - 1)
    return res


def solve_divisor_box_exact(M: int, max_j: int = -1) -> Dict[str, object]:
    divs = [d for d in range(1, M + 1) if M % d == 0]
    delta = delta_divisor_box(M)
    require(delta * sum(Fraction(1, d) for d in divs) == Fraction(1, 1), f"delta identity failed for M={M}")
    K = len(divs)
    if max_j < 0 or max_j > K:
        max_j = K

    mask_cap = (1 << (M + 1)) - 1
    prefix_ub = [0] * (max_j + 1)
    alphas: List[int] = []
    inc_divs: List[int] = []
    jump_divs: List[int] = []

    for j in range(1, max_j + 1):
        sub_wts = [M // divs[i] for i in range(j - 1, -1, -1)]
        best_alpha = 0 if j == 1 else alphas[-1]

        def bnb(idx: int, cur_sz: int, can1: int, can2: int) -> None:
            nonlocal best_alpha
            if cur_sz > best_alpha:
                best_alpha = cur_sz
            rem = j - idx
            if rem <= 0 or cur_sz + rem <= best_alpha:
                return
            if rem < j and cur_sz + prefix_ub[rem] <= best_alpha:
                return
            w = sub_wts[idx]
            if not ((can2 >> w) & 1):
                sh = (can1 << w) & mask_cap
                bnb(idx + 1, cur_sz + 1, can1 | sh | (1 << w), can2 | sh)
            rem2 = rem - 1
            if cur_sz + rem2 > best_alpha and not (rem2 < j and cur_sz + prefix_ub[rem2] <= best_alpha):
                bnb(idx + 1, cur_sz, can1, can2)

        bnb(0, 0, 0, 0)
        if j == 1 or best_alpha > alphas[-1]:
            inc_divs.append(divs[j - 1])
        else:
            jump_divs.append(divs[j - 1])
        alphas.append(best_alpha)
        prefix_ub[j] = best_alpha

    ub = Fraction(1, 1) - delta * sum(Fraction(1, d) for d in jump_divs)
    if max_j == K:
        require(ub == delta * sum(Fraction(1, d) for d in inc_divs), "full box UB identity mismatch")
    return {
        "M": M,
        "J": max_j,
        "delta": delta,
        "alpha_last": alphas[-1],
        "alphas": alphas,
        "inc_divs": inc_divs,
        "jump_divs": jump_divs,
        "UB": ub,
    }


def compute_m4_constants_exact() -> Dict[str, object]:
    all_masks, min_masks, _ = enumerate_relations_exact(42, 64)
    require(len(all_masks) == 3820 and len(min_masks) == 259, f"42 counts mismatch: {len(all_masks)}, {len(min_masks)}")

    all_with_max = [(m.bit_length(), m) for m in all_masks]
    min_with_max = [(m.bit_length(), m) for m in min_masks]

    Lk_sizes: List[int] = []
    Ik_low_sizes: List[int] = []
    C_42 = Fraction(0, 1)
    C_inact_42 = Fraction(0, 1)

    for k in range(2, 43):
        active_mask = 0
        for mx, m in all_with_max:
            if mx <= k:
                active_mask |= m
        half = k // 2
        ik_cnt = sum(1 for v in range(1, half + 1) if not ((active_mask >> (v - 1)) & 1))
        Ik_low_sizes.append(ik_cnt)
        C_inact_42 += Fraction(ik_cnt, k * (k + 1))

        top_mask = 0
        for v in range(half + 1, k + 1):
            top_mask |= 1 << (v - 1)
        low_edges: List[int] = []
        for mx, m in min_with_max:
            if mx <= k:
                rem = m & ~top_mask
                require(rem != 0, "top half cannot contain a relation")
                low_edges.append(rem)
        low_edges.sort(key=lambda m: m.bit_count())
        red_min: List[int] = []
        for e in low_edges:
            if not any((rm & e) == rm for rm in red_min):
                red_min.append(e)
        best_hit = half

        def hit_low(rem_e: List[int], hcnt: int) -> None:
            nonlocal best_hit
            if hcnt >= best_hit:
                return
            if not rem_e:
                best_hit = hcnt
                return
            e0 = rem_e[0]
            if (e0 & (e0 - 1)) == 0:
                nxt = [e for e in rem_e if not (e & e0)]
                hit_low(nxt, hcnt + 1)
                return
            verts = [v for v in range(half) if (e0 >> v) & 1]
            excl = 0
            for v in verts:
                vb = 1 << v
                nxt = [e & ~excl for e in rem_e if not (e & vb)]
                if all(ne != 0 for ne in nxt):
                    nxt.sort(key=lambda m: m.bit_count())
                    hit_low(nxt, hcnt + 1)
                excl |= vb

        hit_low(red_min, 0)
        lk = half - best_hit
        Lk_sizes.append(lk)
        C_42 += Fraction(lk, k * (k + 1))

    return {
        "all_42": len(all_masks),
        "min_42": len(min_masks),
        "Lk_sizes": Lk_sizes,
        "Ik_low_sizes": Ik_low_sizes,
        "C_42": C_42,
        "C_inact_42": C_inact_42,
    }


def verify_m3_179_240_and_marginals() -> Dict[str, object]:
    jh_sum = Fraction(2, 3) / (1 - Fraction(1, 9))
    require(jh_sum == Fraction(3, 4), "J_h sum must be 3/4")
    require(Fraction(1, 6) == Fraction(1, 10) + Fraction(1, 15), "1/6 = 1/10 + 1/15")
    loss = (Fraction(1, 15) - Fraction(1, 18)) / 3 / (1 - Fraction(1, 9))
    require(loss == Fraction(1, 240), "total loss must be 1/240")
    bound = jh_sum - loss
    require(bound == Fraction(179, 240), "bound must be 179/240")

    gp_generic = {}
    for p in [2, 3, 5, 7, 11]:
        cnt = sum(
            1
            for m1 in range(1, p)
            for m2 in range(1, p)
            for m3 in range(1, p)
            if (m1 + m2 + m3) % p != 0
        )
        gp = Fraction(cnt, p ** 3)
        gp_generic[p] = (gp, p ** 2 * (gp - (1 - Fraction(4, p))))

    off_diag = {}
    for H in [20, 40, 80, 200]:
        lim = H // 5
        s = sum(2.0 ** (3 * (K - Kp)) for K in range(H + 1) for Kp in range(H + 1) if abs(K - Kp) <= lim)
        off_diag[H] = s / (H * H)

    return {
        "bound": str(bound),
        "gp_generic": {p: (str(v[0]), str(v[1])) for p, v in gp_generic.items()},
        "off_diag": off_diag,
    }


def verify_minmax_witnesses_45_48() -> Dict[int, int]:
    out: Dict[int, int] = {}
    for N, wit in MIN_MAXIMAL_WITNESSES_45_48.items():
        require(len(wit) == EXACT_I_1_48[N - 1], f"size mismatch at N={N}")
        require(all(1 <= v <= N for v in wit) and len(set(wit)) == len(wit), f"range mismatch at N={N}")
        require(is_set_unit_fraction_free_exact(wit), f"witness at N={N} is NOT unit-fraction-free!")
        wit_set = set(wit)
        for cand in range(1, N + 1):
            if cand not in wit_set:
                require(
                    not is_set_unit_fraction_free_exact(sorted(wit + [cand])),
                    f"witness at N={N} is NOT inclusion-maximal (can add {cand})!",
                )
        out[N] = len(wit)
    return out


def run_full_audit(include_2520: bool = False) -> Dict[str, object]:
    f_1_36 = solve_exact_f_prefix(36)
    require(f_1_36 == OEIS_A390394_1_63[:36], f"f(1..36) mismatch: {f_1_36}")

    all48, min48, dist48 = enumerate_relations_exact(48, 64)
    require(len(all48) == 12427 and len(min48) == 471, f"N=48 mismatch: {len(all48)}, {len(min48)}")
    require(dist48 == MIN_DIST_N48_EXACT, f"N=48 min dist mismatch: {dist48}")

    all60_9, min60_9, dist60_9 = enumerate_relations_exact(60, 9)
    require(len(all60_9) == 5177 and len(min60_9) == 1031, f"N=60 sz<=9 mismatch: {len(all60_9)}, {len(min60_9)}")
    require(
        dist60_9 == {3: 31, 4: 68, 5: 109, 6: 154, 7: 187, 8: 230, 9: 252},
        f"N=60 dist mismatch: {dist60_9}",
    )

    m4_res = compute_m4_constants_exact()
    require(m4_res["C_42"] == Fraction(63609165, 63556064), f"C_42 mismatch: {m4_res['C_42']}")
    require(m4_res["C_inact_42"] == Fraction(1362368127, 2224462240), f"C_inact_42 mismatch: {m4_res['C_inact_42']}")
    require(
        Fraction(1, 15) == Fraction(1, 30) + Fraction(1, 50) + Fraction(1, 75),
        "75 active witness failed",
    )

    db12 = solve_divisor_box_exact(12)
    db60 = solve_divisor_box_exact(60)
    db720 = solve_divisor_box_exact(720)
    db1680 = solve_divisor_box_exact(1680)
    require(db12["UB"] == Fraction(25, 28), f"M=12 UB mismatch: {db12['UB']}")
    require(db60["UB"] == Fraction(145, 168), f"M=60 UB mismatch: {db60['UB']}")
    require(db720["UB"] == Fraction(667, 806), f"M=720 UB mismatch: {db720['UB']}")
    require(db1680["UB"] == Fraction(4865, 5952), f"M=1680 UB mismatch: {db1680['UB']}")
    divbox_ub = {
        "12": str(db12["UB"]),
        "60": str(db60["UB"]),
        "720": str(db720["UB"]),
        "1680": str(db1680["UB"]),
    }
    if include_2520:
        db2520 = solve_divisor_box_exact(2520)
        require(db2520["UB"] == Fraction(839, 1040), f"M=2520 UB mismatch: {db2520['UB']}")
        divbox_ub["2520"] = str(db2520["UB"])

    m12_min_edges = [[2, 3, 6], [3, 4, 12], [4, 6, 12]]
    y_cov = {1: Fraction(0), 2: Fraction(0), 3: Fraction(1, 2), 4: Fraction(0), 6: Fraction(1, 2), 12: Fraction(1, 2)}
    w_mat = [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)]
    for e in m12_min_edges:
        require(sum(y_cov[v] for v in e) >= Fraction(1, 1), "primal cover failed")
    for v in [1, 2, 3, 4, 6, 12]:
        require(sum(w_mat[i] for i, e in enumerate(m12_min_edges) if v in e) <= Fraction(1, 1), "dual matching failed")
    require(sum(y_cov.values()) == sum(w_mat) == Fraction(3, 2), "LP strong duality 3/2 failed")

    m3_res = verify_m3_179_240_and_marginals()
    mm_res = verify_minmax_witnesses_45_48()

    return {
        "f_1_36_ok": True,
        "n48_exact": {"total": len(all48), "min": len(min48), "min_dist": dist48},
        "n60_sz9": {"total": len(all60_9), "min": len(min60_9), "dist": dist60_9},
        "m4_all42": m4_res["all_42"],
        "m4_min42": m4_res["min_42"],
        "C_42": str(m4_res["C_42"]),
        "C_inact_42": str(m4_res["C_inact_42"]),
        "divbox_UB": divbox_ub,
        "m3_bound": m3_res["bound"],
        "i_45_48_verified": mm_res,
    }


if __name__ == "__main__":
    summary = run_full_audit(include_2520=True)
    print(json.dumps(summary, indent=2, sort_keys=True))
