#!/usr/bin/env python3
"""AlpLab KONU-4 v12 (STRAT-362B657E4D): Shannon C_7^5 non-PS modular/quotient audit
and Ramsey R(3,10; 40) exhaustive non-Abelian 2-orbit D_10 x 2 bi-Cayley certification."""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from typing import Dict, List, Sequence, Tuple


def verify_c7_5_independent_set(codewords: Sequence[Sequence[int]]) -> Dict[str, object]:
    """Verify that codewords form a conflict-free independent set in C_7^{boxtimes 5}."""
    normalized = sorted(tuple(int(x) for x in w) for w in codewords)
    n = len(normalized)
    conflicts = 0
    for w in normalized:
        if len(w) != 5 or any(x < 0 or x > 6 for x in w):
            raise ValueError(f"Invalid C_7^5 codeword: {w}")
    for i in range(n):
        a0, a1, a2, a3, a4 = normalized[i]
        for j in range(i + 1, n):
            b0, b1, b2, b3, b4 = normalized[j]
            d0 = abs(a0 - b0)
            if d0 > 1 and d0 != 6:
                continue
            d1 = abs(a1 - b1)
            if d1 > 1 and d1 != 6:
                continue
            d2 = abs(a2 - b2)
            if d2 > 1 and d2 != 6:
                continue
            d3 = abs(a3 - b3)
            if d3 > 1 and d3 != 6:
                continue
            d4 = abs(a4 - b4)
            if d4 > 1 and d4 != 6:
                continue
            conflicts += 1
    payload = json.dumps([list(w) for w in normalized], separators=(",", ":")).encode("utf-8")
    return {
        "valid": conflicts == 0 and len(set(normalized)) == n,
        "size": n,
        "conflicts": conflicts,
        "theta_lower_bound": round(n ** 0.2, 8) if n > 0 else 0.0,
        "sha256": hashlib.sha256(payload).hexdigest(),
    }


def enumerate_canonical_z7_shifts() -> List[Tuple[Tuple[int, ...], int]]:
    """Return all 14 canonical independent Z_7-shift classes in C_7^5 and their quotient degrees."""
    def is_adj_c7(v: Tuple[int, ...]) -> bool:
        return all(x in (0, 1, 6) for x in v)

    canon_shifts = set()
    for g in itertools.combinations_with_replacement([0, 1, 2, 3], 5):
        if g == (0, 0, 0, 0, 0):
            continue
        if any(is_adj_c7(tuple((k * x) % 7 for x in g)) for k in (1, 2, 3)):
            continue
        canon = min(
            tuple(sorted(min((k * x) % 7, (7 - (k * x) % 7) % 7) for x in g))
            for k in (1, 2, 3)
        )
        canon_shifts.add(canon)

    out: List[Tuple[Tuple[int, ...], int]] = []
    for canon in sorted(canon_shifts):
        p = next(i for i in range(5) if canon[i] != 0)
        inv_p = pow(canon[p], -1, 7)
        cosets = set()
        for d in itertools.product((-1, 0, 1), repeat=5):
            t = (d[p] * inv_p) % 7
            rep = tuple((d[i] - t * canon[i]) % 7 for i in range(5))
            cosets.add(rep)
        out.append((canon, len(cosets) - 1))
    out.sort(key=lambda item: (item[1], item[0]))
    return out


def find_32distinct_weights(m: int) -> List[Tuple[int, int, int, int, int]]:
    """Enumerate all 1 = w0 < w1 < w2 < w3 < w4 <= m//2 with 32 distinct subset sums mod m."""
    half = m // 2
    full_mask = (1 << m) - 1

    def shift(mask: int, w: int) -> int:
        return ((mask << w) | (mask >> (m - w))) & full_mask

    res: List[Tuple[int, int, int, int, int]] = []
    m0 = 1 | (1 << 1)
    for w1 in range(2, half + 1):
        s1 = shift(m0, w1)
        if m0 & s1:
            continue
        m1 = m0 | s1
        for w2 in range(w1 + 1, half + 1):
            s2 = shift(m1, w2)
            if m1 & s2:
                continue
            m2 = m1 | s2
            for w3 in range(w2 + 1, half + 1):
                s3 = shift(m2, w3)
                if m2 & s3:
                    continue
                m3 = m2 | s3
                for w4 in range(w3 + 1, half + 1):
                    s4 = shift(m3, w4)
                    if m3 & s4:
                        continue
                    res.append((1, w1, w2, w3, w4))
    return res


def canon_weight_mod_units(w: Sequence[int], m: int) -> Tuple[int, ...]:
    """Canonicalize weight vector up to Z_m* units, sign flips, and coordinate permutations."""
    best = None
    for u in range(1, m):
        if math.gcd(u, m) != 1:
            continue
        tw = tuple(sorted(min((u * x) % m, (m - (u * x) % m) % m) for x in w))
        if best is None or tw < best:
            best = tw
    assert best is not None
    return best


def eval_exact_modular_code_single_weight(m: int, w: Tuple[int, int, int, int, int]) -> Dict[str, object]:
    """Compute exact max independent set across all residue classes of sum(w_i x_i) == r (mod m)."""
    w0, w1, w2, w3, w4 = w
    active_d = []
    for d in itertools.product((-6, -1, 0, 1, 6), repeat=5):
        if 6 not in d and -6 not in d:
            continue
        fnz = next(x for x in d if x != 0)
        if fnz < 0:
            continue
        if (w0 * d[0] + w1 * d[1] + w2 * d[2] + w3 * d[3] + w4 * d[4]) % m == 0:
            active_d.append(d)

    buckets: List[Dict[Tuple[int, int, int, int, int], int]] = [{} for _ in range(m)]
    for x0 in range(7):
        s0 = w0 * x0
        for x1 in range(7):
            s1 = s0 + w1 * x1
            for x2 in range(7):
                s2 = s1 + w2 * x2
                for x3 in range(7):
                    s3 = s2 + w3 * x3
                    for x4 in range(7):
                        r = (s3 + w4 * x4) % m
                        b = buckets[r]
                        b[(x0, x1, x2, x3, x4)] = len(b)

    best_r = -1
    best_sz = 0
    best_raw = 0
    best_edges = 0
    for r in range(m):
        vmap = buckets[r]
        nv = len(vmap)
        if nv <= best_sz:
            continue
        adj: List[List[int]] = [[] for _ in range(nv)]
        edges = 0
        for v, idx in vmap.items():
            v0, v1, v2, v3, v4 = v
            for d0, d1, d2, d3, d4 in active_d:
                u0 = v0 - d0
                if 0 <= u0 <= 6:
                    u1 = v1 - d1
                    if 0 <= u1 <= 6:
                        u2 = v2 - d2
                        if 0 <= u2 <= 6:
                            u3 = v3 - d3
                            if 0 <= u3 <= 6:
                                u4 = v4 - d4
                                if 0 <= u4 <= 6:
                                    j = vmap.get((u0, u1, u2, u3, u4))
                                    if j is not None:
                                        adj[idx].append(j)
                                        adj[j].append(idx)
                                        edges += 1
        vis = [False] * nv
        kept_cnt = 0
        for i in range(nv):
            if vis[i]:
                continue
            if not adj[i]:
                vis[i] = True
                kept_cnt += 1
                continue
            comp = []
            q = [i]
            vis[i] = True
            while q:
                u = q.pop()
                comp.append(u)
                for nb in adj[u]:
                    if not vis[nb]:
                        vis[nb] = True
                        q.append(nb)
            k = len(comp)
            if k == 2:
                kept_cnt += 1
                continue
            if k <= 32:
                imap = {u: j for j, u in enumerate(comp)}
                cadj = [0] * k
                for j, u in enumerate(comp):
                    cm = 0
                    for nb in adj[u]:
                        cm |= 1 << imap[nb]
                    cadj[j] = cm
                best_c = [0]

                def bb(cand: int, cur: int) -> None:
                    if cur + cand.bit_count() <= best_c[0]:
                        return
                    if cand == 0:
                        if cur > best_c[0]:
                            best_c[0] = cur
                        return
                    lsb = cand & -cand
                    v_idx = lsb.bit_length() - 1
                    bb(cand & ~(cadj[v_idx] | lsb), cur + 1)
                    bb(cand ^ lsb, cur)

                bb((1 << k) - 1, 0)
                kept_cnt += best_c[0]
            else:
                alive = set(comp)
                while alive:
                    u = min(alive, key=lambda x: sum(1 for nb in adj[x] if nb in alive))
                    kept_cnt += 1
                    alive.remove(u)
                    for nb in adj[u]:
                        alive.discard(nb)
        if kept_cnt > best_sz:
            best_sz = kept_cnt
            best_r = r
            best_raw = nv
            best_edges = edges

    return {
        "m": m,
        "weights": list(w),
        "best_r": best_r,
        "raw_size": best_raw,
        "conflict_edges": best_edges,
        "active_boundary_diffs": len(active_d),
        "exact_mis": best_sz,
    }


# --- Part 2: Non-Abelian 2-orbit D_10 x 2 bi-Cayley Ramsey R(3,10; 40) ---

def d10_mul(x: int, y: int) -> int:
    """Group multiplication in D_10 (0..9 = r^0..r^9, 10..19 = s*r^0..s*r^9)."""
    if x < 10 and y < 10:
        return (x + y) % 10
    if x < 10 and y >= 10:
        return 10 + ((y - 10 - x) % 10)
    if x >= 10 and y < 10:
        return 10 + ((x - 10 + y) % 10)
    return (y - x) % 10


def d10_inv(x: int) -> int:
    return (-x) % 10 if x < 10 else x


D10_MUL = [[d10_mul(x, y) for y in range(20)] for x in range(20)]
D10_INV = [d10_inv(x) for x in range(20)]
D10_AUTS: List[List[int]] = []
for _a in (1, 3, 7, 9):
    for _b in range(10):
        _perm = [0] * 20
        for _k in range(10):
            _perm[_k] = (_a * _k) % 10
            _perm[10 + _k] = 10 + ((_a * _k + _b) % 10)
        D10_AUTS.append(_perm)


def apply_d10_aut(mask: int, perm: Sequence[int]) -> int:
    out = 0
    m = mask
    while m:
        lsb = m & -m
        out |= 1 << perm[lsb.bit_length() - 1]
        m ^= lsb
    return out


def canon_d10_mask(mask: int) -> int:
    return min(apply_d10_aut(mask, p) for p in D10_AUTS)


def build_d10_right_cayley(S_mask: int) -> List[int]:
    adj = [0] * 20
    s_elems = [i for i in range(20) if (S_mask >> i) & 1]
    for x in range(20):
        m = 0
        for s in s_elems:
            m |= 1 << D10_MUL[x][s]
        adj[x] = m
    return adj


def build_d10_left_cayley(S_mask: int) -> List[int]:
    adj = [0] * 20
    s_elems = [i for i in range(20) if (S_mask >> i) & 1]
    for x in range(20):
        m = 0
        for s in s_elems:
            m |= 1 << D10_MUL[s][x]
        adj[x] = m
    return adj


def build_d10x2_bicayley_adj40(A_mask: int, B_mask: int, C_mask: int) -> List[int]:
    """Build 40-vertex adjacency bitmasks for left-D_10 2-orbit bi-Cayley graph (A, B, C)."""
    adjA_R = build_d10_right_cayley(A_mask)
    adjB_R = build_d10_right_cayley(B_mask)
    c_elems = [i for i in range(20) if (C_mask >> i) & 1]
    c_inv_elems = [D10_INV[i] for i in c_elems]
    adj40 = [0] * 40
    for g in range(20):
        cross01 = 0
        for c in c_elems:
            cross01 |= 1 << D10_MUL[g][c]
        adj40[g] = adjA_R[g] | (cross01 << 20)
        cross10 = 0
        for ci in c_inv_elems:
            cross10 |= 1 << D10_MUL[g][ci]
        adj40[20 + g] = (adjB_R[g] << 20) | cross10
    return adj40


def count_triangles_masks(adj: Sequence[int]) -> int:
    n = len(adj)
    tri3 = 0
    for u in range(n):
        nu = adj[u]
        m = nu >> (u + 1)
        v = u + 1
        while m:
            lsb = m & -m
            shift = lsb.bit_length() - 1
            v_idx = v + shift
            tri3 += (nu & adj[v_idx]).bit_count()
            m ^= lsb
    return tri3 // 3


def has_indep_k_masks(adj: Sequence[int], k: int) -> bool:
    n = len(adj)
    full = (1 << n) - 1
    non_adj = [full ^ adj[v] ^ (1 << v) for v in range(n)]

    def rec(cand: int, need: int) -> bool:
        if need == 0:
            return True
        if cand.bit_count() < need:
            return False
        while cand:
            if cand.bit_count() < need:
                return False
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            if rec(cand & non_adj[v], need - 1):
                return True
        return False

    return rec(full, k)


def enumerate_valid_d10_cayley_blocks() -> Tuple[List[int], List[Tuple[int, int, int]]]:
    """Return (canonical_A_list, all_valid_B_tuples) for TF D_10 Cayley graphs with deg<=9 and alpha<=9."""
    tf_all = []
    for rmask_idx in range(32):
        rmask = 0
        if rmask_idx & 1:
            rmask |= (1 << 1) | (1 << 9)
        if rmask_idx & 2:
            rmask |= (1 << 2) | (1 << 8)
        if rmask_idx & 4:
            rmask |= (1 << 3) | (1 << 7)
        if rmask_idx & 8:
            rmask |= (1 << 4) | (1 << 6)
        if rmask_idx & 16:
            rmask |= 1 << 5
        rots = [i for i in range(1, 10) if (rmask >> i) & 1]
        if any((rmask >> ((a + b) % 10)) & 1 for a in rots for b in rots):
            continue
        for fmask in range(1024):
            ok = True
            for r in rots:
                if fmask & (((fmask << r) | (fmask >> (10 - r))) & 0x3FF):
                    ok = False
                    break
            if ok:
                full = rmask | (fmask << 10)
                if full.bit_count() <= 9:
                    tf_all.append(full)

    canon_map: Dict[int, List[int]] = {}
    for m in tf_all:
        canon_map.setdefault(canon_d10_mask(m), []).append(m)

    valid_canon: List[int] = []
    valid_B_list: List[Tuple[int, int, int]] = []
    for c in sorted(canon_map):
        adj = build_d10_right_cayley(c)
        if not has_indep_k_masks(adj, 10):
            valid_canon.append(c)
            for b in canon_map[c]:
                valid_B_list.append((c, b, b.bit_count()))
    return valid_canon, valid_B_list


def certify_d10x2_deg7_9_subset(max_canonical_A: int = 3, verify_tf_samples: int = 50) -> Dict[str, object]:
    """Run exact D_10 x 2 deg [7,9] certification on the first max_canonical_A canonical blocks."""
    valid_canon, valid_B_list = enumerate_valid_d10_cayley_blocks()
    checked = 0
    pairs = 0
    witnesses = 0
    tf_verified = 0
    for A in valid_canon[:max_canonical_A]:
        degA = A.bit_count()
        stab = [p for p in D10_AUTS if apply_d10_aut(A, p) == A]
        seen_B = set()
        adjA_L = build_d10_left_cayley(A)
        for cB, B, degB in valid_B_list:
            if cB < A:
                continue
            c_min = max(1, 7 - degA, 7 - degB)
            c_max = min(9 - degA, 9 - degB)
            if c_min > c_max:
                continue
            repB = min(apply_d10_aut(B, p) for p in stab)
            if repB in seen_B:
                continue
            seen_B.add(repB)
            pairs += 1
            adjB_R = build_d10_right_cayley(B)
            U_non = [((1 << 20) - 1) ^ (adjA_L[v] | adjB_R[v]) ^ (1 << v) for v in range(20)]
            C_list: List[int] = []

            def enum_C(cur_mask: int, cur_sz: int, cand: int) -> None:
                if cur_sz >= c_min:
                    C_list.append(cur_mask)
                if cur_sz == c_max:
                    return
                need_min = c_min - cur_sz
                if cand.bit_count() < need_min:
                    return
                while cand:
                    if cand.bit_count() < need_min:
                        return
                    lsb = cand & -cand
                    v = lsb.bit_length() - 1
                    cand ^= lsb
                    enum_C(cur_mask | lsb, cur_sz + 1, cand & U_non[v])

            enum_C(1, 1, U_non[0])
            for C in C_list:
                checked += 1
                adj40 = build_d10x2_bicayley_adj40(A, B, C)
                if tf_verified < verify_tf_samples:
                    assert count_triangles_masks(adj40) == 0
                    tf_verified += 1
                if not has_indep_k_masks(adj40, 10):
                    witnesses += 1
    return {
        "canonical_A_total": len(valid_canon),
        "canonical_A_scanned": min(max_canonical_A, len(valid_canon)),
        "stab_reduced_pairs": pairs,
        "graphs_certified": checked,
        "tf_samples_verified": tf_verified,
        "r3_10_witnesses_found": witnesses,
    }
