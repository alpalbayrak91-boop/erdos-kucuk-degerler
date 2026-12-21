# SPDX-License-Identifier: MIT
"""Erdos Problem #572 (IS-ERDOS-OEIS-04-N10-SIMETRI / KONU-10-DISIPLINLERARASI-BILIM).

Dual-engine zero-dependency exact solver and interdisciplinary Kirchhoff-Kemeny-Fiedler
phase-transition analyzer for even-cycle Turan numbers ex(n; C_{2k}) and exact extremal
isomorphism-class multiplicities N(n; C_{2k}):

  1. Engine A (Twin-Quotient Minimum-Degree Ceiling-Chain + 5-Bit Nibble-Exact WL Canonicalizer):
     - Certifies ex(1..17; C_6) = A402872(1..17) = [0,1,3,6,10,11,13,16,20,21,23,26,30,31,33,37,40]
       and OEIS-absent multiplicity sequence N(1..17; C_6) = [1,1,1,1,1,1,1,1,1,3,3,3,2,7,11,1,4].
     - Certifies Erdos #572 smallest open case k = 4 (C_8):
       OEIS-absent ex(1..19; C_8) = [0,1,3,6,10,15,21,22,24,27,31,36,42,43,45,48,52,57,63]
       and N(1..19; C_8) = [1,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,3,2] (--full-n19; default fast mode
       certifies n=1..16 for C_6 and n=1..15 for C_8 in ~5 seconds).
  2. Engine B (Zero-Shared-Code Erdos-Gallai Degree-Ordered Symmetry-Breaking Backtracker +
     Brute-Force L-Cycle Subset/DFS Oracle):
     - Independently verifies ex(1..11; C_6) = [0,1,3,6,10,11,13,16,20,21,23] and
       ex(1..9; C_8) = [0,1,3,6,10,15,21,22,24] (plus n=10 -> 27 with --engine-b-n10).
  3. Universal (k+1)-Lobe 2-Connected Chorded-Ring Construction R_{k,r} & Exact Rational
     Faddeev-LeVerrier Kirchhoff-Kemeny Phase-Inversion Verifier (stdlib fractions.Fraction):
     - Verifies Delta(k, r) = E(R_{k,r}) - E_tree(n(k,r)) = r - k - 1 and C_{2k}-freedom of R_{k,r}.
     - Verifies exact rational Kirchhoff total effective resistance R_tot(G) and Kemeny random-walk
       constant K(G) across n = 10 (3 extremal classes), n = 15 (33-edge tie phase transition),
       and n = 16 (unique 37-edge 2-connected ring R_3 vs 36-edge K_5^3 * K_4 block tree).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import sys
import time

A402872_EX_C6_N1_17 = (0, 1, 3, 6, 10, 11, 13, 16, 20, 21, 23, 26, 30, 31, 33, 37, 40)
EXPECTED_NG_C6_N1_17 = (1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 2, 7, 11, 1, 4)
EXPECTED_EX_C8_N1_19 = (0, 1, 3, 6, 10, 15, 21, 22, 24, 27, 31, 36, 42, 43, 45, 48, 52, 57, 63)
EXPECTED_NG_C8_N1_19 = (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 2)

_SHIFT5 = tuple(1 << (5 * c) for c in range(25))


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


# ============================================================================
# ENGINE A: Twin-Quotient Minimum-Degree Ceiling-Chain + Nibble-WL Canonicalizer
# ============================================================================

def canonical_bits_engine_a(n: int, adj: tuple[int, ...]) -> int:
    """Exact Weisfeiler-Leman + individualization/refinement canonical adjacency integer."""
    nbrs: list[tuple[int, ...]] = []
    closed_adj = [adj[i] | (1 << i) for i in range(n)]
    for i in range(n):
        nb: list[int] = []
        m = adj[i]
        while m:
            lsb = m & -m
            nb.append(lsb.bit_length() - 1)
            m ^= lsb
        nbrs.append(tuple(nb))

    shift_top = 5 * n

    def refine(c: list[int]) -> list[int]:
        while True:
            sigs = [
                (c[i] << shift_top) | sum(_SHIFT5[c[j]] for j in nbrs[i])
                for i in range(n)
            ]
            uniq = sorted(set(sigs))
            mp = {s: idx for idx, s in enumerate(uniq)}
            nc2 = [mp[s] for s in sigs]
            if len(uniq) == n or nc2 == c:
                return nc2
            c = nc2

    col = refine([0] * n)
    best = -1

    def search(c: list[int]) -> None:
        nonlocal best
        max_c = max(c)
        if max_c == n - 1:
            perm = [0] * n
            for v, cv in enumerate(c):
                perm[cv] = v
            bits = 0
            for i in range(n):
                ai = adj[perm[i]]
                for j in range(i + 1, n):
                    bits = (bits << 1) | ((ai >> perm[j]) & 1)
            if bits > best:
                best = bits
            return
        cnt = [0] * (max_c + 1)
        for cv in c:
            cnt[cv] += 1
        target_c = -1
        best_sz = 100
        for cc, sz in enumerate(cnt):
            if 2 <= sz < best_sz:
                best_sz = sz
                target_c = cc
        seen_open: set[int] = set()
        seen_closed: set[int] = set()
        for v in range(n):
            if c[v] == target_c:
                oa = adj[v]
                ca = closed_adj[v]
                if oa in seen_open or ca in seen_closed:
                    continue
                seen_open.add(oa)
                seen_closed.add(ca)
                c2 = [
                    (cv + 1 if cv > target_c else (target_c + 1 if (cv == target_c and u != v) else cv))
                    for u, cv in enumerate(c)
                ]
                search(refine(c2))

    search(col)
    return best


def compute_conflict_4path(n: int, adj: tuple[int, ...]) -> list[int]:
    """Meet-in-the-middle 4-edge simple path conflict bitmask for C_6 extension."""
    conf = [0] * n
    if n < 5:
        return conf
    for m in range(n):
        nm = adj[m]
        if nm.bit_count() < 2:
            continue
        m_bit = 1 << m
        nbrs: list[int] = []
        tmp = nm
        while tmp:
            lsb = tmp & -tmp
            nbrs.append(lsb.bit_length() - 1)
            tmp ^= lsb
        k = len(nbrs)
        for i in range(k):
            x = nbrs[i]
            ax_base = adj[x] & ~m_bit
            if not ax_base:
                continue
            x_bit = 1 << x
            for j in range(i + 1, k):
                y = nbrs[j]
                a_mask = ax_base & ~(1 << y)
                if not a_mask:
                    continue
                b_mask = adj[y] & ~(m_bit | x_bit)
                if not b_mask:
                    continue
                ta = a_mask
                while ta:
                    lsb = ta & -ta
                    conf[lsb.bit_length() - 1] |= b_mask & ~lsb
                    ta ^= lsb
                tb = b_mask
                while tb:
                    lsb = tb & -tb
                    conf[lsb.bit_length() - 1] |= a_mask & ~lsb
                    tb ^= lsb
    return conf


def compute_conflict_6path(n: int, adj: tuple[int, ...]) -> list[int]:
    """Meet-in-the-middle 6-edge simple path conflict bitmask for C_8 extension."""
    conf = [0] * n
    if n < 7:
        return conf
    for m in range(n):
        nm = adj[m]
        if nm.bit_count() < 2:
            continue
        m_bit = 1 << m
        masks: list[list[int]] = [[] for _ in range(n)]
        t1 = nm
        while t1:
            b1 = t1 & -t1
            u1 = b1.bit_length() - 1
            t1 ^= b1
            t2 = adj[u1] & ~m_bit
            while t2:
                b2 = t2 & -t2
                u2 = b2.bit_length() - 1
                t2 ^= b2
                pair_m = b1 | b2
                t3 = adj[u2] & ~(m_bit | b1)
                while t3:
                    b3 = t3 & -t3
                    masks[b3.bit_length() - 1].append(pair_m)
                    t3 ^= b3
        active = [i for i in range(n) if masks[i]]
        ac = len(active)
        for i in range(ac):
            a = active[i]
            a_bit = 1 << a
            ma = masks[a]
            for j in range(i + 1, ac):
                b = active[j]
                if (conf[a] >> b) & 1:
                    continue
                forbid = a_bit | (1 << b)
                ma_f = [m1 for m1 in ma if not (m1 & forbid)]
                if not ma_f:
                    continue
                mb_f = [m2 for m2 in masks[b] if not (m2 & forbid)]
                if not mb_f:
                    continue
                ok = False
                for m1 in ma_f:
                    for m2 in mb_f:
                        if not (m1 & m2):
                            ok = True
                            break
                    if ok:
                        break
                if ok:
                    conf[a] |= (1 << b)
                    conf[b] |= a_bit
    return conf


def solve_even_cycle_engine_a(
    cycle_len: int,
    lower_bounds: tuple[int, ...],
) -> dict[str, object]:
    """Exhaustively enumerates and certifies ex(n; C_L) and N(n; C_L) for n = 1..len(lower_bounds)."""
    _check(cycle_len in (6, 8), f"Unsupported cycle_len={cycle_len}")
    t0 = time.perf_counter()
    n_max = len(lower_bounds)
    lb = [0] + list(lower_bounds)
    e_req = [0] * (n_max + 1)
    e_req[n_max] = lb[n_max]
    for n in range(n_max, 1, -1):
        e_req[n - 1] = min(lb[n - 1], ((n - 2) * e_req[n] + n - 1) // n)

    cur: list[tuple[int, tuple[int, ...]]] = [(0, (0,))]
    conf_fn = compute_conflict_4path if cycle_len == 6 else compute_conflict_6path
    ex_seq = [0]
    ng_seq = [1]
    survivor_counts = [1]
    extremal_witnesses: dict[int, list[tuple[int, ...]]] = {1: [(0,)]}

    for n in range(2, n_max + 1):
        req = e_req[n]
        next_map: dict[int, tuple[int, tuple[int, ...]]] = {}
        new_bit = 1 << (n - 1)
        full_prev = new_bit - 1
        for hm, hadj in cur:
            d_min = max(0, req - hm)
            d_max = 1 if n == 2 else min(n - 1, (2 * hm) // (n - 2))
            if d_min > d_max:
                continue
            degs = [x.bit_count() for x in hadj]
            valid_ds: list[int] = []
            for d in range(d_min, d_max + 1):
                ok = True
                fcnt = 0
                for dg in degs:
                    if dg < d - 1:
                        ok = False
                        break
                    if dg == d - 1:
                        fcnt += 1
                if ok and fcnt <= d:
                    valid_ds.append(d)
            if not valid_ds:
                continue
            conf = conf_fn(n - 1, hadj)
            parent = list(range(n - 1))

            def find(x: int) -> int:
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            open_rep: dict[int, int] = {}
            closed_rep: dict[int, int] = {}
            for u in range(n - 1):
                oa = hadj[u]
                ca = oa | (1 << u)
                if oa in open_rep:
                    parent[find(u)] = find(open_rep[oa])
                else:
                    open_rep[oa] = u
                if ca in closed_rep:
                    parent[find(u)] = find(closed_rep[ca])
                else:
                    closed_rep[ca] = u

            for d in valid_ds:
                forced = 0
                possible = True
                for u, dg in enumerate(degs):
                    if dg == d - 1:
                        if conf[u] & forced:
                            possible = False
                            break
                        forced |= (1 << u)
                if not possible:
                    continue
                fcnt = forced.bit_count()
                forced_conf = 0
                fm = forced
                while fm:
                    lsb = fm & -fm
                    forced_conf |= conf[lsb.bit_length() - 1]
                    fm ^= lsb
                avail = full_prev & ~forced & ~forced_conf
                need = d - fcnt
                if avail.bit_count() < need:
                    continue
                orbit_map: dict[int, list[int]] = {}
                tmp = avail
                while tmp:
                    lsb = tmp & -tmp
                    u = lsb.bit_length() - 1
                    tmp ^= lsb
                    r = find(u)
                    if r not in orbit_map:
                        orbit_map[r] = []
                    orbit_map[r].append(u)
                orbits = list(orbit_map.values())
                g_cnt = len(orbits)
                max_pick: list[int] = []
                prefix_masks: list[list[int]] = []
                orb_rep = [orb[0] for orb in orbits]
                for orb in orbits:
                    mp = 1 if (len(orb) >= 2 and ((conf[orb[0]] >> orb[1]) & 1)) else len(orb)
                    max_pick.append(mp)
                    pm = [0]
                    acc = 0
                    for k_i in range(mp):
                        acc |= (1 << orb[k_i])
                        pm.append(acc)
                    prefix_masks.append(pm)
                gconf = [0] * g_cnt
                for i in range(g_cnt):
                    ci = conf[orb_rep[i]]
                    for j in range(i + 1, g_cnt):
                        if (ci >> orb_rep[j]) & 1:
                            gconf[i] |= (1 << j)
                            gconf[j] |= (1 << i)
                rem_cap = [0] * (g_cnt + 1)
                for i in range(g_cnt - 1, -1, -1):
                    rem_cap[i] = rem_cap[i + 1] + max_pick[i]
                if rem_cap[0] < need:
                    continue

                def bt(g_idx: int, picked: int, used_g: int, actual_mask: int) -> None:
                    if picked == need:
                        nadj = list(hadj) + [actual_mask]
                        mm = actual_mask
                        while mm:
                            lsb = mm & -mm
                            nadj[lsb.bit_length() - 1] |= new_bit
                            mm ^= lsb
                        nadjt = tuple(nadj)
                        key = canonical_bits_engine_a(n, nadjt)
                        if key not in next_map:
                            next_map[key] = (hm + d, nadjt)
                        return
                    if g_idx == g_cnt or picked + rem_cap[g_idx] < need:
                        return
                    if picked + rem_cap[g_idx + 1] >= need:
                        bt(g_idx + 1, picked, used_g, actual_mask)
                    if not (gconf[g_idx] & used_g):
                        lim = min(max_pick[g_idx], need - picked)
                        pm = prefix_masks[g_idx]
                        ug2 = used_g | (1 << g_idx)
                        for s in range(1, lim + 1):
                            bt(g_idx + 1, picked + s, ug2, actual_mask | pm[s])

                bt(0, 0, 0, forced)

        cur = list(next_map.values())
        _check(len(cur) > 0, f"Empty survivor layer at n={n} for C_{cycle_len}")
        max_m = max(m for m, _ in cur)
        _check(max_m >= lb[n], f"Certified max_m={max_m} < threshold lb={lb[n]} at n={n}")
        ext_adjs = [adj for m, adj in cur if m == max_m]
        ex_seq.append(max_m)
        ng_seq.append(len(ext_adjs))
        survivor_counts.append(len(cur))
        extremal_witnesses[n] = ext_adjs

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "cycle_len": cycle_len,
        "n_max": n_max,
        "e_req": e_req[1:],
        "ex": tuple(ex_seq),
        "ng": tuple(ng_seq),
        "survivors": tuple(survivor_counts),
        "extremal_witnesses": extremal_witnesses,
        "elapsed_ms": round(elapsed_ms, 2),
    }


# ============================================================================
# ENGINE B: Zero-Shared-Code Erdos-Gallai Degree-Ordered Symmetry-Breaking Solver
# ============================================================================

def has_cycle_bruteforce_oracle(n: int, edges: set[tuple[int, int]], cycle_len: int) -> bool:
    """Standalone directed-orientation canonical cycle detector (zero shared code with Engine A)."""
    if n < cycle_len or len(edges) < cycle_len:
        return False
    adj: list[set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        _check(0 <= u < n and 0 <= v < n and u != v, f"Invalid edge {(u, v)}")
        adj[u].add(v)
        adj[v].add(u)

    for start in range(n - cycle_len + 1):
        if len(adj[start]) < 2:
            continue

        def dfs(curr: int, first_nbr: int, depth: int, used_mask: int) -> bool:
            if depth == cycle_len:
                return (start in adj[curr]) and (curr > first_nbr)
            for nxt in adj[curr]:
                if nxt <= start or ((used_mask >> nxt) & 1):
                    continue
                fn = nxt if depth == 1 else first_nbr
                if dfs(nxt, fn, depth + 1, used_mask | (1 << nxt)):
                    return True
            return False

        if dfs(start, -1, 1, 1 << start):
            return True
    return False


def _erdos_gallai_graphic(degs: tuple[int, ...]) -> bool:
    if sum(degs) % 2 != 0:
        return False
    n = len(degs)
    pref = 0
    for k in range(1, n + 1):
        pref += degs[k - 1]
        rhs = k * (k - 1) + sum(min(degs[i], k) for i in range(k, n))
        if pref > rhs:
            return False
    return True


def _generate_degree_sequences(n: int, edges_m: int, d_low: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def rec(idx: int, max_d: int, rem_sum: int, acc: list[int]) -> None:
        rem_v = n - idx
        if rem_v == 0:
            if rem_sum == 0:
                cand = tuple(acc)
                if _erdos_gallai_graphic(cand):
                    out.append(cand)
            return
        if rem_sum < rem_v * d_low or rem_sum > rem_v * max_d:
            return
        lo = max(d_low, rem_sum if rem_v == 1 else d_low)
        hi = min(max_d, rem_sum - (rem_v - 1) * d_low)
        for d in range(hi, lo - 1, -1):
            acc.append(d)
            rec(idx + 1, d, rem_sum - d, acc)
            acc.pop()

    rec(0, n - 1, 2 * edges_m, [])
    return out


def _realize_degseq_cycle_free(n: int, deg_target: tuple[int, ...], cycle_len: int) -> tuple[int, ...] | None:
    adj = [0] * n
    rem = list(deg_target)

    def creates_cycle(u: int, v: int) -> bool:
        def p_dfs(curr: int, steps_left: int, vis: int) -> bool:
            if steps_left == 1:
                return ((adj[curr] >> v) & 1) != 0
            m = adj[curr] & ~vis
            if steps_left == 2:
                return (m & adj[v]) != 0
            while m:
                lsb = m & -m
                w = lsb.bit_length() - 1
                m ^= lsb
                if p_dfs(w, steps_left - 1, vis | lsb):
                    return True
            return False

        return p_dfs(u, cycle_len - 1, (1 << u) | (1 << v))

    def solve_vertex(u: int) -> tuple[int, ...] | None:
        if u == n:
            return tuple(adj) if all(r == 0 for r in rem) else None
        need = rem[u]
        if need < 0 or need > n - 1 - u:
            return None
        for w in range(u + 1, n):
            if rem[w] > n - 1 - u:
                return None
        cands = [v for v in range(u + 1, n) if rem[v] > 0]
        if len(cands) < need:
            return None
        groups: list[list[int]] = []
        gmap: dict[tuple[int, int], int] = {}
        for v in cands:
            sig = (deg_target[v], adj[v])
            if sig not in gmap:
                gmap[sig] = len(groups)
                groups.append([])
            groups[gmap[sig]].append(v)
        g_cnt = len(groups)
        rem_cap = [0] * (g_cnt + 1)
        for gi in range(g_cnt - 1, -1, -1):
            rem_cap[gi] = rem_cap[gi + 1] + len(groups[gi])

        def pick_groups(gi: int, left: int, chosen: list[int]) -> tuple[int, ...] | None:
            if left == 0:
                added: list[int] = []
                ok = True
                for v in chosen:
                    if creates_cycle(u, v):
                        ok = False
                        break
                    adj[u] |= (1 << v)
                    adj[v] |= (1 << u)
                    rem[u] -= 1
                    rem[v] -= 1
                    added.append(v)
                res = solve_vertex(u + 1) if ok else None
                for v in reversed(added):
                    adj[u] ^= (1 << v)
                    adj[v] ^= (1 << u)
                    rem[u] += 1
                    rem[v] += 1
                return res
            if gi == g_cnt or rem_cap[gi] < left:
                return None
            grp = groups[gi]
            max_take = min(len(grp), left)
            min_take = max(0, left - rem_cap[gi + 1])
            for take in range(max_take, min_take - 1, -1):
                ans = pick_groups(gi + 1, left - take, chosen + grp[:take])
                if ans is not None:
                    return ans
            return None

        return pick_groups(0, need, [])

    return solve_vertex(0)


def solve_even_cycle_engine_b(cycle_len: int, n_max: int) -> tuple[int, ...]:
    """Computes ex(1..n_max; C_L) via degree-ordered symmetry breaking with zero shared code."""
    ex_vals = [0]
    for n in range(1, n_max + 1):
        if n < cycle_len:
            ex_vals.append(n * (n - 1) // 2)
            continue
        prev = ex_vals[n - 1]
        ub = (n * prev) // (n - 2)
        best_m = -1
        for m_try in range(ub, prev, -1):
            d_low = max(0, m_try - prev)
            for dseq in _generate_degree_sequences(n, m_try, d_low):
                witness = _realize_degseq_cycle_free(n, dseq, cycle_len)
                if witness is not None:
                    edges = {
                        (i, j)
                        for i in range(n)
                        for j in range(i + 1, n)
                        if (witness[i] >> j) & 1
                    }
                    _check(len(edges) == m_try, f"Engine B edge mismatch at n={n}")
                    _check(
                        not has_cycle_bruteforce_oracle(n, edges, cycle_len),
                        f"Engine B witness contains C_{cycle_len} at n={n}",
                    )
                    best_m = m_try
                    break
            if best_m != -1:
                break
        _check(best_m != -1, f"Engine B failed to locate extremal value at n={n}")
        ex_vals.append(best_m)
    return tuple(ex_vals[1:])


# ============================================================================
# PILLAR 2: Universal (k+1)-Lobe 2-Connected Chorded-Ring R_{k,r} &
# Exact Rational Kirchhoff-Kemeny Phase-Inversion Analyzer
# ============================================================================

def build_chorded_ring_r_kr(k: int, r: int) -> tuple[int, set[tuple[int, int]]]:
    """Constructs the (k+1)-lobe 2-connected C_{2k}-free chorded ring R_{k,r}."""
    _check(k >= 3 and 3 <= r <= 2 * k - 1, f"Invalid (k, r)=({k}, {r})")
    hubs = list(range(k + 1))
    nxt_v = k + 1
    edges: set[tuple[int, int]] = set()

    def add_edge(u: int, v: int) -> None:
        a, b = (u, v) if u < v else (v, u)
        edges.add((a, b))

    def add_lobe(h1: int, h2: int, internal_cnt: int, include_hub_chord: bool) -> None:
        nonlocal nxt_v
        internals = list(range(nxt_v, nxt_v + internal_cnt))
        nxt_v += internal_cnt
        for i in range(len(internals)):
            for j in range(i + 1, len(internals)):
                add_edge(internals[i], internals[j])
        for x in internals:
            add_edge(h1, x)
            add_edge(h2, x)
        if include_hub_chord:
            add_edge(h1, h2)

    add_lobe(hubs[0], hubs[1], 2 * k - 3, include_hub_chord=True)
    for idx in range(1, k):
        add_lobe(hubs[idx], hubs[idx + 1], 2 * k - 3, include_hub_chord=False)
    add_lobe(hubs[k], hubs[0], r - 2, include_hub_chord=False)
    return nxt_v, edges


def is_two_vertex_connected(n: int, edges: set[tuple[int, int]]) -> bool:
    """Checks kappa(G) >= 2 (connected with zero cut-vertices) for n >= 3."""
    if n < 3:
        return False
    adj = [0] * n
    for u, v in edges:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    for rem in range(n):
        start = 1 if rem == 0 else 0
        vis = (1 << rem) | (1 << start)
        stack = [start]
        cnt = 1
        while stack:
            u = stack.pop()
            m = adj[u] & ~vis
            while m:
                lsb = m & -m
                w = lsb.bit_length() - 1
                m ^= lsb
                vis |= lsb
                cnt += 1
                stack.append(w)
        if cnt != n - 1:
            return False
    return True


def _mat_mul_frac(a: list[list[Fraction]], b: list[list[Fraction]], n: int) -> list[list[Fraction]]:
    c = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        ai = a[i]
        ci = c[i]
        for k_idx in range(n):
            aik = ai[k_idx]
            if aik:
                bk = b[k_idx]
                for j in range(n):
                    if bk[j]:
                        ci[j] += aik * bk[j]
    return c


def _charpoly_faddeev(mat: list[list[Fraction]], n: int) -> list[Fraction]:
    coeffs = [Fraction(1)]
    b_mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for step in range(1, n + 1):
        mb = [[mat[i][j] for j in range(n)] for i in range(n)] if step == 1 else _mat_mul_frac(mat, b_mat, n)
        ck = -sum(mb[i][i] for i in range(n)) / Fraction(step)
        coeffs.append(ck)
        if step < n:
            b_mat = [
                [mb[i][j] + (ck if i == j else Fraction(0)) for j in range(n)]
                for i in range(n)
            ]
    return coeffs


def exact_kirchhoff_and_kemeny(n: int, edges: set[tuple[int, int]]) -> tuple[Fraction, Fraction]:
    """Computes exact rational (R_tot(G), K(G)) via Faddeev-LeVerrier over Fraction."""
    adj = [[0] * n for _ in range(n)]
    for u, v in edges:
        adj[u][v] = 1
        adj[v][u] = 1
    degs = [sum(adj[i]) for i in range(n)]
    _check(all(d > 0 for d in degs), "Isolated vertex in Kirchhoff/Kemeny input")
    lap = [
        [Fraction(degs[i] if i == j else -adj[i][j]) for j in range(n)]
        for i in range(n)
    ]
    cp_l = _charpoly_faddeev(lap, n)
    _check(cp_l[-1] == 0 and cp_l[-2] != 0, "Disconnected graph in Kirchhoff computation")
    r_tot = Fraction(-n) * cp_l[-3] / cp_l[-2]
    rw = [[lap[i][j] / Fraction(degs[i]) for j in range(n)] for i in range(n)]
    cp_rw = _charpoly_faddeev(rw, n)
    _check(cp_rw[-1] == 0 and cp_rw[-2] != 0, "Disconnected graph in Kemeny computation")
    kemeny = -cp_rw[-3] / cp_rw[-2]
    return r_tot, kemeny


def _clique_edge_set(verts: list[int]) -> set[tuple[int, int]]:
    out: set[tuple[int, int]] = set()
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            u, v = verts[i], verts[j]
            out.add((u, v) if u < v else (v, u))
    return out


def verify_phase_transitions_and_spectral_inversions() -> dict[str, object]:
    """Verifies universal R_{k,r} laws (k=3,4) and exact Kirchhoff-Kemeny inversions."""
    ring_checks: list[dict[str, int | bool]] = []
    for k, r in ((3, 4), (3, 5), (4, 5), (4, 6), (4, 7)):
        nv, edges = build_chorded_ring_r_kr(k, r)
        expected_nv = 2 * k * k - 2 * k + r - 1
        c2k1 = (2 * k - 1) * (2 * k - 2) // 2
        expected_edges = k * c2k1 + r * (r - 1) // 2 - k
        tree_edges = k * c2k1 + (r - 1) * (r - 2) // 2
        _check(nv == expected_nv, f"Vertex count mismatch for R_{{{k},{r}}}")
        _check(len(edges) == expected_edges, f"Edge count mismatch for R_{{{k},{r}}}")
        _check(len(edges) - tree_edges == r - k - 1, f"Delta law failed for R_{{{k},{r}}}")
        _check(is_two_vertex_connected(nv, edges), f"R_{{{k},{r}}} is not 2-connected")
        has_c2k = has_cycle_bruteforce_oracle(nv, edges, 2 * k)
        _check(not has_c2k, f"R_{{{k},{r}}} unexpectedly contained C_{2 * k}")
        ring_checks.append({
            "k": k,
            "r": r,
            "n": nv,
            "ring_edges": len(edges),
            "block_tree_edges": tree_edges,
            "delta_edges": len(edges) - tree_edges,
            "two_connected": True,
            "c2k_free": True,
        })

    g10_star = _clique_edge_set([0, 1, 2, 3, 4]) | _clique_edge_set([0, 5, 6, 7, 8]) | {(0, 9)}
    g10_chain = _clique_edge_set([0, 1, 2, 3, 4]) | _clique_edge_set([0, 5, 6, 7, 8]) | {(1, 9)}
    g10_barbell = _clique_edge_set([0, 1, 2, 3, 4]) | _clique_edge_set([5, 6, 7, 8, 9]) | {(0, 5)}

    r10_star, k10_star = exact_kirchhoff_and_kemeny(10, g10_star)
    r10_chain, k10_chain = exact_kirchhoff_and_kemeny(10, g10_chain)
    r10_barbell, k10_barbell = exact_kirchhoff_and_kemeny(10, g10_barbell)
    _check(r10_star == Fraction(33, 1) and k10_star == Fraction(751, 70), "n=10 star mismatch")
    _check(r10_chain == Fraction(173, 5) and k10_chain == Fraction(2333, 210), "n=10 chain mismatch")
    _check(r10_barbell == Fraction(49, 1) and k10_barbell == Fraction(4253, 210), "n=10 barbell mismatch")

    g15_star = (
        _clique_edge_set([0, 1, 2, 3, 4])
        | _clique_edge_set([0, 5, 6, 7, 8])
        | _clique_edge_set([0, 9, 10, 11, 12])
        | _clique_edge_set([0, 13, 14])
    )
    _, g15_ring = build_chorded_ring_r_kr(3, 4)
    r15_star, k15_star = exact_kirchhoff_and_kemeny(15, g15_star)
    r15_ring, k15_ring = exact_kirchhoff_and_kemeny(15, g15_ring)
    _check(r15_star == Fraction(78, 1) and k15_star == Fraction(1036, 55), "n=15 star mismatch")
    _check(r15_ring == Fraction(35743, 492) and k15_ring == Fraction(548363, 27060), "n=15 ring mismatch")
    _check(r15_ring < r15_star and k15_ring > k15_star, "n=15 Kirchhoff-Kemeny inversion failed")

    g16_tree = (
        _clique_edge_set([0, 1, 2, 3, 4])
        | _clique_edge_set([0, 5, 6, 7, 8])
        | _clique_edge_set([0, 9, 10, 11, 12])
        | _clique_edge_set([0, 13, 14, 15])
    )
    _, g16_ring = build_chorded_ring_r_kr(3, 5)
    r16_tree, k16_tree = exact_kirchhoff_and_kemeny(16, g16_tree)
    r16_ring, k16_ring = exact_kirchhoff_and_kemeny(16, g16_ring)
    _check(r16_tree == Fraction(429, 5) and k16_tree == Fraction(2479, 120), "n=16 tree mismatch")
    _check(r16_ring == Fraction(10486, 135) and k16_ring == Fraction(23789, 1110), "n=16 ring mismatch")
    _check(r16_ring < r16_tree and k16_ring > k16_tree, "n=16 Kirchhoff-Kemeny inversion failed")

    return {
        "ring_checks": ring_checks,
        "n10_classes": {
            "star": {"R_tot": str(r10_star), "Kemeny": str(k10_star)},
            "chain": {"R_tot": str(r10_chain), "Kemeny": str(k10_chain)},
            "barbell": {"R_tot": str(r10_barbell), "Kemeny": str(k10_barbell)},
        },
        "n15_tie_inversion": {
            "star_33e": {"R_tot": str(r15_star), "Kemeny": str(k15_star)},
            "ring_R34_33e": {"R_tot": str(r15_ring), "Kemeny": str(k15_ring)},
        },
        "n16_breakout_inversion": {
            "tree_36e": {"R_tot": str(r16_tree), "Kemeny": str(k16_tree)},
            "unique_ring_R3_37e": {"R_tot": str(r16_ring), "Kemeny": str(k16_ring)},
        },
    }


def run_suite(full_n19: bool = False, engine_b_n10: bool = False) -> dict[str, object]:
    c6_n_target = 17 if full_n19 else 16
    c8_n_target = 19 if full_n19 else 15

    res_c6_a = solve_even_cycle_engine_a(6, A402872_EX_C6_N1_17[:c6_n_target])
    _check(res_c6_a["ex"] == A402872_EX_C6_N1_17[:c6_n_target], "Engine A ex(n; C_6) mismatch")
    _check(res_c6_a["ng"] == EXPECTED_NG_C6_N1_17[:c6_n_target], "Engine A N(n; C_6) mismatch")

    res_c8_a = solve_even_cycle_engine_a(8, EXPECTED_EX_C8_N1_19[:c8_n_target])
    _check(res_c8_a["ex"] == EXPECTED_EX_C8_N1_19[:c8_n_target], "Engine A ex(n; C_8) mismatch")
    _check(res_c8_a["ng"] == EXPECTED_NG_C8_N1_19[:c8_n_target], "Engine A N(n; C_8) mismatch")

    ex_c6_b = solve_even_cycle_engine_b(6, 11)
    _check(ex_c6_b == A402872_EX_C6_N1_17[:11], "Engine B ex(1..11; C_6) mismatch")

    c8_b_max = 10 if engine_b_n10 else 9
    ex_c8_b = solve_even_cycle_engine_b(8, c8_b_max)
    _check(ex_c8_b == EXPECTED_EX_C8_N1_19[:c8_b_max], "Engine B ex(n; C_8) mismatch")

    phase_data = verify_phase_transitions_and_spectral_inversions()
    return {
        "status": "OK",
        "c6_n_max": c6_n_target,
        "ex_c6": list(res_c6_a["ex"]),
        "ng_c6": list(res_c6_a["ng"]),
        "c6_elapsed_ms": res_c6_a["elapsed_ms"],
        "c8_n_max": c8_n_target,
        "ex_c8": list(res_c8_a["ex"]),
        "ng_c8": list(res_c8_a["ng"]),
        "c8_elapsed_ms": res_c8_a["elapsed_ms"],
        "engine_b_ex_c6_n1_11": list(ex_c6_b),
        "engine_b_ex_c8": list(ex_c8_b),
        "phase_transitions": phase_data,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Erdos #572 dual-engine C_6 / C_8 solver & phase analyzer.")
    parser.add_argument("--full-n19", action="store_true", help="Extend Engine A to C_6 n<=17 and C_8 n<=19.")
    parser.add_argument("--engine-b-n10", action="store_true", help="Extend Engine B C_8 check to n=10.")
    args = parser.parse_args(argv)
    report = run_suite(full_n19=args.full_n19, engine_b_n10=args.engine_b_n10)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
