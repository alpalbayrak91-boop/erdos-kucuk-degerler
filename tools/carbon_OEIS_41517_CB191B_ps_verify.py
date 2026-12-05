#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent Carbon Blind Referee Verifier (COI=0) for Interval Transversal Matroid Sequences.

Targets (produced in OEIS-KOR-HAKEM-NEON-20240-715895 by alpeinstein2018; Carbon referee fsporkulubu9):
  1) OEIS-41517-CB191B-1: P(1..14) = number of cut-connected (straddle-complete) bases in the
     transversal matroid of all nonempty subintervals [a, d] of {1..n} (offset 1).
  2) OEIS-41517-CB191B-2: S(1..12) = number of Dulmage-Mendelsohn irreducible (proper-tight-free)
     bases in the transversal matroid of all nonempty subintervals [a, d] of {1..n} (offset 1).
"""
from __future__ import annotations

import hashlib
import itertools
import json
import pathlib
import time
from typing import Dict, List, Sequence, Tuple

CLAIMED_P_1_14: List[int] = [
    1, 2, 13, 134, 1882, 33453, 719927, 18201170,
    528814642, 17360851711, 635481217644, 25656827832808,
    1132401875694731, 54232074219086103,
]

CLAIMED_S_1_12: List[int] = [
    1, 0, 1, 9, 117, 1989, 41748, 1041384,
    30055673, 984086775, 36009042537, 1455245368738,
]


def canonical_terms_sha256(terms: Sequence[int]) -> str:
    payload = json.dumps([int(x) for x in terms], separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _kuhn_and_dm_strongly_connected(n: int, intervals: Sequence[Tuple[int, int]]) -> Tuple[bool, bool]:
    match_right = [0] * (n + 1)

    def augment(u_idx: int, visited: List[bool]) -> bool:
        a, d = intervals[u_idx]
        for pt in range(a, d + 1):
            if not visited[pt]:
                visited[pt] = True
                prev = match_right[pt]
                if prev == 0 or augment(prev - 1, visited):
                    match_right[pt] = u_idx + 1
                    return True
        return False

    for u_idx in range(n):
        visited = [False] * (n + 1)
        if not augment(u_idx, visited):
            return False, False

    if n == 1:
        return True, True

    fwd: List[List[int]] = [[] for _ in range(n + 1)]
    rev: List[List[int]] = [[] for _ in range(n + 1)]
    for v in range(1, n + 1):
        a, d = intervals[match_right[v] - 1]
        for w in range(a, d + 1):
            if w != v:
                fwd[v].append(w)
                rev[w].append(v)

    def reachable_count(adj: List[List[int]], root: int) -> int:
        seen = {root}
        stack = [root]
        while stack:
            cur = stack.pop()
            for nxt in adj[cur]:
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        return len(seen)

    dm_irreducible = (reachable_count(fwd, 1) == n) and (reachable_count(rev, 1) == n)
    return True, dm_irreducible


def layer1_bipartite_brute_force(max_n: int = 5) -> Tuple[List[int], List[int], List[int]]:
    out_b: List[int] = []
    out_p: List[int] = []
    out_s: List[int] = []
    for n in range(1, max_n + 1):
        ground = [(a, d) for a in range(1, n + 1) for d in range(a, n + 1)]
        b_cnt = p_cnt = s_cnt = 0
        for subset in itertools.combinations(ground, n):
            is_basis, is_dm = _kuhn_and_dm_strongly_connected(n, subset)
            if not is_basis:
                continue
            b_cnt += 1
            if all(any(a <= cut < d for a, d in subset) for cut in range(1, n)):
                p_cnt += 1
            if is_dm:
                s_cnt += 1
        out_b.append(b_cnt)
        out_p.append(p_cnt)
        out_s.append(s_cnt)
    return out_b, out_p, out_s


def layer2a_direct_edf_horizon_p(max_n: int = 7) -> List[int]:
    res_p: List[int] = []
    for n in range(1, max_n + 1):
        if n == 1:
            res_p.append(1)
            continue
        states: Dict[Tuple[Tuple[int, ...], int], int] = {((), 0): 1}
        for x in range(1, n + 1):
            candidates = list(range(x, n + 1))
            k_len = len(candidates)
            nxt: Dict[Tuple[Tuple[int, ...], int], int] = {}
            for (pool, horizon), ways in states.items():
                max_pick = n - x + 1 - len(pool)
                if max_pick < 0:
                    continue
                for r_pick in range(0, min(k_len, max_pick) + 1):
                    for chosen in itertools.combinations(candidates, r_pick):
                        new_horizon = horizon
                        if chosen and chosen[-1] > new_horizon:
                            new_horizon = chosen[-1]
                        if x < n and new_horizon < x + 1:
                            continue
                        merged = sorted(pool + chosen)
                        if not merged:
                            continue
                        rem = tuple(merged[1:])
                        if rem and rem[0] <= x:
                            continue
                        if x == n and rem:
                            continue
                        st_key = (rem, new_horizon if x < n else n)
                        nxt[st_key] = nxt.get(st_key, 0) + ways
            states = nxt
        res_p.append(sum(states.values()))
    return res_p


def layer2b_unpruned_catalan_dp(max_n: int = 8) -> Tuple[List[int], List[int], List[int]]:
    b_seq = [1]
    states_b: Dict[int, int] = {0: 1, 1: 1}
    b_seq.append(1)
    for r in range(2, max_n + 1):
        shift_top = 4 * (r - 1)
        cur: Dict[int, int] = {}
        for packed, ways in states_b.items():
            cur[(packed << 5) | 0] = ways
            cur[((packed | (1 << shift_top)) << 5) | 1] = ways
        for u in range(r - 1, 0, -1):
            sh = 4 * (u - 1)
            mask_clear = ~(0xF << sh)
            cap = r - u + 1
            nxt: Dict[int, int] = {}
            for key, ways in cur.items():
                m = key & 0x1F
                prof = key >> 5
                cu = (prof >> sh) & 0xF
                c0 = cu + m
                if c0 <= cap:
                    p0 = (prof & mask_clear) | (c0 << sh)
                    k0 = (p0 << 5) | m
                    nxt[k0] = nxt.get(k0, 0) + ways
                    c1 = c0 + 1
                    if c1 <= cap:
                        p1 = (prof & mask_clear) | (c1 << sh)
                        k1 = (p1 << 5) | (m + 1)
                        nxt[k1] = nxt.get(k1, 0) + ways
            cur = nxt
        new_states_b: Dict[int, int] = {}
        b_r = 0
        for key, ways in cur.items():
            prof = key >> 5
            if (prof & 0xF) == r:
                b_r += ways
            if r < max_n:
                new_states_b[prof] = new_states_b.get(prof, 0) + ways
        b_seq.append(b_r)
        states_b = new_states_b

    p_seq = [0] * (max_n + 1)
    for n in range(1, max_n + 1):
        p_seq[n] = b_seq[n] - sum(p_seq[k] * b_seq[n - k] for k in range(1, n))

    s_seq = [1]
    strict_s: Dict[int, int] = {0: 1}
    for r in range(2, max_n + 1):
        cur_s: Dict[int, int] = {(packed << 5) | 0: ways for packed, ways in strict_s.items()}
        for u in range(r - 1, 1, -1):
            sh = 4 * (u - 1)
            mask_clear = ~(0xF << sh)
            cap = r - u
            nxt_s: Dict[int, int] = {}
            for key, ways in cur_s.items():
                m = key & 0x1F
                prof = key >> 5
                cu = (prof >> sh) & 0xF
                c0 = cu + m
                if c0 <= cap:
                    p0 = (prof & mask_clear) | (c0 << sh)
                    k0 = (p0 << 5) | m
                    nxt_s[k0] = nxt_s.get(k0, 0) + ways
                    c1 = c0 + 1
                    if c1 <= cap:
                        p1 = (prof & mask_clear) | (c1 << sh)
                        k1 = (p1 << 5) | (m + 1)
                        nxt_s[k1] = nxt_s.get(k1, 0) + ways
            cur_s = nxt_s
        s_r = 0
        new_strict_s: Dict[int, int] = {}
        for key, ways in cur_s.items():
            m = key & 0x1F
            prof = key >> 5
            c1 = prof & 0xF
            for eps1 in (0, 1):
                c_new = c1 + m + eps1
                if c_new == r:
                    s_r += ways
                elif c_new <= r - 1 and r < max_n:
                    p_new = (prof & ~0xF) | c_new
                    new_strict_s[p_new] = new_strict_s.get(p_new, 0) + ways
        s_seq.append(s_r)
        strict_s = new_strict_s

    return b_seq[1:], p_seq[1:], s_seq


def layer3_slack_envelope_b_and_p(max_n: int = 16) -> Tuple[List[int], List[int], List[int]]:
    b_seq = [1, 1]
    states: Dict[int, int] = {0: 1, 1: 1}
    state_counts: List[int] = [2]

    for r in range(2, max_n + 1):
        cur: Dict[int, int] = {}
        mask_old = (1 << (r - 2)) - 1
        for st, ways in states.items():
            old_e1 = st >> (r - 2)
            old_drops = st & mask_old
            if r == max_n:
                m1 = old_e1 + 1
                if m1 <= r:
                    k = (old_drops << 10) | (old_e1 << 5) | m1
                    cur[k] = cur.get(k, 0) + ways
            else:
                max_m1 = min(r, old_e1 + 1)
                for m1 in range(max_m1 + 1):
                    new_e1 = old_e1 + 1 - m1
                    top = (new_e1 << (r - 2)) | old_drops
                    k = (top << 15) | (new_e1 << 10) | (old_e1 << 5) | m1
                    cur[k] = cur.get(k, 0) + ways

        for u in range(2, r):
            rem_old_bits = r - 1 - u
            low_mask = (1 << rem_old_bits) - 1
            max_m_u = r + 1 - u
            nxt: Dict[int, int] = {}
            if r == max_n:
                for k, ways in cur.items():
                    m_prev = k & 0x1F
                    cur_old_e = (k >> 5) & 0x1F
                    old_drops = k >> 10
                    drop_bit = (old_drops >> rem_old_bits) & 1
                    next_old_drops = old_drops & low_mask
                    old_eu = cur_old_e - drop_bit
                    for eps in (0, 1):
                        mu = m_prev - eps
                        if 0 <= mu <= max_m_u and old_eu + 1 - mu >= 0:
                            nk = (next_old_drops << 10) | (old_eu << 5) | mu
                            nxt[nk] = nxt.get(nk, 0) + ways
            else:
                old_mask = (1 << (rem_old_bits + 1)) - 1
                for k, ways in cur.items():
                    m_prev = k & 0x1F
                    cur_old_e = (k >> 5) & 0x1F
                    cur_new_e = (k >> 10) & 0x1F
                    top = k >> 15
                    old_drops = top & old_mask
                    new_prefix = top >> (rem_old_bits + 1)
                    drop_bit = (old_drops >> rem_old_bits) & 1
                    next_old_drops = old_drops & low_mask
                    old_eu = cur_old_e - drop_bit
                    for eps in (0, 1):
                        mu = m_prev - eps
                        if 0 <= mu <= max_m_u:
                            cand = old_eu + 1 - mu
                            if cand >= 0:
                                new_eu = cand if cand < cur_new_e else cur_new_e
                                new_drop = cur_new_e - new_eu
                                next_prefix = (new_prefix << 1) | new_drop
                                next_top = (next_prefix << rem_old_bits) | next_old_drops
                                nk = (next_top << 15) | (new_eu << 10) | (old_eu << 5) | mu
                                nxt[nk] = nxt.get(nk, 0) + ways
            cur = nxt

        if r == max_n:
            b_r = 0
            for k, ways in cur.items():
                m_prev = k & 0x1F
                for eps in (0, 1):
                    mr = m_prev - eps
                    if 0 <= mr <= 1:
                        b_r += ways
            b_seq.append(b_r)
            states = {}
        else:
            new_states: Dict[int, int] = {}
            b_r = 0
            for k, ways in cur.items():
                m_prev = k & 0x1F
                cur_new_e = (k >> 10) & 0x1F
                new_prefix = k >> 15
                for eps in (0, 1):
                    mr = m_prev - eps
                    if 0 <= mr <= 1:
                        cand = 1 - mr
                        new_er = cand if cand < cur_new_e else cur_new_e
                        new_drop = cur_new_e - new_er
                        final_st = (new_prefix << 1) | new_drop
                        new_states[final_st] = new_states.get(final_st, 0) + ways
                        if (final_st >> (r - 1)) == 0:
                            b_r += ways
            b_seq.append(b_r)
            states = new_states
            state_counts.append(len(states))

    p_seq = [0] * (max_n + 1)
    for n in range(1, max_n + 1):
        p_seq[n] = b_seq[n] - sum(p_seq[k] * b_seq[n - k] for k in range(1, n))
    return b_seq[1:], p_seq[1:], state_counts


def layer3_slack_envelope_s(max_n: int = 15) -> Tuple[List[int], List[int]]:
    s_seq = [1, 0]
    states: Dict[int, int] = {(1 << 5) | 1: 1, (2 << 5) | 1: 1}
    state_counts: List[int] = [1, 2]

    for r in range(3, max_n + 1):
        mask_old = (1 << (r - 3)) - 1
        cur_final: Dict[int, int] = {}
        cur_strict: Dict[int, int] = {}
        for st, ways in states.items():
            old_drops = st & mask_old
            hdr = st >> (r - 3)
            old_e2 = hdr & 0x1F
            old_s1 = hdr >> 5

            m1_fin = old_s1 + 1
            if m1_fin <= r - 1:
                for eps1 in (0, 1):
                    m2 = m1_fin - eps1
                    if 0 <= m2 <= r - 2 and m2 <= old_e2:
                        kf = (old_drops << 10) | (old_e2 << 5) | m2
                        cur_final[kf] = cur_final.get(kf, 0) + ways

            if r < max_n:
                max_m1 = min(r - 1, old_s1)
                for m1 in range(max_m1 + 1):
                    new_s1 = old_s1 + 1 - m1
                    for eps1 in (0, 1):
                        m2 = m1 - eps1
                        if 0 <= m2 <= r - 2 and m2 <= old_e2:
                            new_e2 = old_e2 + 1 - m2
                            top = (((new_s1 << 5) | new_e2) << (r - 3)) | old_drops
                            ks = (top << 15) | (new_e2 << 10) | (old_e2 << 5) | m2
                            cur_strict[ks] = cur_strict.get(ks, 0) + ways

        for u in range(3, r):
            rem_old_bits = r - 1 - u
            low_mask = (1 << rem_old_bits) - 1
            max_m_u = r - u

            nxt_fin: Dict[int, int] = {}
            for kf, ways in cur_final.items():
                m_prev = kf & 0x1F
                cur_old_e = (kf >> 5) & 0x1F
                old_drops = kf >> 10
                drop_bit = (old_drops >> rem_old_bits) & 1
                next_old_drops = old_drops & low_mask
                old_eu = cur_old_e - drop_bit
                for eps in (0, 1):
                    mu = m_prev - eps
                    if 0 <= mu <= max_m_u and mu <= old_eu:
                        nk = (next_old_drops << 10) | (old_eu << 5) | mu
                        nxt_fin[nk] = nxt_fin.get(nk, 0) + ways
            cur_final = nxt_fin

            if r < max_n:
                old_mask = (1 << (rem_old_bits + 1)) - 1
                nxt_str: Dict[int, int] = {}
                for ks, ways in cur_strict.items():
                    m_prev = ks & 0x1F
                    cur_old_e = (ks >> 5) & 0x1F
                    cur_new_e = (ks >> 10) & 0x1F
                    top = ks >> 15
                    old_drops = top & old_mask
                    new_prefix = top >> (rem_old_bits + 1)
                    drop_bit = (old_drops >> rem_old_bits) & 1
                    next_old_drops = old_drops & low_mask
                    old_eu = cur_old_e - drop_bit
                    for eps in (0, 1):
                        mu = m_prev - eps
                        if 0 <= mu <= max_m_u and mu <= old_eu:
                            cand = old_eu + 1 - mu
                            new_eu = cand if cand < cur_new_e else cur_new_e
                            new_drop = cur_new_e - new_eu
                            next_prefix = (new_prefix << 1) | new_drop
                            next_top = (next_prefix << rem_old_bits) | next_old_drops
                            nk = (next_top << 15) | (new_eu << 10) | (old_eu << 5) | mu
                            nxt_str[nk] = nxt_str.get(nk, 0) + ways
                cur_strict = nxt_str

        s_seq.append(sum(cur_final.values()))
        if r < max_n:
            new_states: Dict[int, int] = {}
            for ks, ways in cur_strict.items():
                cur_new_e = (ks >> 10) & 0x1F
                new_prefix = ks >> 15
                new_drop = cur_new_e - 1
                final_st = (new_prefix << 1) | new_drop
                new_states[final_st] = new_states.get(final_st, 0) + ways
            states = new_states
            state_counts.append(len(states))
        else:
            states = {}

    return s_seq, state_counts


def run_all_verifications(max_p: int = 16, max_s: int = 15) -> Dict[str, object]:
    t0 = time.perf_counter()

    b5, p5, s5 = layer1_bipartite_brute_force(5)
    p7_direct = layer2a_direct_edf_horizon_p(7)
    b8_cat, p8_cat, s8_cat = layer2b_unpruned_catalan_dp(8)
    b_env, p_env, b_states = layer3_slack_envelope_b_and_p(max_p)
    s_env, s_states = layer3_slack_envelope_s(max_s)

    assert b5 == b8_cat[:5] == b_env[:5]
    assert p5 == p7_direct[:5] == p8_cat[:5] == p_env[:5]
    assert s5 == s8_cat[:5] == s_env[:5]
    assert p7_direct == p8_cat[:7] == p_env[:7]
    assert b8_cat == b_env[:8] and p8_cat == p_env[:8] and s8_cat == s_env[:8]

    for idx, cnt in enumerate(b_states, start=1):
        assert cnt == (1 << idx)
    for idx in range(3, len(s_states) + 1):
        assert s_states[idx - 1] == (idx + 2) * (1 << (idx - 3))

    assert p_env[:14] == CLAIMED_P_1_14
    assert s_env[:12] == CLAIMED_S_1_12

    p14_sha = canonical_terms_sha256(p_env[:14])
    s12_sha = canonical_terms_sha256(s_env[:12])
    assert p14_sha == "ca01be67433cdc3e3af441e3e5478f3b8fc71a8bda60d1b861cd228a6333b55f"
    assert s12_sha == "292fd74ed5eba8ed5ed3e73ebebfa8db220ef4fe7ba2f53bdfba9678a3f7a3e2"

    elapsed = round(time.perf_counter() - t0, 4)
    self_sha = ""
    try:
        self_path = pathlib.Path(__file__).resolve()
        if self_path.is_file():
            self_sha = hashlib.sha256(self_path.read_bytes()).hexdigest()
    except Exception:
        self_sha = ""

    return {
        "status": "PASS",
        "elapsed_sec": elapsed,
        "script_sha256": self_sha,
        "OEIS-41517-CB191B-1": {
            "verified_1_14": p_env[:14],
            "verified_sha256": p14_sha,
            "extended_terms": {str(n): p_env[n - 1] for n in range(15, max_p + 1)},
            "envelope_state_counts_r_1_to_max_minus_1": b_states,
        },
        "OEIS-41517-CB191B-2": {
            "verified_1_12": s_env[:12],
            "verified_sha256": s12_sha,
            "extended_terms": {str(n): s_env[n - 1] for n in range(13, max_s + 1)},
            "split_envelope_state_counts_r_1_to_max_minus_1": s_states,
        },
        "B_1_to_max_p": [int(x) for x in b_env],
    }


if __name__ == "__main__":
    print(json.dumps(run_all_verifications(max_p=16, max_s=15), indent=2))
