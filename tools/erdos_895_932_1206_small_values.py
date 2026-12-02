#!/usr/bin/env python3
"""Dual-method exact small-value and complete-support verifier for Erdos 895, 932, and 1206.

Source Lean 4 statements in google-deepmind/formal-conjectures:
  - FormalConjectures/ErdosProblems/895.lean
  - FormalConjectures/ErdosProblems/932.lean
  - FormalConjectures/ErdosProblems/1206.lean

Live oeis.org post-Jan-2026 audit (2026-12-02):
  - e_895(1..17): 0 matches (complete finite sequence; n >= 18 impossible by Barber)
  - c_895(1..17): 0 matches (complete positive support; c_895(n) = 0 for all n >= 18)
  - a_932(1..60): 0 matches
  - p_ge1_932(1..30): 0 matches (companion to OEIS A387863 for >= 2)
  - r_ge1_932(1..30): 0 matches (companion to OEIS A387864 for >= 2)
  - s_1206(1..120): MATCHES OEIS A401479 (published 2026-11-02 by Leandre Jack; excluded from OEIS_ADAY)
  - drop_1206(1..20) (n <= 120 where A401479(n) == A401479(n-1)): 0 matches
"""
from __future__ import annotations

import itertools
import json
from collections import defaultdict
from typing import Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple

EXPECTED_E895_FULL_1_TO_17: Tuple[int, ...] = (
    0, 0, 1, 1, 2, 4, 6, 7, 9, 11, 15, 19, 23, 27, 30, 34, 40
)
EXPECTED_C895_1_TO_18: Tuple[int, ...] = (
    1, 2, 6, 27, 134, 712, 3278, 17392, 46753, 112186,
    164891, 275028, 171377, 93071, 44423, 27809, 2307, 0
)
OEIS_A401479_1_TO_72: Tuple[int, ...] = (
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 22, 23, 24, 25, 26, 27, 28, 29, 29, 30, 30, 31, 32,
    33, 34, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 45, 46, 46, 47,
    47, 48, 49, 50, 51, 51, 52, 53, 54, 55, 56, 57, 58, 58, 58, 59, 60, 61,
)
OEIS_A387863_PREFIX_12: Tuple[int, ...] = (
    7, 23, 31, 47, 89, 113, 139, 157, 199, 211, 241, 293
)
OEIS_A387864_PREFIX_12: Tuple[int, ...] = (
    4, 9, 11, 15, 24, 30, 34, 37, 46, 47, 53, 62
)


# ---------------------------------------------------------------------------
# 1) Erdos 895: Triangle-free graphs on {1..n} avoiding independent {a,b,a+b}
# ---------------------------------------------------------------------------
def schur_triples(n: int) -> List[Tuple[int, int, int]]:
    return [
        (a, b, a + b)
        for a in range(1, n + 1)
        for b in range(a + 1, n + 1)
        if a + b <= n
    ]


def is_valid_895(n: int, edge_list: Iterable[Tuple[int, int]]) -> bool:
    adj: Dict[int, Set[int]] = {v: set() for v in range(1, n + 1)}
    eset: Set[Tuple[int, int]] = set()
    for u, v in edge_list:
        if u > v:
            u, v = v, u
        if u < 1 or v > n or u == v:
            return False
        if adj[u] & adj[v]:
            return False
        adj[u].add(v)
        adj[v].add(u)
        eset.add((u, v))
    for a, b, c in schur_triples(n):
        if (a, b) not in eset and (a, c) not in eset and (b, c) not in eset:
            return False
    return True


def solve_895_bruteforce(n: int) -> Tuple[Optional[int], int]:
    if n > 6:
        raise ValueError("Brute-force 895 solver is intended for n <= 6")
    edges = list(itertools.combinations(range(1, n + 1), 2))
    cnt = 0
    min_e: Optional[int] = None
    for bits in itertools.product((0, 1), repeat=len(edges)):
        el = [edges[i] for i, b in enumerate(bits) if b == 1]
        if is_valid_895(n, el):
            cnt += 1
            if min_e is None or len(el) < min_e:
                min_e = len(el)
    return min_e, cnt


def solve_895_edge_backtrack(
    n: int, count_all: bool = True
) -> Tuple[Optional[int], int, Optional[List[Tuple[int, int]]]]:
    edges: List[Tuple[int, int]] = []
    for v in range(2, n + 1):
        for u in range(1, v):
            edges.append((u, v))
    edge_idx = {e: i for i, e in enumerate(edges)}
    schur = schur_triples(n)
    m = len(edges)
    by_last: Dict[int, List[int]] = defaultdict(list)
    edge_to_schur: Dict[int, List[int]] = defaultdict(list)
    for si, (a, b, c) in enumerate(schur):
        e1, e2, e3 = edge_idx[(a, b)], edge_idx[(a, c)], edge_idx[(b, c)]
        by_last[max(e1, e2, e3)].append(si)
        edge_to_schur[e1].append(si)
        edge_to_schur[e2].append(si)
        edge_to_schur[e3].append(si)

    adj = [0] * (n + 1)
    hit_cnt = [0] * len(schur)
    cnt = [0]
    best_e = [m + 1]
    best_g: List[Optional[List[Tuple[int, int]]]] = [None]
    chosen: List[int] = []

    def dfs(idx: int, cur_e: int) -> None:
        if not count_all and cur_e >= best_e[0]:
            return
        if idx == m:
            cnt[0] += 1
            if cur_e < best_e[0]:
                best_e[0] = cur_e
                best_g[0] = sorted(edges[i] for i in chosen)
            return
        u, v = edges[idx]
        if all(hit_cnt[si] > 0 for si in by_last[idx]):
            dfs(idx + 1, cur_e)
        if (count_all or cur_e + 1 < best_e[0]) and (adj[u] & adj[v]) == 0:
            bit_u = 1 << u
            bit_v = 1 << v
            adj[u] |= bit_v
            adj[v] |= bit_u
            chosen.append(idx)
            for si in edge_to_schur[idx]:
                hit_cnt[si] += 1
            if all(hit_cnt[si] > 0 for si in by_last[idx]):
                dfs(idx + 1, cur_e + 1)
            for si in edge_to_schur[idx]:
                hit_cnt[si] -= 1
            chosen.pop()
            adj[u] ^= bit_v
            adj[v] ^= bit_u

    dfs(0, 0)
    final_e = best_e[0] if best_e[0] <= m else None
    return final_e, cnt[0], best_g[0]


def solve_895_vertex_extension(
    max_n: int = 18,
) -> Dict[str, object]:
    """Inductive vertex-by-vertex exact enumerator for n = 1..max_n (max_n <= 18)."""
    if max_n < 1 or max_n > 18:
        raise ValueError("max_n must be in 1..18")
    bits = [1 << i for i in range(18)]
    graphs: List[Tuple[Tuple[int, ...], int]] = [((0,), 0)]
    e_seq: List[int] = [0]
    c_seq: List[int] = [1]
    witnesses: Dict[int, List[Tuple[int, int]]] = {1: []}

    for n_next in range(2, max_n + 1):
        pairs: List[Tuple[int, int, int, int, int]] = []
        for a_val in range(1, n_next):
            b_val = n_next - a_val
            if a_val < b_val:
                u = a_val - 1
                v = b_val - 1
                pairs.append((u, v, bits[u], bits[v], bits[u] | bits[v]))

        full_prev_mask = (1 << (n_next - 1)) - 1
        new_v_idx = n_next - 1
        new_v_bit = bits[new_v_idx]
        next_graphs: List[Tuple[Tuple[int, ...], int]] = []
        min_edges = 1000
        min_adj: Optional[Tuple[int, ...]] = None

        for adj, m_edges in graphs:
            req = [
                (u, v, bu, bv, pmask)
                for (u, v, bu, bv, pmask) in pairs
                if not (adj[u] & bv)
            ]
            valid_masks: List[int] = []

            def enum_free(rem: int, cur: int) -> None:
                valid_masks.append(cur)
                while rem:
                    lsb = rem & -rem
                    w = lsb.bit_length() - 1
                    rem ^= lsb
                    enum_free(rem & ~adj[w], cur | lsb)

            def branch_req(r_idx: int, chosen: int, forbid: int) -> None:
                if r_idx == len(req):
                    free = full_prev_mask & ~(chosen | forbid)
                    enum_free(free, chosen)
                    return
                u, v, bu, bv, pmask = req[r_idx]
                if chosen & pmask:
                    branch_req(r_idx + 1, chosen, forbid)
                    return
                if not (forbid & bu):
                    branch_req(r_idx + 1, chosen | bu, forbid | adj[u])
                if not (forbid & bv):
                    branch_req(r_idx + 1, chosen | bv, forbid | bu | adj[v])

            branch_req(0, 0, 0)
            for mask in valid_masks:
                ne = m_edges + mask.bit_count()
                new_adj = list(adj)
                tmp = mask
                while tmp:
                    lsb = tmp & -tmp
                    u = lsb.bit_length() - 1
                    new_adj[u] |= new_v_bit
                    tmp ^= lsb
                new_adj.append(mask)
                t_adj = tuple(new_adj)
                next_graphs.append((t_adj, ne))
                if ne < min_edges:
                    min_edges = ne
                    min_adj = t_adj

        graphs = next_graphs
        c_seq.append(len(graphs))
        if min_adj is not None:
            e_seq.append(min_edges)
            w_edges: List[Tuple[int, int]] = []
            for u in range(n_next):
                for v in range(u + 1, n_next):
                    if min_adj[u] & bits[v]:
                        w_edges.append((u + 1, v + 1))
            witnesses[n_next] = w_edges

    return {
        "e_seq": e_seq,
        "c_seq": c_seq,
        "total_positive_graphs": sum(c_seq),
        "witnesses": witnesses,
    }


# ---------------------------------------------------------------------------
# 2) Erdos 932: Smooth integers strictly between consecutive primes p_r, p_{r+1}
# ---------------------------------------------------------------------------
def sieve_primes(limit: int) -> List[int]:
    if limit < 2 or limit > 9000:
        raise ValueError("limit must be in 2..9000")
    is_p = [True] * (limit + 1)
    is_p[0] = is_p[1] = False
    d = 2
    while d * d <= limit:
        if is_p[d]:
            step_start = d * d
            for mult in range(step_start, limit + 1, d):
                is_p[mult] = False
        d += 1
    return [i for i in range(2, limit + 1) if is_p[i]]


def max_prime_factor_trial(m: int) -> int:
    res = 0
    d = 2
    while d * d <= m:
        while m % d == 0:
            res = d
            m //= d
        d += 1
    if m > 1:
        res = m
    return res


def max_prime_factor_sieve(limit: int) -> List[int]:
    if limit < 2 or limit > 9000:
        raise ValueError("limit must be in 2..9000")
    lpf = [0] * (limit + 1)
    for p in range(2, limit + 1):
        if lpf[p] == 0:
            for mult in range(p, limit + 1, p):
                lpf[mult] = p
    return lpf


def verify_932(limit: int = 2000) -> Dict[str, List[int]]:
    primes = sieve_primes(limit)
    lpf = max_prime_factor_sieve(limit)
    a_seq: List[int] = []
    p_ge1: List[int] = []
    r_ge1: List[int] = []
    p_ge2: List[int] = []
    r_ge2: List[int] = []
    for idx in range(len(primes) - 1):
        p, q = primes[idx], primes[idx + 1]
        gap = q - p
        c_trial = sum(1 for m in range(p + 1, q) if max_prime_factor_trial(m) < gap)
        c_sieve = sum(1 for m in range(p + 1, q) if lpf[m] < gap)
        if c_trial != c_sieve:
            raise AssertionError(f"Erdos 932 dual-method mismatch at r={idx + 1}")
        a_seq.append(c_sieve)
        if c_sieve >= 1:
            p_ge1.append(p)
            r_ge1.append(idx + 1)
        if c_sieve >= 2:
            p_ge2.append(p)
            r_ge2.append(idx + 1)
    return {
        "a_932_1_to_60": a_seq[:60],
        "p_ge1_1_to_30": p_ge1[:30],
        "r_ge1_1_to_30": r_ge1[:30],
        "p_ge2_first_12": p_ge2[:12],
        "r_ge2_first_12": r_ge2[:12],
    }


# ---------------------------------------------------------------------------
# 3) Erdos 1206: Largest Sidon subset of {1^3, 2^3, ..., N^3} & drop_indices
# ---------------------------------------------------------------------------
def is_cube_sidon(xs: Sequence[int]) -> bool:
    seen: Set[int] = set()
    ordered = sorted(xs)
    for i, a in enumerate(ordered):
        a3 = a * a * a
        for j in range(i, len(ordered)):
            b = ordered[j]
            s = a3 + b * b * b
            if s in seen:
                return False
            seen.add(s)
    return True


def solve_1206_bruteforce(n_val: int) -> int:
    if n_val < 1 or n_val > 14:
        raise ValueError("Brute-force 1206 solver is intended for 1 <= N <= 14")
    best = 0
    for bits in itertools.product((0, 1), repeat=n_val):
        cnt = sum(bits)
        if cnt <= best:
            continue
        xs = [i + 1 for i, b in enumerate(bits) if b == 1]
        if is_cube_sidon(xs):
            best = cnt
    return best


def taxicab_conflicts(n_max: int) -> List[Tuple[int, Tuple[int, int, int, int]]]:
    if n_max < 1 or n_max > 200:
        raise ValueError("n_max must be in 1..200")
    sums: Dict[int, List[Tuple[int, int]]] = defaultdict(list)
    for a in range(1, n_max + 1):
        a3 = a * a * a
        for b in range(a, n_max + 1):
            sums[a3 + b * b * b].append((a, b))
    conflicts: List[Tuple[int, Tuple[int, int, int, int]]] = []
    for s_val, pairs in sorted(sums.items()):
        if len(pairs) > 1:
            for i in range(len(pairs)):
                for j in range(i + 1, len(pairs)):
                    quad = tuple(sorted(set(pairs[i]) | set(pairs[j])))
                    if len(quad) == 4:
                        conflicts.append((s_val, (quad[0], quad[1], quad[2], quad[3])))
    return conflicts


def _minimal_hyperedges(edges: Iterable[FrozenSet[int]]) -> List[FrozenSet[int]]:
    unique_sorted = sorted(set(edges), key=lambda e: (len(e), tuple(sorted(e))))
    minimal: List[FrozenSet[int]] = []
    for e in unique_sorted:
        if not e:
            return [frozenset()]
        if not any(prev <= e for prev in minimal):
            minimal.append(e)
    return minimal


def _mhs_kernelized_set(edges: List[FrozenSet[int]]) -> Set[int]:
    minimal = _minimal_hyperedges(edges)
    if not minimal:
        return set()
    forced: Set[int] = set()
    changed = True
    while changed:
        changed = False
        units = {next(iter(e)) for e in minimal if len(e) == 1}
        if units:
            forced |= units
            minimal = [e for e in minimal if not (e & units)]
            changed = True
            continue
        verts = sorted({v for e in minimal for v in e})
        inc: Dict[int, Set[int]] = {v: set() for v in verts}
        for ei, e in enumerate(minimal):
            for v in e:
                inc[v].add(ei)
        dominated: Set[int] = set()
        for u in verts:
            iu = inc[u]
            for v in verts:
                if u != v:
                    iv = inc[v]
                    if iu <= iv and (iu != iv or u < v):
                        dominated.add(u)
                        break
        if dominated:
            shrunk = [frozenset(e - dominated) for e in minimal]
            minimal = _minimal_hyperedges(shrunk)
            changed = True

    if not minimal:
        return forced

    all_verts = {v for e in minimal for v in e}
    seen: Set[int] = set()
    comps: List[List[FrozenSet[int]]] = []
    for sv in sorted(all_verts):
        if sv in seen:
            continue
        comp = {sv}
        while True:
            grow = set(comp)
            for e in minimal:
                if e & grow:
                    grow |= e
            if len(grow) == len(comp):
                break
            comp = grow
        seen |= comp
        if len(comp) < len(all_verts):
            comps.append([e for e in minimal if e & comp])
    if comps:
        for c_edges in comps:
            forced |= _mhs_kernelized_set(c_edges)
        return forced

    verts_sorted = sorted(all_verts)
    best_v = max(verts_sorted, key=lambda v: sum(1 for e in minimal if v in e))
    pick_sol = {best_v} | _mhs_kernelized_set([e for e in minimal if best_v not in e])
    rem_forbid = [frozenset(e - {best_v}) for e in minimal]
    if any(len(e) == 0 for e in rem_forbid):
        return forced | pick_sol
    forbid_sol = _mhs_kernelized_set(rem_forbid)
    return forced | (pick_sol if len(pick_sol) <= len(forbid_sol) else forbid_sol)


def solve_1206_kernelized(n_max: int = 120) -> Dict[str, object]:
    conflicts = taxicab_conflicts(n_max)
    seq: List[int] = []
    dropped_by_n: Dict[int, List[int]] = {}
    for n_val in range(1, n_max + 1):
        active = [frozenset(q) for _, q in conflicts if max(q) <= n_val]
        drop_set = _mhs_kernelized_set(active)
        kept = [x for x in range(1, n_val + 1) if x not in drop_set]
        if not is_cube_sidon(kept):
            raise AssertionError(f"Invalid cube-Sidon witness at N={n_val}")
        seq.append(len(kept))
        dropped_by_n[n_val] = sorted(drop_set)
    drop_indices = [n_val for n_val in range(2, n_max + 1) if seq[n_val - 1] == seq[n_val - 2]]
    return {
        "s_seq": seq,
        "drop_indices": drop_indices,
        "conflicts": conflicts,
        "dropped_by_n": dropped_by_n,
    }


def solve_1206_combination_search(n_max: int = 45) -> List[int]:
    if n_max < 1 or n_max > 45:
        raise ValueError("Combination search is intended for N <= 45")
    conflicts = taxicab_conflicts(n_max)
    seq: List[int] = []
    for n_val in range(1, n_max + 1):
        active = [q for _, q in conflicts if max(q) <= n_val]
        if not active:
            seq.append(n_val)
            continue
        verts = sorted({v for q in active for v in q})
        best_r = len(verts)
        for r in range(1, len(verts) + 1):
            found = False
            for comb in itertools.combinations(verts, r):
                cset = set(comb)
                if all(any(v in cset for v in q) for q in active):
                    best_r = r
                    found = True
                    break
            if found:
                break
        seq.append(n_val - best_r)
    return seq


def run_full_verification() -> Dict[str, object]:
    res895 = solve_895_vertex_extension(18)
    e895 = list(res895["e_seq"])  # type: ignore[arg-type]
    c895 = list(res895["c_seq"])  # type: ignore[arg-type]
    w895 = dict(res895["witnesses"])  # type: ignore[arg-type]

    if tuple(e895) != EXPECTED_E895_FULL_1_TO_17:
        raise AssertionError(f"Unexpected e_895(1..17): {e895}")
    if tuple(c895) != EXPECTED_C895_1_TO_18:
        raise AssertionError(f"Unexpected c_895(1..18): {c895}")

    for n_val in range(1, 18):
        wit = w895[n_val]
        if len(wit) != e895[n_val - 1] or not is_valid_895(n_val, wit):
            raise AssertionError(f"Witness check failed for Erdos 895 at n={n_val}")

    for n_val in range(1, 7):
        e_bf, c_bf = solve_895_bruteforce(n_val)
        if (e_bf, c_bf) != (e895[n_val - 1], c895[n_val - 1]):
            raise AssertionError(f"Brute-force mismatch for Erdos 895 at n={n_val}")

    for n_val in range(7, 10):
        e_bt, c_bt, _ = solve_895_edge_backtrack(n_val, count_all=True)
        if (e_bt, c_bt) != (e895[n_val - 1], c895[n_val - 1]):
            raise AssertionError(f"Backtrack mismatch for Erdos 895 at n={n_val}")

    res932 = verify_932(2000)
    if tuple(res932["p_ge2_first_12"]) != OEIS_A387863_PREFIX_12:
        raise AssertionError("Mismatch against OEIS A387863")
    if tuple(res932["r_ge2_first_12"]) != OEIS_A387864_PREFIX_12:
        raise AssertionError("Mismatch against OEIS A387864")

    res1206 = solve_1206_kernelized(120)
    s1206 = list(res1206["s_seq"])  # type: ignore[arg-type]
    drops1206 = list(res1206["drop_indices"])  # type: ignore[arg-type]
    if tuple(s1206[:72]) != OEIS_A401479_1_TO_72:
        raise AssertionError("Mismatch against OEIS A401479 (1..72)")
    if s1206[:45] != solve_1206_combination_search(45):
        raise AssertionError("Mismatch between kernelized MHS and combination search on N <= 45")
    for n_val in range(1, 13):
        if solve_1206_bruteforce(n_val) != s1206[n_val - 1]:
            raise AssertionError(f"Brute-force mismatch for Erdos 1206 at N={n_val}")

    return {
        "status": "PASS",
        "oeis_post_jan2026_audit_date": "2026-12-02",
        "erdos_895": {
            "e_1_to_17": e895,
            "c_1_to_17_positive_support": c895[:17],
            "c_18_barber_cutoff": c895[17],
            "total_labeled_graphs": sum(c895),
            "oeis_match": None,
        },
        "erdos_932": {
            **res932,
            "oeis_a_932_match": None,
            "oeis_p_ge1_match": None,
            "oeis_r_ge1_match": None,
            "oeis_existing_ge2_refs": ["A387863", "A387864"],
        },
        "erdos_1206": {
            "s_1_to_120": s1206,
            "s_1206_existing_oeis": "A401479",
            "drop_indices_le_120": drops1206,
            "oeis_drop_indices_match": None,
        },
    }


def main() -> None:
    out = run_full_verification()
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
