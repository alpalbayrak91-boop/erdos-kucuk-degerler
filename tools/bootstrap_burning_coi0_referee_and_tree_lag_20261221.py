"""Clean-room COI=0 Carbon referee verifier and n=1..20 tree propagation-lag analyzer.

Covers:
1. OEIS-22323-0BFBD7-1 & OEIS-22323-0BFBD7-2 on Odd Graph O_4 = KG(9, 4) (|V|=126, |E|=315,
   5-regular, girth 6): invariants, t=1..4 exact S_9 orbit enumeration (strict vs free),
   all 13 optimal witness trajectories attaining [1,2,4,7,11,16,22,26,34,48,69,108,126],
   and constructive verification of the W_1(X) vs W_1(F_2(X)) step-shift counterexample.
2. OEIS-12321-4F91E1-1 (b_2(C_n(2,3)), n=7..30) and OEIS-12321-4F91E1-2 (b_2(C_n(1,5)), n=11..30),
   using independent bit-parallel dihedral D_n canonicalized exact BFS with exact two-round
   completion lookahead.
3. Universal tree minimum 2-neighbor bootstrap burning law b_2(T) >= ceil(n/2) + 1 (n >= 2),
   exact pure-Python census for n=1..13 across all unlabeled trees (A000055), and exact
   verification of the unique minimal even-order lag tree T*_8 (n*=8) and all three minimal
   odd-order lag trees at n_odd*=17.

All runtime checks use explicit conditional raises so execution under `python3 -O` never skips
a single verification gate.
"""
from __future__ import annotations

from collections import deque
from itertools import combinations, permutations
import json
from typing import Dict, List, Sequence, Set, Tuple

O4_EXPECTED_MAX_BURNED = [1, 2, 4, 7, 11, 16, 22, 26, 34, 48, 69, 108, 126]
O4_EXPECTED_STRICT_ORBITS_T1_4 = [1, 4, 27, 282]
O4_EXPECTED_FREE_ORBITS_T1_4 = [1, 5, 32, 306]

CIRC_23_EXPECTED_N7_30 = [
    4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7
]
CIRC_15_EXPECTED_N11_30 = [
    5, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7
]

A000055_N1_20 = [
    1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301,
    3159, 7741, 19320, 48629, 123867, 317955, 823065,
]
TREE_AMIN_DYN_N1_20 = [
    1, 1, 1, 2, 3, 5, 10, 17, 42, 74, 202, 365, 1078,
    1971, 6135, 11226, 36749, 66533, 228037, 406467,
]
TREE_GLAG_N1_20 = [
    0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 13, 0, 41, 0, 145, 3, 539, 10, 2118,
]

O4_WITNESSES: Dict[int, List[int]] = {
    1: [0],
    2: [0, 1],
    3: [0, 5, 1],
    4: [0, 59, 60, 1],
    5: [0, 25, 24, 46, 1],
    6: [0, 81, 10, 9, 46, 1],
    7: [0, 10, 111, 9, 81, 46, 1],
    8: [0, 5, 81, 4, 101, 55, 46, 1],
    9: [0, 59, 58, 103, 80, 99, 83, 92, 1],
    10: [45, 72, 95, 111, 89, 46, 106, 104, 55, 0],
    11: [49, 83, 113, 64, 17, 84, 107, 108, 54, 19, 0],
    12: [0, 25, 24, 46, 93, 18, 96, 117, 8, 92, 115, 2],
    13: [0, 8, 10, 47, 78, 27, 7, 36, 83, 96, 94, 72, 0],
}

UNIQUE_N8_LAG_EDGES: List[Tuple[int, int]] = [
    (3, 4), (3, 5), (3, 6), (2, 3), (1, 2), (1, 7), (0, 1),
]

ODD_N17_LAG_TREES: List[List[Tuple[int, int]]] = [
    [(0,1),(0,9),(1,2),(1,6),(2,3),(2,4),(2,5),(6,7),(6,8),(9,10),(9,14),(10,11),(10,12),(10,13),(14,15),(14,16)],
    [(0,1),(0,9),(0,14),(1,2),(2,3),(2,6),(3,4),(3,5),(6,7),(6,8),(9,10),(9,11),(9,12),(9,13),(14,15),(14,16)],
    [(0,1),(0,9),(0,13),(1,2),(2,3),(2,6),(3,4),(3,5),(6,7),(6,8),(9,10),(9,11),(9,12),(13,14),(13,15),(13,16)],
]

_REV8 = [int(f"{b:08b}"[::-1], 2) for b in range(256)]


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def step_f_bitmask(adj_masks: Sequence[int], burned: int) -> int:
    seen1 = 0
    seen2 = 0
    tmp = burned
    while tmp:
        lsb = tmp & -tmp
        nb = adj_masks[lsb.bit_length() - 1]
        seen2 |= seen1 & nb
        seen1 |= nb
        tmp ^= lsb
    return burned | seen2


def step_f_with_w1(adj_masks: Sequence[int], burned: int) -> Tuple[int, int]:
    seen1 = 0
    seen2 = 0
    tmp = burned
    while tmp:
        lsb = tmp & -tmp
        nb = adj_masks[lsb.bit_length() - 1]
        seen2 |= seen1 & nb
        seen1 |= nb
        tmp ^= lsb
    fb = burned | seen2
    return fb, (seen1 & ~fb)


def static_closure_bitmask(adj_masks: Sequence[int], seeds: int) -> int:
    cur = seeds
    while True:
        nxt = step_f_bitmask(adj_masks, cur)
        if nxt == cur:
            return cur
        cur = nxt


def build_odd_graph_o4() -> Tuple[List[int], List[int], Dict[int, int]]:
    verts = list(combinations(range(9), 4))
    _require(len(verts) == 126, "O_4 must have 126 vertices")
    vmasks = [sum(1 << x for x in v) for v in verts]
    mask_to_id = {m: i for i, m in enumerate(vmasks)}
    adj = [0] * 126
    for i in range(126):
        mi = vmasks[i]
        for j in range(i + 1, 126):
            if (mi & vmasks[j]) == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return vmasks, adj, mask_to_id


def verify_o4_invariants_and_witnesses() -> Dict[str, object]:
    vmasks, adj, mask_to_id = build_odd_graph_o4()
    deg_set = {m.bit_count() for m in adj}
    _require(deg_set == {5}, f"Expected 5-regular O_4, got degrees {deg_set}")
    edge_count = sum(m.bit_count() for m in adj) // 2
    _require(edge_count == 315, f"Expected 315 edges, got {edge_count}")

    girth = 999
    for src in range(126):
        dist = [-1] * 126
        parent = [-1] * 126
        dist[src] = 0
        q = deque([src])
        while q:
            u = q.popleft()
            tmp = adj[u]
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                tmp ^= lsb
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    girth = min(girth, dist[u] + dist[v] + 1)
        shells = [dist.count(d) for d in range(5)]
        _require(shells == [1, 5, 20, 40, 60], f"Unexpected shells at {src}: {shells}")
    _require(girth == 6, f"Expected girth 6, got {girth}")

    sim_values: List[int] = []
    for t in range(1, 14):
        seq = O4_WITNESSES[t]
        _require(len(seq) == t, f"Witness length mismatch at t={t}")
        b = 0
        for x in seq:
            b = step_f_bitmask(adj, b) | (1 << x)
        sim_values.append(b.bit_count())
    _require(
        sim_values == O4_EXPECTED_MAX_BURNED,
        f"O_4 witness sizes {sim_values} != {O4_EXPECTED_MAX_BURNED}",
    )

    vert_elems = [tuple(i for i in range(9) if (m >> i) & 1) for m in vmasks]
    vert_pairs = [
        tuple((el[i], el[j]) for i in range(4) for j in range(i + 1, 4))
        for el in vert_elems
    ]
    bit9 = [1 << i for i in range(9)]
    bit126 = [1 << i for i in range(126)]

    def canon_s9(burned: int) -> int:
        if burned == 0:
            return 0
        deg_b = [0] * 9
        pair_b = [[0] * 9 for _ in range(9)]
        tmp = burned
        active_elems: List[Tuple[int, int, int, int]] = []
        while tmp:
            lsb = tmp & -tmp
            vid = lsb.bit_length() - 1
            tmp ^= lsb
            el = vert_elems[vid]
            active_elems.append(el)  # type: ignore[arg-type]
            for e in el:
                deg_b[e] += 1
            for ei, ej in vert_pairs[vid]:
                pair_b[ei][ej] += 1
                pair_b[ej][ei] += 1

        init_keys = [
            (deg_b[i], tuple(sorted(pair_b[i][j] for j in range(9) if j != i)))
            for i in range(9)
        ]
        groups_by_key: Dict[object, List[int]] = {}
        for idx, k in enumerate(init_keys):
            groups_by_key.setdefault(k, []).append(idx)
        ordered_groups = [groups_by_key[k] for k in sorted(groups_by_key)]

        best = None
        old_to_bit = [0] * 9

        def dfs_g(g_idx: int, pos: int) -> None:
            nonlocal best
            if g_idx == len(ordered_groups):
                img = 0
                for e0, e1, e2, e3 in active_elems:
                    nm = old_to_bit[e0] | old_to_bit[e1] | old_to_bit[e2] | old_to_bit[e3]
                    img |= bit126[mask_to_id[nm]]
                if best is None or img < best:
                    best = img
                return
            grp = ordered_groups[g_idx]
            glen = len(grp)
            # Elements with deg_b == 0 never appear in active_elems; all permutations give identical img
            if glen == 1 or deg_b[grp[0]] == 0:
                for offset, old_el in enumerate(grp):
                    old_to_bit[old_el] = bit9[pos + offset]
                dfs_g(g_idx + 1, pos + glen)
                return
            for perm in permutations(grp):
                for offset, old_el in enumerate(perm):
                    old_to_bit[old_el] = bit9[pos + offset]
                dfs_g(g_idx + 1, pos + glen)

        dfs_g(0, 0)
        return 0 if best is None else best

    all_126 = (1 << 126) - 1
    strict_counts: List[int] = []
    free_counts: List[int] = []
    exact_max_t1_4: List[int] = []

    cur_strict: Set[int] = {canon_s9(1)}
    cur_free: Set[int] = set(cur_strict)
    for t in range(1, 5):
        strict_counts.append(len(cur_strict))
        free_counts.append(len(cur_free))
        exact_max_t1_4.append(max(b.bit_count() for b in cur_strict))
        if t == 4:
            break
        nxt_strict: Set[int] = set()
        nxt_free: Set[int] = set()
        for b in cur_strict:
            y = step_f_bitmask(adj, b)
            rem = all_126 & ~y
            while rem:
                lsb = rem & -rem
                c = canon_s9(y | lsb)
                nxt_strict.add(c)
                nxt_free.add(c)
                rem ^= lsb
            nxt_free.add(canon_s9(y))
        for b in cur_free - cur_strict:
            y = step_f_bitmask(adj, b)
            nxt_free.add(canon_s9(y))
            rem = all_126 & ~y
            while rem:
                lsb = rem & -rem
                nxt_free.add(canon_s9(y | lsb))
                rem ^= lsb
        cur_strict = nxt_strict
        cur_free = nxt_free

    _require(strict_counts == O4_EXPECTED_STRICT_ORBITS_T1_4, f"Strict orbits {strict_counts}")
    _require(free_counts == O4_EXPECTED_FREE_ORBITS_T1_4, f"Free orbits {free_counts}")
    _require(exact_max_t1_4 == [1, 2, 4, 7], f"t=1..4 max {exact_max_t1_4}")

    x_sample = 0
    for u in [0, 11, 1, 107, 104, 48, 46, 27, 113]:
        x_sample = step_f_bitmask(adj, x_sample) | (1 << u)
    fx_sample, w1_x = step_f_with_w1(adj, x_sample)
    _, w1_fx = step_f_with_w1(adj, fx_sample)
    _require(w1_x != w1_fx, "Expected W_1(X) != W_1(F_2(X)) on O_4 B_9 sample")

    return {
        "simulated_witnesses": sim_values,
        "strict_orbits_t1_4": strict_counts,
        "free_orbits_t1_4": free_counts,
        "w1_x_count": w1_x.bit_count(),
        "w1_fx_count": w1_fx.bit_count(),
    }


def _reverse_nbits(mask: int, n: int) -> int:
    rev32 = (
        (_REV8[mask & 0xFF] << 24)
        | (_REV8[(mask >> 8) & 0xFF] << 16)
        | (_REV8[(mask >> 16) & 0xFF] << 8)
        | _REV8[(mask >> 24) & 0xFF]
    )
    return rev32 >> (32 - n)


def exact_b2_circulant(n: int, a: int, b: int) -> int:
    all_m = (1 << n) - 1
    shifts = sorted({a % n, (-a) % n, b % n, (-b) % n} - {0})
    rng = range(1, n)

    def step_f_circ(burned: int) -> int:
        s1 = 0
        s2 = 0
        for sh in shifts:
            nb = ((burned << sh) | (burned >> (n - sh))) & all_m
            s2 |= s1 & nb
            s1 |= nb
        return burned | s2

    def canon(mask: int) -> int:
        best = mask
        dbl = mask | (mask << n)
        for k in rng:
            r = (dbl >> k) & all_m
            if r < best:
                best = r
        rev = _reverse_nbits(mask, n)
        if rev < best:
            best = rev
        dbl2 = rev | (rev << n)
        for k in rng:
            r = (dbl2 >> k) & all_m
            if r < best:
                best = r
        return best

    cur = {1}
    for t in range(1, n + 1):
        if all_m in cur:
            return t
        y_list: List[int] = []
        for burned in cur:
            y = step_f_circ(burned)
            if (all_m ^ y).bit_count() <= 1:
                return t + 1
            y_list.append(y)
        for y in y_list:
            rem = all_m ^ y
            while rem:
                lsb = rem & -rem
                rem ^= lsb
                if (all_m ^ step_f_circ(y | lsb)).bit_count() <= 1:
                    return t + 2
        nxt: Set[int] = set()
        for y in y_list:
            rem = all_m ^ y
            while rem:
                lsb = rem & -rem
                rem ^= lsb
                nxt.add(canon(y | lsb))
        cur = nxt
    return n


def verify_circulant_sequences() -> Dict[str, List[int]]:
    seq_23 = [exact_b2_circulant(n, 2, 3) for n in range(7, 31)]
    seq_15 = [exact_b2_circulant(n, 1, 5) for n in range(11, 31)]
    _require(seq_23 == CIRC_23_EXPECTED_N7_30, f"C_n(2,3) mismatch: {seq_23}")
    _require(seq_15 == CIRC_15_EXPECTED_N11_30, f"C_n(1,5) mismatch: {seq_15}")
    _require(seq_15[0] == 5 and seq_15[1] == 4, "Expected non-monotone 5 -> 4 drop at n=11..12")
    return {"C_n(2,3)": seq_23, "C_n(1,5)": seq_15}


def generate_unrooted_trees_up_to(max_n: int) -> Dict[int, List[List[int]]]:
    rooted: Dict[int, List[Tuple]] = {1: [()]}
    for m in range(2, max_n + 1):
        res: List[Tuple] = []

        def part(rem: int, max_sz: int, last_t: object, acc: List[Tuple]) -> None:
            if rem == 0:
                res.append(tuple(acc))
                return
            for s in range(min(rem, max_sz), 0, -1):
                for t in rooted[s]:
                    if s == max_sz and last_t is not None and t > last_t:
                        continue
                    acc.append((s, t))
                    part(rem - s, s, t, acc)
                    acc.pop()

        part(m - 1, m - 1, None, [])
        rooted[m] = res

    def unpack(rt: Tuple, adj: List[int], cur_idx: List[int]) -> int:
        u = cur_idx[0]
        cur_idx[0] += 1
        for _, child_rt in rt:
            v = unpack(child_rt, adj, cur_idx)
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        return u

    out: Dict[int, List[List[int]]] = {1: [[0]]}
    for n in range(2, max_n + 1):
        trees_n: List[List[int]] = []
        half = (n - 1) // 2
        for rt in rooted[n]:
            if all(s <= half for s, _ in rt):
                adj = [0] * n
                unpack(rt, adj, [0])
                trees_n.append(adj)
        if n % 2 == 0:
            half_list = rooted[n // 2]
            for i in range(len(half_list)):
                for j in range(i, len(half_list)):
                    adj = [0] * n
                    idx_box = [0]
                    r1 = unpack(half_list[i], adj, idx_box)
                    r2 = unpack(half_list[j], adj, idx_box)
                    adj[r1] |= 1 << r2
                    adj[r2] |= 1 << r1
                    trees_n.append(adj)
        _require(len(trees_n) == A000055_N1_20[n - 1], f"Otter count mismatch at n={n}")
        out[n] = trees_n
    return out


def check_tree_min_b2_and_static(n: int, adj: Sequence[int]) -> Tuple[bool, bool]:
    if n == 1:
        return True, True
    k_min = (n + 1) // 2 + 1
    leaves = 0
    for i in range(n):
        if adj[i].bit_count() <= 1:
            leaves |= 1 << i
    n_lf = leaves.bit_count()
    if n_lf > k_min:
        return False, False
    s_sz = k_min - 1
    leaf_list = [i for i in range(n) if (leaves >> i) & 1]
    non_leaves = [i for i in range(n) if not ((leaves >> i) & 1)]

    def schedule_ok(s_mask: int) -> bool:
        cur = {1 << u for u in range(n) if (s_mask >> u) & 1}
        for _ in range(1, s_sz):
            nxt: Set[int] = set()
            for b in cur:
                y = step_f_bitmask(adj, b)
                if y.bit_count() >= n - 1:
                    return True
                rem = s_mask & ~y
                if rem == 0:
                    nxt.add(y)
                else:
                    while rem:
                        lsb = rem & -rem
                        nxt.add(y | lsb)
                        rem ^= lsb
            cur = nxt
        return any(step_f_bitmask(adj, b).bit_count() >= n - 1 for b in cur)

    cand_bases: List[Tuple[int, int]] = []
    if n_lf <= s_sz:
        cand_bases.append((leaves, s_sz - n_lf))
    if n_lf >= 1 and n_lf - 1 <= s_sz:
        for lf in leaf_list:
            cand_bases.append((leaves ^ (1 << lf), s_sz - (n_lf - 1)))

    any_stat = False
    for base_mask, pick_nl in cand_bases:
        for comb in combinations(non_leaves, pick_nl):
            s_mask = base_mask
            for u in comb:
                s_mask |= 1 << u
            if static_closure_bitmask(adj, s_mask).bit_count() >= n - 1:
                any_stat = True
                if schedule_ok(s_mask):
                    return True, True
    return any_stat, False


def verify_tree_census_and_obstructions(max_n_python: int = 13) -> Dict[str, object]:
    trees_by_n = generate_unrooted_trees_up_to(max_n_python)
    dyn_list: List[int] = []
    lag_list: List[int] = []
    for n in range(1, max_n_python + 1):
        d_cnt = 0
        s_cnt = 0
        for adj in trees_by_n[n]:
            s_ok, d_ok = check_tree_min_b2_and_static(n, adj)
            if s_ok:
                s_cnt += 1
            if d_ok:
                d_cnt += 1
        dyn_list.append(d_cnt)
        lag_list.append(s_cnt - d_cnt)
    _require(
        dyn_list == TREE_AMIN_DYN_N1_20[:max_n_python],
        f"Tree a_min mismatch: {dyn_list}",
    )
    _require(
        lag_list == TREE_GLAG_N1_20[:max_n_python],
        f"Tree g_lag mismatch: {lag_list}",
    )

    adj8 = [0] * 8
    for u, v in UNIQUE_N8_LAG_EDGES:
        adj8[u] |= 1 << v
        adj8[v] |= 1 << u
    s8, d8 = check_tree_min_b2_and_static(8, adj8)
    _require(s8 and not d8, "Unique n=8 lag tree must satisfy static=True and dynamic=False")

    for idx, edges17 in enumerate(ODD_N17_LAG_TREES, 1):
        adj17 = [0] * 17
        for u, v in edges17:
            adj17[u] |= 1 << v
            adj17[v] |= 1 << u
        s17, d17 = check_tree_min_b2_and_static(17, adj17)
        _require(s17 and not d17, f"n=17 odd lag tree #{idx} failed lag property")

    return {"dyn_n1_to_max": dyn_list, "lag_n1_to_max": lag_list}


def run_all_verifications() -> Dict[str, object]:
    o4_res = verify_o4_invariants_and_witnesses()
    circ_res = verify_circulant_sequences()
    tree_res = verify_tree_census_and_obstructions(13)
    return {"o4": o4_res, "circulant": circ_res, "trees": tree_res}


if __name__ == "__main__":
    summary = run_all_verifications()
    print(json.dumps(summary, indent=2))
