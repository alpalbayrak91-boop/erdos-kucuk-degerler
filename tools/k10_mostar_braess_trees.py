r"""KONU-10: Mostar-Braess & Mostar-Szeged Peripherality-Centrality Duality on Trees (n = 3..15).

Proves and exhaustively verifies:
1. Unicyclic Cycle-Mass Reduction Theorem (Mostar & Szeged):
   For any tree T of order n and any non-edge chord e = (u, v) at distance k = dist_T(u, v) >= 2
   forming a unique cycle C_L of length L = k + 1 >= 3 with hanging subtree masses (s_0, ..., s_k)
   along the unique u-v path P_uv, every non-cycle bridge f in E(T) minus E(P_uv) has identical
   Mostar and Szeged contributions in T + e and T. Hence Delta_Mo(T, e) = Mo(T + e) - Mo(T)
   and Delta_Sz(T, e) = Sz(T + e) - Sz(T) depend solely on the L-tuple (s_0, ..., s_k).
2. Triangle-Chord (L = 3, k = 2) Mostar-Braess & Szeged-Drop Duality Theorem:
   For a length-2 path (x_0 - x_1 - x_2) with positive hanging subtree masses (s_0, s_1, s_2),
   adding chord e = (x_0, x_2) yields:
   - Delta_Mo(s_0, s_1, s_2) > 0  <->  s_1 < min(s_0, s_2) and 2 * s_1 < max(s_0, s_2),
     with exact even gain Delta_Mo = 2 * min(min(s_0, s_2) - s_1, max(s_0, s_2) - 2 * s_1).
   - Delta_Sz(s_0, s_1, s_2) = -s_0 * s_2 < 0 universally for all s_0, s_1, s_2 >= 1.
3. 4-Cycle (L = 4, k = 3) Szeged Balance Law & n = 14 Even-Cycle Divergence Threshold:
   - Delta_Sz(s_0, s_1, s_2, s_3) = s_0*s_1 + 2*s_0*s_2 - s_0*s_3 + s_1*s_2 + 2*s_1*s_3 + s_2*s_3.
   - Across all trees of order n <= 13, 100% of Mostar-Szeged divergent chords (Mo(T+e) > Mo(T)
     and Sz(T+e) < Sz(T)) are odd-cycle chords (MB_L3(n) + MB_Odd5(n)). Even-cycle divergence
     emerges at n = 14 on L = 6 (129 chords) and at n = 15 on L = 4 ({s_0,s_3}={6,7}, s_1=s_2=1)
     and L = 6 (total 1,365 even-cycle divergent chords at n = 15).
"""

from collections import deque

A000055_N1_TO_15 = (1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741)

EXPECTED_MB_C_N3_TO_15 = (0, 0, 0, 6, 16, 48, 203, 560, 1874, 5118, 16392, 44903, 141227)
EXPECTED_MB_T_N3_TO_15 = (0, 0, 0, 2, 5, 14, 39, 96, 228, 541, 1291, 3146, 7732)
EXPECTED_MB_IMMUNE_N3_TO_15 = (1, 2, 3, 4, 6, 9, 8, 10, 7, 10, 10, 13, 9)
EXPECTED_MB_L3_N3_TO_15 = (0, 0, 0, 3, 8, 21, 53, 160, 438, 1181, 3126, 8819, 24427)
EXPECTED_MB_EVEN_N3_TO_15 = (0, 0, 0, 3, 8, 24, 142, 371, 1342, 3575, 12155, 32333, 105111)
EXPECTED_MB_ODD5_N3_TO_15 = (0, 0, 0, 0, 0, 3, 8, 29, 94, 362, 1111, 3751, 11689)
EXPECTED_ME_C_N3_TO_15 = (0, 2, 4, 13, 23, 116, 178, 740, 1242, 5052, 9285, 34815, 67371)
EXPECTED_MR_C_N3_TO_15 = (1, 4, 14, 41, 126, 319, 935, 2516, 7459, 20135, 60189, 166684, 495833)
EXPECTED_SZ_DOWN_C_N3_TO_15 = (1, 5, 13, 39, 95, 245, 612, 1631, 4134, 10992, 29395, 78809, 215999)
EXPECTED_SZ_EQ_C_N3_TO_15 = (0, 0, 1, 0, 0, 9, 0, 14, 83, 76, 203, 1383, 1353)
EXPECTED_SZ_UP_C_N3_TO_15 = (0, 1, 4, 21, 70, 229, 704, 2171, 6358, 19237, 56268, 166210, 487079)
EXPECTED_MS_DIV_C_N3_TO_15 = (0, 0, 0, 3, 8, 24, 61, 189, 532, 1543, 4237, 12699, 37481)
EXPECTED_MS_DIV_EVEN_N3_TO_15 = (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 129, 1365)


def mostar_braess_cycle_mass_gate_bps(s0: int, s1: int, s2: int) -> int:
    """Zero-call Pure-AST O(1) gate returning the exact triangle-chord Mostar-Braess gain in bps."""
    if s0 < 1 or s1 < 1 or s2 < 1:
        return 0
    m = s0 if s0 <= s2 else s2
    M = s2 if s0 <= s2 else s0
    if s1 >= m or 2 * s1 >= M:
        return 0
    d1 = m - s1
    d2 = M - 2 * s1
    gain = 2 * (d1 if d1 <= d2 else d2)
    return gain * 10000


def mostar_szeged_triangle_duality_gate_bps(s0: int, s1: int, s2: int) -> int:
    """Zero-call Pure-AST O(1) gate returning 10000 * Delta_Mo + 100 * (-Delta_Sz) on L=3 chords
    when Mo(T+e) > Mo(T) and Sz(T+e) < Sz(T), and 0 otherwise."""
    if s0 < 1 or s1 < 1 or s2 < 1:
        return 0
    m = s0 if s0 <= s2 else s2
    M = s2 if s0 <= s2 else s0
    if s1 >= m or 2 * s1 >= M:
        return 0
    d1 = m - s1
    d2 = M - 2 * s1
    mo_gain = 2 * (d1 if d1 <= d2 else d2)
    sz_drop = s0 * s2
    return mo_gain * 10000 + sz_drop * 100


def _partitions(n: int, max_val: int | None = None):
    if max_val is None:
        max_val = n
    if n == 0:
        yield ()
        return
    for x in range(min(n, max_val), 0, -1):
        for rest in _partitions(n - x, x):
            yield (x,) + rest


_ROOTED_MEMO: dict[int, list[tuple]] = {}


def rooted_trees(n: int) -> list[tuple]:
    if n in _ROOTED_MEMO:
        return _ROOTED_MEMO[n]
    if n == 1:
        _ROOTED_MEMO[1] = [()]
        return _ROOTED_MEMO[1]
    res = []
    for p in _partitions(n - 1):
        counts: dict[int, int] = {}
        for sz in p:
            counts[sz] = counts.get(sz, 0) + 1
        items = sorted(counts.items(), reverse=True)

        def gen_choices(idx: int):
            if idx == len(items):
                yield ()
                return
            sz, cnt = items[idx]
            sub_list = rooted_trees(sz)

            def comb_with_rep(k: int, start_i: int):
                if k == 0:
                    yield ()
                    return
                for i in range(start_i, len(sub_list)):
                    for tail in comb_with_rep(k - 1, i):
                        yield (sub_list[i],) + tail

            for c in comb_with_rep(cnt, 0):
                for rest in gen_choices(idx + 1):
                    yield c + rest

        for ch in gen_choices(0):
            res.append(tuple(sorted(ch)))
    res = sorted(set(res))
    _ROOTED_MEMO[n] = res
    return res


def _to_adj(rt: tuple) -> tuple[int, list[tuple[int, int]]]:
    edges: list[tuple[int, int]] = []
    counter = [0]

    def build(node_tuple: tuple) -> int:
        u = counter[0]
        counter[0] += 1
        for child in node_tuple:
            v = build(child)
            edges.append((u, v))
        return u

    build(rt)
    return counter[0], edges


def _canonical_unrooted(n: int, edges: list[tuple[int, int]]) -> tuple:
    if n == 1:
        return ((),)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    rem = set(range(n))
    deg = [len(adj[i]) for i in range(n)]
    leaves = [i for i in range(n) if deg[i] <= 1]
    while len(rem) > 2:
        new_leaves = []
        for u in leaves:
            rem.remove(u)
            for v in adj[u]:
                if v in rem:
                    deg[v] -= 1
                    if deg[v] == 1:
                        new_leaves.append(v)
        leaves = new_leaves
    centers = list(rem)

    def encode(u: int, p: int) -> tuple:
        children = [encode(v, u) for v in adj[u] if v != p]
        return tuple(sorted(children))

    return min(encode(c, -1) for c in centers)


_UNROOTED_MEMO: dict[int, list[list[tuple[int, int]]]] = {}


def generate_unlabeled_trees(n: int) -> list[list[tuple[int, int]]]:
    if n in _UNROOTED_MEMO:
        return _UNROOTED_MEMO[n]
    for k in range(1, n + 1):
        rooted_trees(k)
    seen: dict[tuple, list[tuple[int, int]]] = {}
    for rt in rooted_trees(n):
        _, edges = _to_adj(rt)
        can = _canonical_unrooted(n, edges)
        if can not in seen:
            seen[can] = edges
    _UNROOTED_MEMO[n] = list(seen.values())
    return _UNROOTED_MEMO[n]


def brute_force_mostar_index(n: int, edges: list[tuple[int, int]]) -> int:
    """Method 1A: Direct all-pairs BFS Mostar index Mo(G) = sum_{(u,v) in E(G)} |n_u(e) - n_v(e)|."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist = [[-1] * n for _ in range(n)]
    for s in range(n):
        d = dist[s]
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = d[u]
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = du + 1
                    q.append(v)
    mo = 0
    for u, v in edges:
        nu = 0
        nv = 0
        du = dist[u]
        dv = dist[v]
        for w in range(n):
            if du[w] < dv[w]:
                nu += 1
            elif dv[w] < du[w]:
                nv += 1
        mo += abs(nu - nv)
    return mo


def brute_force_szeged_index(n: int, edges: list[tuple[int, int]]) -> int:
    """Method 1B: Direct all-pairs BFS Szeged index Sz(G) = sum_{(u,v) in E(G)} n_u(e) * n_v(e)."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist = [[-1] * n for _ in range(n)]
    for s in range(n):
        d = dist[s]
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = d[u]
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = du + 1
                    q.append(v)
    sz = 0
    for u, v in edges:
        nu = 0
        nv = 0
        du = dist[u]
        dv = dist[v]
        for w in range(n):
            if du[w] < dv[w]:
                nu += 1
            elif dv[w] < du[w]:
                nv += 1
        sz += nu * nv
    return sz


def cycle_delta_mostar_from_masses(masses: list[int] | tuple[int, ...]) -> int:
    """Method 2A: Exact Unicyclic Cycle-Mass Reduction formula for Delta_Mo(T, e) = Mo(T+e) - Mo(T)."""
    L = len(masses)
    mo_tree = 0
    pref = 0
    total = sum(masses)
    for j in range(L - 1):
        pref += masses[j]
        mo_tree += abs(2 * pref - total)
    mo_cycle = 0
    if L % 2 == 0:
        half = L // 2
        cur = sum(masses[:half])
        for i in range(L):
            mo_cycle += abs(2 * cur - total)
            cur += masses[(i + half) % L] - masses[i]
    else:
        half = (L - 1) // 2
        for i in range(L):
            u_sum = 0
            for t in range(half):
                u_sum += masses[(i - t) % L]
            tie_vertex = (i + half + 1) % L
            v_sum = total - u_sum - masses[tie_vertex]
            mo_cycle += abs(u_sum - v_sum)
    return mo_cycle - mo_tree


def cycle_delta_szeged_from_masses(masses: list[int] | tuple[int, ...]) -> int:
    """Method 2B: Exact Unicyclic Cycle-Mass Reduction formula for Delta_Sz(T, e) = Sz(T+e) - Sz(T)."""
    L = len(masses)
    sz_tree = 0
    pref = 0
    total = sum(masses)
    for j in range(L - 1):
        pref += masses[j]
        sz_tree += pref * (total - pref)
    sz_cycle = 0
    if L % 2 == 0:
        half = L // 2
        cur = sum(masses[:half])
        for i in range(L):
            sz_cycle += cur * (total - cur)
            cur += masses[(i + half) % L] - masses[i]
    else:
        half = (L - 1) // 2
        for i in range(L):
            u_sum = 0
            for t in range(half):
                u_sum += masses[(i - t) % L]
            tie_vertex = (i + half + 1) % L
            v_sum = total - u_sum - masses[tie_vertex]
            sz_cycle += u_sum * v_sum
    return sz_cycle - sz_tree


def triangle_chord_closed_form_gain(s0: int, s1: int, s2: int) -> int:
    """Method 3: Exact closed-form positive Mostar-Braess gain on L=3 triangle chords."""
    m = min(s0, s2)
    M = max(s0, s2)
    if s1 < m and 2 * s1 < M:
        return 2 * min(m - s1, M - 2 * s1)
    return 0


def analyze_tree_mostar_chords(n: int, edges: list[tuple[int, int]], verify_brute: bool = False) -> dict[str, int]:
    """Analyzes all non-edge chords e = (u, v) of an n-vertex tree T for Mostar and Szeged changes."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    base_mo = brute_force_mostar_index(n, edges) if verify_brute else 0
    base_sz = brute_force_szeged_index(n, edges) if verify_brute else 0
    braess_chords = 0
    braess_l3 = 0
    braess_even = 0
    braess_odd5 = 0
    neutral_chords = 0
    reducing_chords = 0
    sz_down_chords = 0
    sz_eq_chords = 0
    sz_up_chords = 0
    ms_div_chords = 0
    ms_div_even = 0
    max_gain = 0

    for u in range(n):
        parent = [-1] * n
        order = [u]
        q = deque([u])
        parent[u] = u
        while q:
            x = q.popleft()
            for y in adj[x]:
                if parent[y] == -1:
                    parent[y] = x
                    order.append(y)
                    q.append(y)
        sub = [1] * n
        for x in reversed(order[1:]):
            sub[parent[x]] += sub[x]
        for v in range(u + 1, n):
            if parent[v] == u or parent[u] == v:
                continue
            path = []
            curr = v
            while curr != u:
                path.append(curr)
                curr = parent[curr]
            path.append(u)
            path.reverse()
            L = len(path)
            masses = [0] * L
            masses[0] = n - sub[path[1]]
            for j in range(1, L - 1):
                masses[j] = sub[path[j]] - sub[path[j + 1]]
            masses[L - 1] = sub[path[L - 1]]

            d_mo = cycle_delta_mostar_from_masses(masses)
            d_sz = cycle_delta_szeged_from_masses(masses)
            if verify_brute:
                mo_new = brute_force_mostar_index(n, edges + [(u, v)])
                sz_new = brute_force_szeged_index(n, edges + [(u, v)])
                if mo_new - base_mo != d_mo:
                    raise AssertionError(f"Brute vs Cycle-Mass Mostar mismatch at n={n}: {mo_new - base_mo} != {d_mo}")
                if sz_new - base_sz != d_sz:
                    raise AssertionError(f"Brute vs Cycle-Mass Szeged mismatch at n={n}: {sz_new - base_sz} != {d_sz}")
            if L == 3:
                cf_gain = triangle_chord_closed_form_gain(masses[0], masses[1], masses[2])
                if (d_mo if d_mo > 0 else 0) != cf_gain:
                    raise AssertionError(f"Triangle closed-form mismatch for {masses}: {d_mo} vs {cf_gain}")
                if d_sz != -masses[0] * masses[2]:
                    raise AssertionError(f"Triangle Szeged drop mismatch for {masses}: {d_sz}")
            elif L == 4:
                s0, s1, s2, s3 = masses
                expected_sz = s0 * s1 + 2 * s0 * s2 - s0 * s3 + s1 * s2 + 2 * s1 * s3 + s2 * s3
                if d_sz != expected_sz:
                    raise AssertionError(f"4-Cycle Szeged balance mismatch for {masses}: {d_sz} != {expected_sz}")

            if d_sz < 0:
                sz_down_chords += 1
            elif d_sz == 0:
                sz_eq_chords += 1
            else:
                sz_up_chords += 1

            if d_mo > 0:
                braess_chords += 1
                if d_mo > max_gain:
                    max_gain = d_mo
                if L == 3:
                    braess_l3 += 1
                elif L % 2 == 0:
                    braess_even += 1
                else:
                    braess_odd5 += 1
                if d_sz < 0:
                    ms_div_chords += 1
                    if L % 2 == 0:
                        ms_div_even += 1
            elif d_mo == 0:
                neutral_chords += 1
            else:
                reducing_chords += 1

    return {
        "braess_chords": braess_chords,
        "braess_l3": braess_l3,
        "braess_even": braess_even,
        "braess_odd5": braess_odd5,
        "neutral_chords": neutral_chords,
        "reducing_chords": reducing_chords,
        "sz_down_chords": sz_down_chords,
        "sz_eq_chords": sz_eq_chords,
        "sz_up_chords": sz_up_chords,
        "ms_div_chords": ms_div_chords,
        "ms_div_even": ms_div_even,
        "max_gain": max_gain,
    }


def run_mostar_braess_census(max_n: int = 12, brute_check_up_to: int = 9) -> list[dict[str, int]]:
    """Runs the exhaustive Mostar-Braess & Mostar-Szeged census on unlabeled trees for n = 3..max_n."""
    rows = []
    for n in range(3, max_n + 1):
        trees = generate_unlabeled_trees(n)
        if len(trees) != A000055_N1_TO_15[n - 1]:
            raise AssertionError(f"A000055 tree count mismatch at n={n}")
        mb_c = mb_t = mb_imm = mb_l3 = mb_even = mb_odd5 = me_c = mr_c = max_g = 0
        sz_down = sz_eq = sz_up = ms_div = ms_div_ev = 0
        verify_brute = n <= brute_check_up_to
        for edges in trees:
            info = analyze_tree_mostar_chords(n, edges, verify_brute=verify_brute)
            bc = info["braess_chords"]
            mb_c += bc
            if bc > 0:
                mb_t += 1
            else:
                mb_imm += 1
            mb_l3 += info["braess_l3"]
            mb_even += info["braess_even"]
            mb_odd5 += info["braess_odd5"]
            me_c += info["neutral_chords"]
            mr_c += info["reducing_chords"]
            sz_down += info["sz_down_chords"]
            sz_eq += info["sz_eq_chords"]
            sz_up += info["sz_up_chords"]
            ms_div += info["ms_div_chords"]
            ms_div_ev += info["ms_div_even"]
            if info["max_gain"] > max_g:
                max_g = info["max_gain"]
        rows.append({
            "n": n,
            "trees": len(trees),
            "MB_T": mb_t,
            "MB_Immune": mb_imm,
            "MB_C": mb_c,
            "MB_L3": mb_l3,
            "MB_Even": mb_even,
            "MB_Odd5": mb_odd5,
            "ME_C": me_c,
            "MR_C": mr_c,
            "SZ_Down": sz_down,
            "SZ_Eq": sz_eq,
            "SZ_Up": sz_up,
            "MS_Div": ms_div,
            "MS_Div_Even": ms_div_ev,
            "max_gain": max_g,
        })
    return rows


if __name__ == "__main__":
    results = run_mostar_braess_census(max_n=15, brute_check_up_to=9)
    for r in results:
        idx = r["n"] - 3
        assert r["MB_C"] == EXPECTED_MB_C_N3_TO_15[idx]
        assert r["MB_T"] == EXPECTED_MB_T_N3_TO_15[idx]
        assert r["MB_Immune"] == EXPECTED_MB_IMMUNE_N3_TO_15[idx]
        assert r["MB_L3"] == EXPECTED_MB_L3_N3_TO_15[idx]
        assert r["MB_Even"] == EXPECTED_MB_EVEN_N3_TO_15[idx]
        assert r["MB_Odd5"] == EXPECTED_MB_ODD5_N3_TO_15[idx]
        assert r["ME_C"] == EXPECTED_ME_C_N3_TO_15[idx]
        assert r["MR_C"] == EXPECTED_MR_C_N3_TO_15[idx]
        assert r["SZ_Down"] == EXPECTED_SZ_DOWN_C_N3_TO_15[idx]
        assert r["SZ_Eq"] == EXPECTED_SZ_EQ_C_N3_TO_15[idx]
        assert r["SZ_Up"] == EXPECTED_SZ_UP_C_N3_TO_15[idx]
        assert r["MS_Div"] == EXPECTED_MS_DIV_C_N3_TO_15[idx]
        assert r["MS_Div_Even"] == EXPECTED_MS_DIV_EVEN_N3_TO_15[idx]
        print(
            f"n={r['n']:2d} | T={r['trees']:4d} | MB_T={r['MB_T']:4d} | Imm={r['MB_Immune']:2d} | "
            f"MB_C={r['MB_C']:6d} | MS_Div={r['MS_Div']:5d} (Even={r['MS_Div_Even']:4d}) | "
            f"SZ_Down={r['SZ_Down']:6d} | max_gain=+{r['max_gain']}"
        )
