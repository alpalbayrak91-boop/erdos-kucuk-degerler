"""Exact Controllability (Yuan et al., Nature Comm. 2013) on Unlabeled Trees:
Single-Driver Parity Sawtooth, Non-Zero Spectral Deficit over Structural
Controllability (LSB 2011), and Single-Chord Braess Paradox Census.

Zero external dependencies, zero floating-point arithmetic (exact Z[x]
characteristic polynomials via Tree-DP + Schwenk unicyclic formula, cross-
verified against Faddeev-LeVerrier, and exact root multiplicities via
primitive polynomial GCD depth).
"""

from __future__ import annotations

import hashlib
import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

A000055: Dict[int, int] = {
    1: 1, 2: 1, 3: 1, 4: 2, 5: 3, 6: 6, 7: 11, 8: 23,
    9: 47, 10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159,
    15: 7741, 16: 19320,
}

_ROOTED_CACHE: Dict[int, List[Tuple]] = {}
_RPOLY_CACHE: Dict[Tuple, Tuple[List[int], List[int]]] = {}


def rooted_trees(n: int) -> List[Tuple]:
    if n in _ROOTED_CACHE:
        return _ROOTED_CACHE[n]
    if n == 1:
        res = [()]
        _ROOTED_CACHE[1] = res
        return res
    res: List[Tuple] = []

    def build(rem: int, max_size: int, max_idx: int, cur: List[Tuple]) -> None:
        if rem == 0:
            res.append(tuple(cur))
            return
        hi = min(rem, max_size)
        for s in range(hi, 0, -1):
            ts = rooted_trees(s)
            start_i = max_idx if s == max_size else len(ts) - 1
            for i in range(start_i, -1, -1):
                cur.append(ts[i])
                build(rem - s, s, i, cur)
                cur.pop()

    build(n - 1, n - 1, len(rooted_trees(n - 1)) - 1, [])
    _ROOTED_CACHE[n] = res
    return res


def free_trees(n: int) -> List[Tuple]:
    if n == 1:
        return [()]
    res: List[Tuple] = []
    max_b = (n - 1) // 2

    def build(rem: int, max_size: int, max_idx: int, cur: List[Tuple]) -> None:
        if rem == 0:
            res.append(tuple(cur))
            return
        hi = min(rem, max_size)
        for s in range(hi, 0, -1):
            ts = rooted_trees(s)
            start_i = max_idx if s == max_size else len(ts) - 1
            for i in range(start_i, -1, -1):
                cur.append(ts[i])
                build(rem - s, s, i, cur)
                cur.pop()

    if max_b >= 1:
        build(n - 1, max_b, len(rooted_trees(max_b)) - 1, [])
    if n % 2 == 0:
        half = n // 2
        ts = rooted_trees(half)
        k = len(ts)
        for i in range(k):
            for j in range(i, k):
                res.append(("BICENTROID", ts[i], ts[j]))
    return res


def to_adj(tree_rep: Tuple) -> List[List[int]]:
    adj: List[List[int]] = []

    def add_rooted(node: Tuple, parent: int) -> int:
        u = len(adj)
        adj.append([])
        if parent != -1:
            adj[u].append(parent)
            adj[parent].append(u)
        for ch in node:
            add_rooted(ch, u)
        return u

    if isinstance(tree_rep, tuple) and len(tree_rep) == 3 and tree_rep[0] == "BICENTROID":
        u = add_rooted(tree_rep[1], -1)
        v = add_rooted(tree_rep[2], -1)
        adj[u].append(v)
        adj[v].append(u)
    else:
        add_rooted(tree_rep, -1)
    return adj


def poly_trim(p: List[int]) -> List[int]:
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a: Sequence[int], b: Sequence[int]) -> List[int]:
    n = max(len(a), len(b))
    c = [0] * n
    for i, v in enumerate(a):
        c[i] += v
    for i, v in enumerate(b):
        c[i] += v
    return poly_trim(c)


def poly_sub(a: Sequence[int], b: Sequence[int]) -> List[int]:
    n = max(len(a), len(b))
    c = [0] * n
    for i, v in enumerate(a):
        c[i] += v
    for i, v in enumerate(b):
        c[i] -= v
    return poly_trim(c)


def poly_mul(a: Sequence[int], b: Sequence[int]) -> List[int]:
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0):
        return [0]
    c = [0] * (len(a) + len(b) - 1)
    for i, va in enumerate(a):
        if va:
            for j, vb in enumerate(b):
                c[i + j] += va * vb
    return poly_trim(c)


def poly_deriv(p: Sequence[int]) -> List[int]:
    if len(p) <= 1:
        return [0]
    return poly_trim([i * p[i] for i in range(1, len(p))])


def poly_primitive(p: Sequence[int]) -> List[int]:
    q = poly_trim(list(p))
    if len(q) == 1 and q[0] == 0:
        return [0]
    g = 0
    for v in q:
        if v:
            g = math.gcd(g, abs(v))
            if g == 1:
                break
    if g > 1:
        q = [v // g for v in q]
    if q[-1] < 0:
        q = [-v for v in q]
    return q


def poly_pseudo_rem(a: Sequence[int], b: Sequence[int]) -> List[int]:
    ra = poly_trim(list(a))
    rb = poly_trim(list(b))
    db = len(rb) - 1
    if db == 0:
        return [0]
    lb = rb[-1]
    while len(ra) - 1 >= db and not (len(ra) == 1 and ra[0] == 0):
        da = len(ra) - 1
        la = ra[-1]
        g = math.gcd(abs(la), abs(lb))
        m_a = lb // g
        m_b = la // g
        shift = da - db
        ra = [v * m_a for v in ra]
        for i in range(db + 1):
            ra[i + shift] -= m_b * rb[i]
        ra = poly_trim(ra)
    return poly_primitive(ra)


def poly_gcd(a: Sequence[int], b: Sequence[int]) -> List[int]:
    ra = poly_primitive(a)
    rb = poly_primitive(b)
    while not (len(rb) == 1 and rb[0] == 0):
        r = poly_pseudo_rem(ra, rb)
        ra, rb = rb, r
    return ra


def max_root_mult(p: Sequence[int]) -> Tuple[int, int, int]:
    """Return exact (N_D_exact, eta_zero, max_nonzero_mult) for p in Z[x]."""
    q = poly_trim(list(p))
    if len(q) <= 1:
        return (0, 0, 0)
    tz = 0
    while tz < len(q) and q[tz] == 0:
        tz += 1
    rem = q[tz:]
    if len(rem) > 2 and all(rem[i] == 0 for i in range(1, len(rem), 2)):
        rem_half = rem[0::2]
        m_nz = 0
        cur = poly_primitive(rem_half)
        while len(cur) > 1:
            m_nz += 1
            cur = poly_gcd(cur, poly_deriv(cur))
        return (max(tz, m_nz), tz, m_nz)
    m_nz = 0
    cur = poly_primitive(rem)
    while len(cur) > 1:
        m_nz += 1
        cur = poly_gcd(cur, poly_deriv(cur))
    return (max(tz, m_nz), tz, m_nz)


def rooted_charpoly(node: Tuple) -> Tuple[List[int], List[int]]:
    if node in _RPOLY_CACHE:
        return _RPOLY_CACHE[node]
    if not node:
        res = ([0, 1], [1])
        _RPOLY_CACHE[node] = res
        return res
    k = len(node)
    ch_p = [rooted_charpoly(c) for c in node]
    pref: List[List[int]] = [[1]] * (k + 1)
    for i in range(k):
        pref[i + 1] = poly_mul(pref[i], ch_p[i][0])
    suff: List[List[int]] = [[1]] * (k + 1)
    for i in range(k - 1, -1, -1):
        suff[i] = poly_mul(suff[i + 1], ch_p[i][0])
    p_minus = pref[k]
    x_prod = [0] + p_minus
    sub_sum = [0]
    for i in range(k):
        term = poly_mul(poly_mul(pref[i], suff[i + 1]), ch_p[i][1])
        sub_sum = poly_add(sub_sum, term)
    res = (poly_sub(x_prod, sub_sum), p_minus)
    _RPOLY_CACHE[node] = res
    return res


def tree_charpoly_fast(tr: Tuple) -> List[int]:
    if isinstance(tr, tuple) and len(tr) == 3 and tr[0] == "BICENTROID":
        p1, q1 = rooted_charpoly(tr[1])
        p2, q2 = rooted_charpoly(tr[2])
        return poly_sub(poly_mul(p1, p2), poly_mul(q1, q2))
    return rooted_charpoly(tr)[0]


def forest_charpoly(adj: Sequence[Sequence[int]], banned_mask: int = 0) -> List[int]:
    n = len(adj)
    vis = [False] * n
    total = [1]
    for start in range(n):
        if ((banned_mask >> start) & 1) or vis[start]:
            continue
        order: List[int] = []
        parent: Dict[int, int] = {start: -1}
        stack = [start]
        vis[start] = True
        while stack:
            u = stack.pop()
            order.append(u)
            for w in adj[u]:
                if not ((banned_mask >> w) & 1) and not vis[w]:
                    vis[w] = True
                    parent[w] = u
                    stack.append(w)
        dp0: Dict[int, List[int]] = {}
        dp1: Dict[int, List[int]] = {}
        for u in reversed(order):
            ch = [w for w in adj[u] if not ((banned_mask >> w) & 1) and parent.get(w) == u]
            if not ch:
                dp0[u] = [0, 1]
                dp1[u] = [1]
            else:
                k = len(ch)
                pref: List[List[int]] = [[1]] * (k + 1)
                for i in range(k):
                    pref[i + 1] = poly_mul(pref[i], dp0[ch[i]])
                suff: List[List[int]] = [[1]] * (k + 1)
                for i in range(k - 1, -1, -1):
                    suff[i] = poly_mul(suff[i + 1], dp0[ch[i]])
                p_minus_u = pref[k]
                x_prod = [0] + p_minus_u
                sub_sum = [0]
                for i in range(k):
                    term = poly_mul(poly_mul(pref[i], suff[i + 1]), dp1[ch[i]])
                    sub_sum = poly_add(sub_sum, term)
                dp0[u] = poly_sub(x_prod, sub_sum)
                dp1[u] = p_minus_u
        total = poly_mul(total, dp0[start])
    return total


def path_mask(adj: Sequence[Sequence[int]], a: int, b: int) -> int:
    parent: Dict[int, int] = {a: -1}
    q = [a]
    idx = 0
    while idx < len(q):
        u = q[idx]
        idx += 1
        if u == b:
            break
        for w in adj[u]:
            if w not in parent:
                parent[w] = u
                q.append(w)
    mask = 0
    cur = b
    while cur != -1:
        mask |= 1 << cur
        cur = parent[cur]
    return mask


def unicyclic_charpoly_schwenk(adj: Sequence[Sequence[int]], p_tree: Sequence[int], a: int, b: int) -> List[int]:
    pm = path_mask(adj, a, b)
    p_ab = forest_charpoly(adj, (1 << a) | (1 << b))
    p_c = forest_charpoly(adj, pm)
    return poly_sub(poly_sub(p_tree, p_ab), [2 * v for v in p_c])


def faddeev_charpoly(adj: Sequence[Sequence[int]]) -> List[int]:
    n = len(adj)
    mat = [[0] * n for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            mat[u][v] = 1
    c = [0] * (n + 1)
    c[n] = 1
    m = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        b = [[sum(mat[i][t] * m[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(b[i][i] for i in range(n))
        if -tr % k != 0:
            raise AssertionError("Non-integer Faddeev coefficient")
        ck = -tr // k
        c[n - k] = ck
        m = [[b[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return poly_trim(c)


def verify_faddeev_parity(max_n: int = 8) -> Tuple[int, int]:
    ver_trees = 0
    ver_chords = 0
    for n in range(3, max_n + 1):
        for tr in free_trees(n):
            adj = to_adj(tr)
            p_t = forest_charpoly(adj, 0)
            p_f = faddeev_charpoly(adj)
            assert p_t == p_f, f"Tree parity mismatch at n={n}"
            assert p_t == tree_charpoly_fast(tr), f"Fast tree charpoly mismatch at n={n}"
            ver_trees += 1
            for a in range(n):
                for b in range(a + 1, n):
                    if b in adj[a]:
                        continue
                    p_te = unicyclic_charpoly_schwenk(adj, p_t, a, b)
                    adj2 = [list(nb) for nb in adj]
                    adj2[a].append(b)
                    adj2[b].append(a)
                    p_f2 = faddeev_charpoly(adj2)
                    assert p_te == p_f2, f"Unicyclic parity mismatch at n={n}, ({a},{b})"
                    ver_chords += 1
    return ver_trees, ver_chords


def subdivided_star_adj(k: int) -> List[List[int]]:
    """Build S_{2^k} on n = 2k + 1 vertices (center 0, k legs of length 2)."""
    n = 2 * k + 1
    adj: List[List[int]] = [[] for _ in range(n)]
    for leg in range(k):
        mid = 1 + 2 * leg
        leaf = 2 + 2 * leg
        adj[0].append(mid)
        adj[mid].append(0)
        adj[mid].append(leaf)
        adj[leaf].append(mid)
    return adj


def run_tree_census(max_n: int = 16) -> List[Dict[str, int]]:
    rows: List[Dict[str, int]] = []
    for n in range(1, max_n + 1):
        trs = free_trees(n)
        assert len(trs) == A000055[n]
        simple = 0
        nz_def = 0
        max_gap = 0
        for tr in trs:
            p_t = tree_charpoly_fast(tr)
            nd_t, eta_t, _ = max_root_mult(p_t)
            lsb_t = max(1, eta_t)
            if nd_t == 1:
                simple += 1
            if nd_t > lsb_t:
                nz_def += 1
                gap = nd_t - lsb_t
                if gap > max_gap:
                    max_gap = gap
        rows.append({
            "n": n,
            "a000055": len(trs),
            "simple_nd1": simple,
            "nz_deficit": nz_def,
            "max_gap_nd_minus_lsb": max_gap,
        })
    return rows


def run_braess_census(max_n: int = 13) -> List[Dict[str, int]]:
    rows: List[Dict[str, int]] = []
    for n in range(3, max_n + 1):
        trs = free_trees(n)
        assert len(trs) == A000055[n]
        cb = 0
        cbf = 0
        for tr in trs:
            adj = to_adj(tr)
            p_t = forest_charpoly(adj, 0)
            nd_t, _, _ = max_root_mult(p_t)
            has_cb = False
            for a in range(n):
                for b in range(a + 1, n):
                    if b in adj[a]:
                        continue
                    p_te = unicyclic_charpoly_schwenk(adj, p_t, a, b)
                    nd_te, _, _ = max_root_mult(p_te)
                    if nd_te > nd_t:
                        has_cb = True
                        break
                if has_cb:
                    break
            if has_cb:
                cb += 1
            else:
                cbf += 1
        rows.append({
            "n": n,
            "a000055": len(trs),
            "cb_trees": cb,
            "cbf_trees": cbf,
        })
    return rows


def verify_jump2_witness() -> Dict[str, object]:
    edges = [(0, 1), (0, 4), (1, 2), (1, 3), (4, 5), (5, 6)]
    n = 7
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    p_t = forest_charpoly(adj, 0)
    p_t_fad = faddeev_charpoly(adj)
    assert p_t == p_t_fad
    nd_t, eta_t, nz_t = max_root_mult(p_t)
    p_te = unicyclic_charpoly_schwenk(adj, p_t, 0, 6)
    adj2 = [list(nb) for nb in adj]
    adj2[0].append(6)
    adj2[6].append(0)
    p_te_fad = faddeev_charpoly(adj2)
    assert p_te == p_te_fad
    nd_te, eta_te, nz_te = max_root_mult(p_te)
    assert nd_t == 1 and eta_t == 1 and nz_t == 1
    assert nd_te == 3 and eta_te == 3
    return {
        "n": n,
        "edges": edges,
        "chord": [0, 6],
        "p_T": p_t,
        "p_Te": p_te,
        "N_D_T": nd_t,
        "N_D_Te": nd_te,
        "eta_T": eta_t,
        "eta_Te": eta_te,
        "delta_N_D": nd_te - nd_t,
    }


def main() -> int:
    t0 = time.time()
    full = "--full" in sys.argv
    ver_trees, ver_chords = verify_faddeev_parity(8)
    witness = verify_jump2_witness()
    star_checks = []
    for k in range(3, 9):
        adj = subdivided_star_adj(k)
        p_s = forest_charpoly(adj, 0)
        nd_s, eta_s, nz_s = max_root_mult(p_s)
        assert eta_s == 1 and nd_s == k - 1 and nz_s == k - 1
        star_checks.append({"k": k, "n": 2 * k + 1, "eta": eta_s, "N_D": nd_s, "deficit": nd_s - 1})
    tree_rows = run_tree_census(16 if full else 12)
    braess_rows = run_braess_census(13 if full else 10)
    payload = {
        "mode": "full" if full else "fast",
        "faddeev_parity": {"trees": ver_trees, "unicyclic": ver_chords, "mismatches": 0},
        "jump2_witness": witness,
        "subdivided_star_checks": star_checks,
        "tree_census": tree_rows,
        "braess_census": braess_rows,
        "elapsed_s": round(time.time() - t0, 3),
    }
    raw = Path(__file__).read_bytes()
    payload["script_sha256"] = hashlib.sha256(raw).hexdigest()
    payload["chr36_count"] = raw.count(b"\x24")
    print(json.dumps(payload, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
