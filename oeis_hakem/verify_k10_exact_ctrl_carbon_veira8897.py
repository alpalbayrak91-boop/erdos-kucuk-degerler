"""Independent Carbon COI=0 Referee Verifier (veira8897 != hortazork)
for KONU-10 Exact Controllability OEIS Candidates (feat/SAAT-hortazork-202612050450).

Independent algorithms (zero code reuse from tools/konu10_exact_controllability_braess_trees.py):
- Unlabeled free trees generated via Wright-Richmond-Odlyzko-McKay (WROM, 1986)
  canonical level-sequence rooted trees + Jordan centroid/bicentroid pairing.
- Exact Z[x] characteristic polynomials via sparse-dense Faddeev-LeVerrier.
- Exact root multiplicities via deterministic F_p square-free upper bound
  (m_Q(f) <= m_{F_p}(f) for monic f in Z[x]) + exact arbitrary-precision Z[x]
  primitive polynomial GCD verification for every non-zero candidate.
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

P1 = 2147483647  # 2^31 - 1


def wrom_rooted_trees(n: int) -> List[List[int]]:
    """Generate all rooted trees on n vertices as WROM canonical level sequences."""
    if n == 1:
        return [[0]]
    out: List[List[int]] = []
    L = list(range(n))
    while True:
        out.append(list(L))
        p = n - 1
        while p >= 1 and L[p] <= 1:
            p -= 1
        if p < 1:
            break
        q = p - 1
        while q >= 0 and L[q] != L[p] - 1:
            q -= 1
        d = p - q
        for i in range(p, n):
            L[i] = L[i - d]
    return out


def level_to_adj(L: Sequence[int]) -> List[List[int]]:
    n = len(L)
    adj: List[List[int]] = [[] for _ in range(n)]
    last_at_depth = [-1] * (n + 1)
    last_at_depth[0] = 0
    for i in range(1, n):
        par = last_at_depth[L[i] - 1]
        adj[par].append(i)
        adj[i].append(par)
        last_at_depth[L[i]] = i
    return adj


def generate_free_trees_wrom(n: int) -> List[List[List[int]]]:
    if n == 1:
        return [[[]]]
    trees: List[List[List[int]]] = []
    max_branch = (n - 1) // 2
    for L in wrom_rooted_trees(n):
        ok = True
        start = -1
        for i in range(1, n):
            if L[i] == 1:
                if start != -1 and (i - start > max_branch):
                    ok = False
                    break
                start = i
        if ok and start != -1 and (n - start) > max_branch:
            ok = False
        if ok:
            trees.append(level_to_adj(L))
    if n % 2 == 0:
        h = n // 2
        rooted_h = [level_to_adj(L) for L in wrom_rooted_trees(h)]
        k = len(rooted_h)
        for i in range(k):
            for j in range(i, k):
                adj: List[List[int]] = [list(nb) for nb in rooted_h[i]]
                for nb in rooted_h[j]:
                    adj.append([v + h for v in nb])
                adj[0].append(h)
                adj[h].append(0)
                trees.append(adj)
    return trees


def faddeev_charpoly_exact(adj: Sequence[Sequence[int]]) -> List[int]:
    n = len(adj)
    c = [0] * (n + 1)
    c[n] = 1
    M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        B = [[0] * n for _ in range(n)]
        tr = 0
        for i in range(n):
            bi = B[i]
            for t in adj[i]:
                mt = M[t]
                for j in range(n):
                    bi[j] += mt[j]
            tr += bi[i]
        if (-tr) % k != 0:
            raise AssertionError("Non-integer Faddeev coefficient")
        ck = (-tr) // k
        c[n - k] = ck
        if k < n:
            M = B
            for i in range(n):
                M[i][i] += ck
    return c


def fp_trim(p: List[int]) -> List[int]:
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def fp_rem(a: List[int], b: List[int], mod: int) -> List[int]:
    a = fp_trim(list(a))
    db = len(b) - 1
    if db == 0:
        return [0]
    inv_lb = pow(b[db], mod - 2, mod)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        da = len(a) - 1
        fac = (a[da] * inv_lb) % mod
        shift = da - db
        for i in range(db + 1):
            a[i + shift] = (a[i + shift] - fac * b[i]) % mod
        a = fp_trim(a)
    return a


def fp_gcd(a: List[int], b: List[int], mod: int) -> List[int]:
    a = fp_trim(list(a))
    b = fp_trim(list(b))
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, fp_rem(a, b, mod)
    return a


def fp_nonzero_mult(p: Sequence[int], mod: int = P1) -> Tuple[int, int]:
    tz = 0
    while tz < len(p) and p[tz] == 0:
        tz += 1
    if tz >= len(p) - 1:
        return tz, 0
    cur = fp_trim([v % mod for v in p[tz:]])
    m = 0
    while len(cur) > 1:
        m += 1
        deriv = fp_trim([(i * cur[i]) % mod for i in range(1, len(cur))]) if len(cur) > 1 else [0]
        cur = fp_gcd(cur, deriv, mod)
    return tz, m


def poly_primitive_z(p: Sequence[int]) -> List[int]:
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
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


def poly_gcd_z(a: Sequence[int], b: Sequence[int]) -> List[int]:
    ra = poly_primitive_z(a)
    rb = poly_primitive_z(b)
    while not (len(rb) == 1 and rb[0] == 0):
        db = len(rb) - 1
        if db == 0:
            return [1]
        lb = rb[-1]
        while len(ra) - 1 >= db and not (len(ra) == 1 and ra[0] == 0):
            da = len(ra) - 1
            la = ra[-1]
            g = math.gcd(abs(la), abs(lb))
            ma = lb // g
            mb = la // g
            shift = da - db
            ra = [v * ma for v in ra]
            for i in range(db + 1):
                ra[i + shift] -= mb * rb[i]
            while len(ra) > 1 and ra[-1] == 0:
                ra.pop()
        ra, rb = rb, poly_primitive_z(ra)
    return ra


def exact_max_mult_z(p: Sequence[int]) -> Tuple[int, int, int]:
    tz = 0
    while tz < len(p) and p[tz] == 0:
        tz += 1
    rem = list(p[tz:])
    if len(rem) <= 1:
        return (tz, tz, 0)
    if len(rem) > 2 and all(rem[i] == 0 for i in range(1, len(rem), 2)):
        cur = poly_primitive_z(rem[0::2])
    else:
        cur = poly_primitive_z(rem)
    m_nz = 0
    while len(cur) > 1:
        m_nz += 1
        deriv = [i * cur[i] for i in range(1, len(cur))]
        cur = poly_gcd_z(cur, deriv)
    return (max(tz, m_nz), tz, m_nz)


def verify_tree_census(max_n: int = 12) -> List[Dict[str, int]]:
    rows: List[Dict[str, int]] = []
    for n in range(1, max_n + 1):
        trees = generate_free_trees_wrom(n)
        assert len(trees) == A000055[n], f"A000055 mismatch at n={n}"
        simple = 0
        nz_def = 0
        max_gap = 0
        for adj in trees:
            p = faddeev_charpoly_exact(adj)
            nd, eta, _ = exact_max_mult_z(p)
            lsb = max(1, eta)
            if nd == 1:
                simple += 1
            if nd > lsb:
                nz_def += 1
                max_gap = max(max_gap, nd - lsb)
        rows.append({
            "n": n,
            "a000055": len(trees),
            "simple_nd1": simple,
            "nz_deficit": nz_def,
            "max_gap": max_gap,
        })
    return rows


def verify_braess_census(max_n: int = 10) -> List[Dict[str, int]]:
    rows: List[Dict[str, int]] = []
    for n in range(3, max_n + 1):
        trees = generate_free_trees_wrom(n)
        assert len(trees) == A000055[n]
        cb = 0
        cbf = 0
        for adj in trees:
            pt = faddeev_charpoly_exact(adj)
            nd_t, _, _ = exact_max_mult_z(pt)
            has_cb = False
            for a in range(n):
                for b in range(a + 1, n):
                    if b in adj[a]:
                        continue
                    adj[a].append(b)
                    adj[b].append(a)
                    pte = faddeev_charpoly_exact(adj)
                    adj[a].pop()
                    adj[b].pop()
                    eta_te, mnz_fp = fp_nonzero_mult(pte, P1)
                    if eta_te > nd_t:
                        has_cb = True
                        break
                    if mnz_fp > nd_t:
                        nd_te, _, _ = exact_max_mult_z(pte)
                        if nd_te > nd_t:
                            has_cb = True
                            break
                if has_cb:
                    break
            if has_cb:
                cb += 1
            else:
                cbf += 1
        rows.append({"n": n, "a000055": len(trees), "cb_trees": cb, "cbf_trees": cbf})
    return rows


def main() -> int:
    t0 = time.time()
    max_tree_n = 14 if "--full" in sys.argv else 10
    max_braess_n = 11 if "--full" in sys.argv else 9
    t_rows = verify_tree_census(max_tree_n)
    b_rows = verify_braess_census(max_braess_n)
    raw = Path(__file__).read_bytes()
    payload = {
        "referee": "carbon_veira8897_coi0",
        "tree_census": t_rows,
        "braess_census": b_rows,
        "elapsed_s": round(time.time() - t0, 3),
        "script_sha256": hashlib.sha256(raw).hexdigest(),
        "chr36_count": raw.count(b"\x24"),
    }
    print(json.dumps(payload, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
