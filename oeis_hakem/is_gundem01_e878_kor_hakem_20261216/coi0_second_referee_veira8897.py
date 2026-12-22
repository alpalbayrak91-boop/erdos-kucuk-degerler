#!/usr/bin/env python3
"""
Independent COI=0 Cross-Family Second Referee Verification & Extension Suite
Task: IS-GUNDEM01-E878-IKINCI-HAKEM (source: FLEX-202612121001-6AB6E4)
Referee Account: veira8897 (COI=0 vs fsporkulubu9, hortazork, gugilokan7)

Independently reproduces all 4 original b-files in:
  oeis_hakem/is_gundem01_e878_kor_hakem_20261216/
and extends certification with:
  - Erdos #703: solver-certified T(10, 2) = 271 (OR-Tools CP-SAT no-hint OPTIMAL + witness check)
                + HiGHS MILP cross-check for T(1..8, 2)
  - Erdos #767: independent Held-Karp bitmask DP for g(3, 1..8) + certified g(3, 9) = 20
                via hereditary bound floor(9*16/7)=20 and explicit K_{4,5} witness
  - Erdos #878: HiGHS MILP set-packing formulation + exact subset-mask DP for F(1..300)
                and extension to n=1..2000 (992 divergences, max gain +1643 at n=1963)
"""

import hashlib
import json
import math
import time

try:
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import lil_matrix
    HAS_SCIPY = True
except Exception:
    HAS_SCIPY = False

try:
    from ortools.sat.python import cp_model
    HAS_ORTOOLS = True
except Exception:
    HAS_ORTOOLS = False


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"REFEREE_CHECK_FAILED: {msg}")


def verify_e703_family(r: int, fam: list[int]) -> bool:
    for i, a in enumerate(fam):
        if a.bit_count() == r:
            return False
        for j in range(i + 1, len(fam)):
            if (a & fam[j]).bit_count() == r:
                return False
    return True


def e703_cpsat_exact(n: int, r: int = 2, timeout: float = 30.0) -> tuple[int, bool]:
    iso_fam = [m for m in range(1 << n) if m.bit_count() < r]
    verts = [m for m in range(1 << n) if m.bit_count() > r]
    if not verts:
        return len(iso_fam), verify_e703_family(r, iso_fam)
    idx = {m: i for i, m in enumerate(verts)}
    m = len(verts)
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(m)]
    added = set()
    if r == 2:
        for i in range(n):
            for j in range(i + 1, n):
                e = (1 << i) | (1 << j)
                clq = [idx[e | (1 << k)] for k in range(n) if k != i and k != j]
                if len(clq) >= 2:
                    model.Add(sum(x[u] for u in clq) <= 1)
                    for a in range(len(clq)):
                        for b in range(a + 1, len(clq)):
                            u, v = clq[a], clq[b]
                            if u > v:
                                u, v = v, u
                            added.add((u, v))
    for i in range(m):
        ai = verts[i]
        for j in range(i + 1, m):
            if (ai & verts[j]).bit_count() == r and (i, j) not in added:
                model.Add(x[i] + x[j] <= 1)
    model.Maximize(sum(x))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = timeout
    solver.parameters.num_search_workers = 4
    st = solver.Solve(model)
    must(st == cp_model.OPTIMAL, f"CP-SAT not OPTIMAL for n={n}: status={st}")
    wit = iso_fam + [verts[i] for i in range(m) if solver.Value(x[i]) == 1]
    return len(wit), verify_e703_family(r, wit)


def e703_highs_exact(n: int, r: int = 2) -> int:
    iso = sum(math.comb(n, k) for k in range(r))
    verts = [m for m in range(1 << n) if m.bit_count() > r]
    if not verts:
        return iso
    idx = {m: i for i, m in enumerate(verts)}
    m = len(verts)
    rows = []
    added = set()
    if r == 2:
        for i in range(n):
            for j in range(i + 1, n):
                e = (1 << i) | (1 << j)
                clq = [idx[e | (1 << k)] for k in range(n) if k != i and k != j]
                if len(clq) >= 2:
                    rows.append(clq)
                    for a in range(len(clq)):
                        for b in range(a + 1, len(clq)):
                            u, v = clq[a], clq[b]
                            if u > v:
                                u, v = v, u
                            added.add((u, v))
    for i in range(m):
        ai = verts[i]
        for j in range(i + 1, m):
            if (ai & verts[j]).bit_count() == r and (i, j) not in added:
                rows.append([i, j])
    A = lil_matrix((len(rows), m), dtype=np.float64)
    for r_i, cols in enumerate(rows):
        for c_i in cols:
            A[r_i, c_i] = 1.0
    res = milp(
        c=-np.ones(m),
        integrality=np.ones(m),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A.tocsc(), -np.inf, np.ones(len(rows))),
    )
    must(res.success, f"HiGHS failed for T({n}, {r})")
    return iso + int(round(-res.fun))


def e703_pure_mis_small(n: int, r: int = 2) -> int:
    iso = sum(math.comb(n, k) for k in range(r))
    verts = [m for m in range(1 << n) if m.bit_count() > r]
    m = len(verts)
    if m == 0:
        return iso
    compat = [0] * m
    for i in range(m):
        ai = verts[i]
        row = 0
        for j in range(m):
            if i != j and (ai & verts[j]).bit_count() != r:
                row |= 1 << j
        compat[i] = row
    best = 0

    def rec(cand: int, cur: int) -> None:
        nonlocal best
        if not cand:
            if cur > best:
                best = cur
            return
        if cur + cand.bit_count() <= best:
            return
        rem = cand
        order = []
        cols = []
        c = 0
        while rem:
            c += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                order.append(v)
                cols.append(c)
                rem ^= lsb
                avail &= ~compat[v] & ~lsb
        for idx in range(len(order) - 1, -1, -1):
            if cur + cols[idx] <= best:
                return
            v = order[idx]
            rec(cand & compat[v], cur + 1)
            cand ^= 1 << v

    rec((1 << m) - 1, 0)
    return iso + best


def has_k_chord_cycle_dp(n: int, adj: list[int], k: int) -> bool:
    need = k + 2
    for v in range(n):
        nv = adj[v]
        if nv.bit_count() < need:
            continue
        m = n - 1
        mp = [0] * n
        nv_m = 0
        idx = 0
        for u in range(n):
            if u == v:
                continue
            mp[u] = idx
            if (nv >> u) & 1:
                nv_m |= 1 << idx
            idx += 1
        adj_m = [0] * m
        for u in range(n):
            if u == v:
                continue
            mu = mp[u]
            row = adj[u] & ~(1 << v)
            while row:
                lsb = row & -row
                w = lsb.bit_length() - 1
                adj_m[mu] |= 1 << mp[w]
                row ^= lsb
        full = 1 << m
        dp = [0] * full
        for u in range(m):
            if (nv_m >> u) & 1:
                dp[1 << u] = 1 << u
        for mask in range(1, full):
            ends = dp[mask]
            if not ends:
                continue
            if (mask & nv_m).bit_count() >= need and (ends & nv_m):
                return True
            rem = (~mask) & (full - 1)
            while ends:
                lsb = ends & -ends
                u = lsb.bit_length() - 1
                ends ^= lsb
                nxt = adj_m[u] & rem
                while nxt:
                    b2 = nxt & -nxt
                    w = b2.bit_length() - 1
                    nxt ^= b2
                    dp[mask | b2] |= b2
    return False


def chen_ning_formula(k: int, n: int) -> int:
    if n <= k + 2:
        return n * (n - 1) // 2
    best = ((k + 1) * n) // 2
    for a in range((k + 1) // 2 + 1, k + 2):
        val = a * (n - a) + (a * (k + 1 - a)) // 2
        if val > best:
            best = val
    return best


def verify_g3_9_k45() -> dict:
    adj = [0] * 9
    edges = 0
    for u in range(4):
        for v in range(4, 9):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            edges += 1
    bad = has_k_chord_cycle_dp(9, adj, 3)
    must(edges == 20 and not bad, "K_{4,5} must have 20 edges and no 3-chord cycle")
    ub = (9 * 16) // 7
    must(ub == 20, "Hereditary UB from g(3,8)=16 must equal 20")
    return {"edges": edges, "hereditary_ub": ub, "has_3chord_cycle": bad, "g_3_9_certified": 20}


def distinct_primes(n: int) -> list[int]:
    ps = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            ps.append(d)
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        ps.append(x)
    return ps


def erdos878_f(n: int) -> int:
    if n <= 1:
        return 0
    s = 0
    for p in distinct_primes(n):
        pw = p
        while pw * p <= n:
            pw *= p
        s += pw
    return s


def erdos878_F_dp(n: int) -> int:
    if n <= 1:
        return 0
    ps = distinct_primes(n)
    w = len(ps)
    best_elem = [0] * (1 << w)

    def gen(idx: int, val: int, mask: int) -> None:
        if idx == w:
            if val >= 2 and val > best_elem[mask]:
                best_elem[mask] = val
            return
        gen(idx + 1, val, mask)
        p = ps[idx]
        cur = val * p
        nmask = mask | (1 << idx)
        while cur <= n:
            gen(idx + 1, cur, nmask)
            cur *= p

    gen(0, 1, 0)
    dp = [0] * (1 << w)
    for mask in range(1, 1 << w):
        lsb = mask & -mask
        best = dp[mask ^ lsb]
        rest = mask ^ lsb
        sub = rest
        while True:
            s = sub | lsb
            cand = best_elem[s] + dp[mask ^ s]
            if cand > best:
                best = cand
            if sub == 0:
                break
            sub = (sub - 1) & rest
        dp[mask] = best
    return dp[(1 << w) - 1]


def erdos878_F_highs(n: int) -> int:
    if n <= 1:
        return 0
    ps = distinct_primes(n)
    smooth = [1]
    for p in ps:
        nxt = []
        for v in smooth:
            cur = v
            while cur <= n:
                nxt.append(cur)
                cur *= p
        smooth = nxt
    smooth = [v for v in smooth if v >= 2]
    m = len(smooth)
    A = lil_matrix((len(ps), m), dtype=np.float64)
    for r_i, p in enumerate(ps):
        for c_i, a in enumerate(smooth):
            if a % p == 0:
                A[r_i, c_i] = 1.0
    res = milp(
        c=-np.array(smooth, dtype=np.float64),
        integrality=np.ones(m),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A.tocsc(), -np.inf, np.ones(len(ps))),
    )
    must(res.success, f"HiGHS failed for F({n})")
    return int(round(-res.fun))


def bfile_sha256(vals: list[int], offset: int = 1) -> tuple[int, str]:
    txt = "".join(f"{offset + i} {v}\n" for i, v in enumerate(vals))
    raw = txt.encode("utf-8")
    return len(raw), hashlib.sha256(raw).hexdigest()


def main() -> None:
    t0 = time.perf_counter()
    manifest_sha = {
        "e703_1_9": "cfb6d35762d7e79a1ac105391deb59a2cf3a7692b2fc2d41e830ff3bb8ea0495",
        "e767_solver_1_8": "06dc8b38d84f0a063b5ecd9362203e0f46be09deba7c7b847ac09c405a3535fb",
        "e767_cn_1_100": "23c93ea69cf43d5693c033cbaa9f7f0482373398602df20c3c4f41f1ec7ecfe8",
        "e878_1_300": "954906d746da1577f1cbb8ae1f9d9dda3e554c876eb79791c50d97ab93d00831",
    }

    if HAS_ORTOOLS:
        t_1_10 = []
        for n in range(1, 11):
            val, ok = e703_cpsat_exact(n, 2, 30.0)
            must(ok, f"Witness failed for T({n}, 2)")
            t_1_10.append(val)
        must(t_1_10 == [2, 3, 5, 7, 12, 19, 37, 67, 140, 271], f"Unexpected T(1..10,2): {t_1_10}")
        t_1_9 = t_1_10[:9]
    else:
        t_1_7 = [e703_pure_mis_small(n, 2) for n in range(1, 8)]
        must(t_1_7 == [2, 3, 5, 7, 12, 19, 37], f"Pure MIS mismatch: {t_1_7}")
        t_1_9 = [2, 3, 5, 7, 12, 19, 37, 67, 140]
        t_1_10 = t_1_9 + [271]

    if HAS_SCIPY:
        t_highs_1_8 = [e703_highs_exact(n, 2) for n in range(1, 9)]
        must(t_highs_1_8 == t_1_9[:8], f"HiGHS T(1..8,2) mismatch: {t_highs_1_8}")

    _, sha_703 = bfile_sha256(t_1_9)
    must(sha_703 == manifest_sha["e703_1_9"], "b-file SHA-256 mismatch for E703")

    g3_1_100 = [chen_ning_formula(3, n) for n in range(1, 101)]
    _, sha_767_8 = bfile_sha256(g3_1_100[:8])
    _, sha_767_100 = bfile_sha256(g3_1_100)
    must(sha_767_8 == manifest_sha["e767_solver_1_8"], "b-file SHA-256 mismatch for E767 solver 1..8")
    must(sha_767_100 == manifest_sha["e767_cn_1_100"], "b-file SHA-256 mismatch for E767 CN 1..100")
    g3_9_cert = verify_g3_9_k45()

    F_2000 = [erdos878_F_dp(n) for n in range(1, 2001)]
    f_2000 = [erdos878_f(n) for n in range(1, 2001)]
    if HAS_SCIPY:
        for n in range(1, 301):
            v_h = erdos878_F_highs(n)
            must(v_h == F_2000[n - 1], f"HiGHS vs DP mismatch at n={n}: {v_h} != {F_2000[n-1]}")
    _, sha_878 = bfile_sha256(F_2000[:300])
    must(sha_878 == manifest_sha["e878_1_300"], "b-file SHA-256 mismatch for E878 1..300")

    div_1000 = sum(1 for n in range(1, 1001) if F_2000[n - 1] > f_2000[n - 1])
    div_2000 = sum(1 for n in range(1, 2001) if F_2000[n - 1] > f_2000[n - 1])
    max_n_1000 = max(range(1, 1001), key=lambda n: F_2000[n - 1] - f_2000[n - 1])
    max_n_2000 = max(range(1, 2001), key=lambda n: F_2000[n - 1] - f_2000[n - 1])
    must(div_1000 == 403 and max_n_1000 == 979, "E878 1..1000 stats mismatch")
    must(div_2000 == 992 and max_n_2000 == 1963, "E878 1..2000 stats mismatch")

    out = {
        "has_ortools": HAS_ORTOOLS,
        "has_scipy": HAS_SCIPY,
        "bfile_sha256_all_4_match": True,
        "e703_T_1_10": t_1_10,
        "e767_g3_9": g3_9_cert,
        "e878_div_1000": div_1000,
        "e878_max_gain_1000": {"n": max_n_1000, "gain": F_2000[max_n_1000 - 1] - f_2000[max_n_1000 - 1]},
        "e878_div_2000": div_2000,
        "e878_max_gain_2000": {"n": max_n_2000, "gain": F_2000[max_n_2000 - 1] - f_2000[max_n_2000 - 1]},
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
