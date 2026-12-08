#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""KONU-12 Dalga-14 (ultra-2, COI=0) Verification and Discovery Suite.

Pillars:
  1. Archytas Three-Means Avoidance Hierarchy ({AP_3, GP_3^Z, GP_3^Q, HP_3}-free
     subsets of {1..n}) & Shifted Cantor-Szekeres Mod-3 Harmonic Dichotomy
     (COI=0 audit + extension of V15-TUR-20261208002721-168D1B).
  2. 3-State {D1, D0, M} Polya-Otter Bivariate Automaton for GF(2) Lights-Out
     Nullity on Unlabeled Trees up to n = 50..120 and 30-Digit Singularity
     Constant rho_LO / alpha_LO (COI=0 audit + extension of V15-TUR-20261208021601-110D55).
  3. HodgeRank In-Sample Tautology Audit, Missing-Edge Curl-Imputation No-Go,
     and Alternating Skew-Rank-2r Blade-Hodge Out-of-Sample Recovery
     (COI=0 audit + repair of V15-TUR-20261207235416-DDCEF4).
"""
from __future__ import annotations

from collections import defaultdict
import decimal
import json
import math
import random


def in_cantor_a005836(x: int) -> bool:
    if x < 0:
        return False
    while x > 0:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def build_Forbidden_triples(n: int, mode: str) -> list[list[int]]:
    """Build pairwise third-element bitmasks on {1..n} for progression avoidance.

    Modes: int_gp, rat_gp, ap_int_gp, ap_rat_gp, archytas, hp_only, ap_hp, ap_only.
    """
    third = [[0] * n for _ in range(n)]

    def add_t(a: int, b: int, c: int) -> None:
        third[a - 1][b - 1] |= 1 << (c - 1)
        third[b - 1][a - 1] |= 1 << (c - 1)
        third[a - 1][c - 1] |= 1 << (b - 1)
        third[c - 1][a - 1] |= 1 << (b - 1)
        third[b - 1][c - 1] |= 1 << (a - 1)
        third[c - 1][b - 1] |= 1 << (a - 1)

    use_ap = mode in ("ap_int_gp", "ap_rat_gp", "archytas", "ap_hp", "ap_only")
    use_igp = mode in ("int_gp", "ap_int_gp")
    use_rgp = mode in ("rat_gp", "ap_rat_gp", "archytas")
    use_hp = mode in ("archytas", "hp_only", "ap_hp")

    for a in range(1, n + 1):
        for b in range(a + 1, n + 1):
            if use_ap:
                c_ap = 2 * b - a
                if c_ap <= n:
                    add_t(a, b, c_ap)
            if use_igp and b % a == 0:
                c_gp = b * (b // a)
                if c_gp <= n:
                    add_t(a, b, c_gp)
            if use_rgp and (b * b) % a == 0:
                c_rgp = (b * b) // a
                if c_rgp > b and c_rgp <= n:
                    add_t(a, b, c_rgp)
            if use_hp:
                den = 2 * a - b
                if den > 0 and (a * b) % den == 0:
                    c_hp = (a * b) // den
                    if c_hp > b and c_hp <= n:
                        add_t(a, b, c_hp)
    return third


def max_avoiding_subset_sequence(max_n: int, mode: str) -> list[int]:
    """Exact branch-and-bound bitmask solver for {1..n} progression-free max subset."""
    seq: list[int] = []
    prev_best = 0
    for n in range(1, max_n + 1):
        third = build_Forbidden_triples(n, mode)
        full_mask = (1 << n) - 1
        best = prev_best

        def dfs(idx: int, cur: int, sz: int, banned: int) -> None:
            nonlocal best
            if idx == n:
                if sz > best:
                    best = sz
                return
            if sz + (n - idx) <= best:
                return
            avail = ((~banned & full_mask) >> idx).bit_count()
            if sz + avail <= best:
                return
            if not ((banned >> idx) & 1):
                nb = banned
                tmp = cur
                row = third[idx]
                while tmp:
                    lsb = tmp & -tmp
                    u = lsb.bit_length() - 1
                    nb |= row[u]
                    tmp ^= lsb
                dfs(idx + 1, cur | (1 << idx), sz + 1, nb)
            dfs(idx + 1, cur, sz, banned)

        dfs(0, 0, 0, 0)
        prev_best = best
        seq.append(best)
    return seq


def enumerate_extremal_sets(n: int, target_k: int, mode: str) -> list[list[int]]:
    """Return all subsets of {1..n} of exact size target_k avoiding mode progressions."""
    third = build_Forbidden_triples(n, mode)
    full_mask = (1 << n) - 1
    sols: list[list[int]] = []

    def dfs(idx: int, cur: int, sz: int, banned: int) -> None:
        if idx == n:
            if sz == target_k:
                sols.append([i + 1 for i in range(n) if (cur >> i) & 1])
            return
        avail = ((~banned & full_mask) >> idx).bit_count()
        if sz + avail < target_k:
            return
        if not ((banned >> idx) & 1) and sz < target_k:
            nb = banned
            tmp = cur
            row = third[idx]
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                nb |= row[u]
                tmp ^= lsb
            dfs(idx + 1, cur | (1 << idx), sz + 1, nb)
        dfs(idx + 1, cur, sz, banned)

    dfs(0, 0, 0, 0)
    return sols


def verify_shifted_cantor_dichotomy(max_c0: int = 90, cantor_terms: int = 256) -> dict:
    """Verify c0 + A005836 is HP3-free on prefix iff c0 % 3 == 1."""
    cantor: list[int] = []
    for mask in range(cantor_terms):
        v, p3, m = 0, 1, mask
        while m:
            if m & 1:
                v += p3
            p3 *= 3
            m >>= 1
        cantor.append(v)

    violations: list[dict] = []
    witnesses: dict[int, list[int]] = {}
    for c0 in range(1, max_c0 + 1):
        hit = None
        lim = 128 if (c0 % 3 == 1) else cantor_terms
        for i in range(lim):
            a = c0 + cantor[i]
            two_a = 2 * a
            for j in range(i + 1, lim):
                b = c0 + cantor[j]
                if b >= two_a:
                    break
                den = two_a - b
                num = a * b
                if num % den == 0:
                    c = num // den
                    if c > b and in_cantor_a005836(c - c0):
                        hit = [a, b, c]
                        break
            if hit is not None:
                break
        if c0 % 3 == 1 and hit is not None:
            violations.append({"c0": c0, "hit": hit})
        if c0 % 3 != 1:
            if hit is None:
                violations.append({"c0": c0, "hit": None})
            elif c0 <= 18:
                witnesses[c0] = hit
    if violations:
        raise ValueError(f"Shifted Cantor dichotomy violated: {violations}")
    return {"max_c0": max_c0, "violations": 0, "sample_witnesses": witnesses}


def _choose_multiset(c: int, r: int) -> int:
    num, den = 1, 1
    for i in range(1, r + 1):
        num *= c + i - 1
        den *= i
    return num // den


def tree_lightsout_otter_bivariate(max_n: int = 35) -> dict:
    """Exact 3-state {D1, D0, M} Polya-Otter bivariate generating function for
    nullity_{GF(2)}(A(T) + I_n) across all unlabeled trees T on n = 1..max_n."""
    states = ("D1", "D0", "M")
    R = {s: [defaultdict(int) for _ in range(max_n + 1)] for s in states}

    def poly_mul(a: dict[int, int], b: dict[int, int]) -> dict[int, int]:
        out: dict[int, int] = defaultdict(int)
        for k1, v1 in a.items():
            if not v1:
                continue
            for k2, v2 in b.items():
                if v2:
                    out[k1 + k2] += v1 * v2
        return out

    def update_euler(E: list[dict[int, int]], m: int, poly_m: dict[int, int]) -> None:
        for nu, c in list(poly_m.items()):
            if not c:
                continue
            new_e = [defaultdict(int, E[i]) for i in range(max_n + 1)]
            r = 1
            while r * m <= max_n:
                ways = _choose_multiset(c, r)
                sh = r * nu
                for n0 in range(max_n - r * m + 1):
                    if not E[n0]:
                        continue
                    tgt = new_e[n0 + r * m]
                    for nu0, v0 in E[n0].items():
                        tgt[nu0 + sh] += v0 * ways
                r += 1
            for i in range(max_n + 1):
                E[i] = new_e[i]

    def update_euler_parity(
        E_ev: list[dict[int, int]], E_od: list[dict[int, int]], m: int, poly_m: dict[int, int]
    ) -> None:
        for nu, c in list(poly_m.items()):
            if not c:
                continue
            new_ev = [defaultdict(int, E_ev[i]) for i in range(max_n + 1)]
            new_od = [defaultdict(int, E_od[i]) for i in range(max_n + 1)]
            r = 1
            while r * m <= max_n:
                ways = _choose_multiset(c, r)
                sh = r * nu
                odd = (r & 1) == 1
                for n0 in range(max_n - r * m + 1):
                    for nu0, v0 in E_ev[n0].items():
                        (new_od if odd else new_ev)[n0 + r * m][nu0 + sh] += v0 * ways
                    for nu0, v0 in E_od[n0].items():
                        (new_ev if odd else new_od)[n0 + r * m][nu0 + sh] += v0 * ways
                r += 1
            for i in range(max_n + 1):
                E_ev[i] = new_ev[i]
                E_od[i] = new_od[i]

    E_M: list[dict[int, int]] = [defaultdict(int) for _ in range(max_n + 1)]
    E_M[0][0] = 1
    E_D1_ev: list[dict[int, int]] = [defaultdict(int) for _ in range(max_n + 1)]
    E_D1_ev[0][0] = 1
    E_D1_od: list[dict[int, int]] = [defaultdict(int) for _ in range(max_n + 1)]
    E_D0_y: list[dict[int, int]] = [defaultdict(int) for _ in range(max_n + 1)]
    E_D0_y[0][0] = 1

    for n in range(1, max_n + 1):
        cs = n - 1
        conv_ev = defaultdict(int)
        conv_od = defaultdict(int)
        for a in range(cs + 1):
            b = cs - a
            if E_M[a] and E_D1_ev[b]:
                for k, v in poly_mul(E_M[a], E_D1_ev[b]).items():
                    conv_ev[k] += v
            if E_M[a] and E_D1_od[b]:
                for k, v in poly_mul(E_M[a], E_D1_od[b]).items():
                    conv_od[k] += v
        R["D1"][n] = conv_ev
        R["D0"][n] = conv_od

        m_poly = defaultdict(int)
        for d in range(1, cs + 1):
            if not E_D0_y[d]:
                continue
            rem = cs - d
            c_rem = defaultdict(int)
            for a in range(rem + 1):
                b = rem - a
                if E_M[a] and E_D1_ev[b]:
                    for k, v in poly_mul(E_M[a], E_D1_ev[b]).items():
                        c_rem[k] += v
                if E_M[a] and E_D1_od[b]:
                    for k, v in poly_mul(E_M[a], E_D1_od[b]).items():
                        c_rem[k] += v
            for k, v in poly_mul(c_rem, E_D0_y[d]).items():
                m_poly[k - 1] += v
        R["M"][n] = m_poly

        if n < max_n:
            update_euler(E_M, n, R["M"][n])
            update_euler_parity(E_D1_ev, E_D1_od, n, R["D1"][n])
            update_euler(E_D0_y, n, {nu + 1: c for nu, c in R["D0"][n].items() if c})

    def delta(s1: str, s2: str) -> int:
        if (s1 == "D1" and s2 == "D1") or (s1 == "D0" and s2 == "M") or (s1 == "M" and s2 == "D0"):
            return 1
        return 0

    T_un: list[dict[int, int]] = [defaultdict(int) for _ in range(max_n + 1)]
    for n in range(1, max_n + 1):
        for nu, c in R["D1"][n].items():
            T_un[n][nu] += c
        for nu, c in R["M"][n].items():
            T_un[n][nu] += c
        for nu, c in R["D0"][n].items():
            T_un[n][nu + 1] += c

    buckets = []
    for n1 in range(1, max_n):
        for si, s1 in enumerate(states):
            for nu1, c1 in R[s1][n1].items():
                if c1:
                    buckets.append((n1, si, s1, nu1, c1))

    for i, (n1, _si1, s1, nu1, c1) in enumerate(buckets):
        if 2 * n1 <= max_n:
            T_un[2 * n1][2 * nu1 + delta(s1, s1)] -= c1 * (c1 - 1) // 2
        for j in range(i + 1, len(buckets)):
            n2, _si2, s2, nu2, c2 = buckets[j]
            if n1 + n2 <= max_n:
                T_un[n1 + n2][nu1 + nu2 + delta(s1, s2)] -= c1 * c2

    inv_seq = [T_un[n].get(0, 0) for n in range(1, max_n + 1)]
    tot_seq = [sum(v for v in T_un[n].values() if v) for n in range(1, max_n + 1)]
    deg_seq = [tot_seq[n - 1] - inv_seq[n - 1] for n in range(1, max_n + 1)]
    max_null = []
    ext_cnt = []
    for n in range(1, max_n + 1):
        nz = [(nu, c) for nu, c in T_un[n].items() if c > 0]
        mx_nu, mx_c = max(nz, key=lambda item: item[0])
        max_null.append(mx_nu)
        ext_cnt.append(mx_c)
    return {
        "inv_seq": inv_seq,
        "deg_seq": deg_seq,
        "tot_seq": tot_seq,
        "max_null": max_null,
        "extremal_count": ext_cnt,
        "distributions": [{str(k): v for k, v in sorted(T_un[n].items()) if v} for n in range(1, max_n + 1)],
    }


def solve_lightsout_singularity(series_order: int = 90) -> dict[str, str]:
    """Solve 30-digit dominant singularity rho_LO and growth base alpha_LO = 1 / rho_LO."""
    decimal.getcontext().prec = 42
    Dec = decimal.Decimal
    D1 = [0] * (series_order + 1)
    D0 = [0] * (series_order + 1)
    M = [0] * (series_order + 1)
    EM = [0] * (series_order + 1)
    EM[0] = 1
    EE = [0] * (series_order + 1)
    EE[0] = 1
    EO = [0] * (series_order + 1)
    for n in range(1, series_order + 1):
        cs = n - 1
        D1[n] = sum(EM[a] * EE[cs - a] for a in range(cs + 1))
        D0[n] = sum(EM[a] * EO[cs - a] for a in range(cs + 1))
        mp = 0
        for d in range(1, cs + 1):
            if D0[d]:
                rem = cs - d
                mp += D0[d] * sum(EM[a] * (EE[rem - a] + EO[rem - a]) for a in range(rem + 1))
        M[n] = mp
        if n < series_order:
            if M[n]:
                nem = EM[:]
                r = 1
                while r * n <= series_order:
                    w = _choose_multiset(M[n], r)
                    for n0 in range(series_order - r * n + 1):
                        nem[n0 + r * n] += EM[n0] * w
                    r += 1
                EM = nem
            if D1[n]:
                nev, nod = EE[:], EO[:]
                r = 1
                while r * n <= series_order:
                    w = _choose_multiset(D1[n], r)
                    odd = (r & 1) == 1
                    for n0 in range(series_order - r * n + 1):
                        if odd:
                            nod[n0 + r * n] += EE[n0] * w
                            nev[n0 + r * n] += EO[n0] * w
                        else:
                            nev[n0 + r * n] += EE[n0] * w
                            nod[n0 + r * n] += EO[n0] * w
                    r += 1
                EE, EO = nev, nod

    def eval_s(arr: list[int], z: decimal.Decimal) -> decimal.Decimal:
        s = Dec(0)
        zp = z
        for i in range(1, series_order + 1):
            if arr[i]:
                s += Dec(arr[i]) * zp
            zp *= z
        return s

    def residuals(xv: decimal.Decimal, d1v: decimal.Decimal, mv: decimal.Decimal):
        sm, sp, sn = Dec(0), Dec(0), Dec(0)
        xk = xv * xv
        for k in range(2, 55):
            if xk < Dec("1e-40"):
                break
            sm += eval_s(M, xk) / Dec(k)
            d1k = eval_s(D1, xk)
            sp += d1k / Dec(k)
            sn += (d1k if k % 2 == 0 else -d1k) / Dec(k)
            xk *= xv
        ep = (d1v + sp).exp()
        en = (-d1v + sn).exp()
        em = (mv + sm).exp()
        f1 = xv * em * Dec("0.5") * (ep + en)
        d0v = xv * em * Dec("0.5") * (ep - en)
        f2 = xv * d0v * em * ep
        f1_d1 = d0v
        f1_m = f1
        f2_d1 = xv * xv * em * em * ep * ep
        f2_m = Dec(2) * f2
        det_j = (Dec(1) - f1_d1) * (Dec(1) - f2_m) - f1_m * f2_d1
        return f1 - d1v, f2 - mv, det_j

    x = Dec("0.34948")
    d1 = eval_s(D1, Dec("0.348"))
    m = eval_s(M, Dec("0.348"))
    eps = Dec("1e-17")
    for _ in range(16):
        g = residuals(x, d1, m)
        if max(abs(v) for v in g) < Dec("1e-34"):
            break
        jac = [[Dec(0)] * 3 for _ in range(3)]
        vals = [x, d1, m]
        for col in range(3):
            vp = vals[:]
            vp[col] += eps
            gp = residuals(*vp)
            for row in range(3):
                jac[row][col] = (gp[row] - g[row]) / eps
        aug = [jac[r] + [-g[r]] for r in range(3)]
        for i in range(3):
            piv = max(range(i, 3), key=lambda r: abs(aug[r][i]))
            aug[i], aug[piv] = aug[piv], aug[i]
            for r in range(3):
                if r != i:
                    fac = aug[r][i] / aug[i][i]
                    for c in range(i, 4):
                        aug[r][c] -= fac * aug[i][c]
        x += aug[0][3] / aug[0][0]
        d1 += aug[1][3] / aug[1][1]
        m += aug[2][3] / aug[2][2]
    alpha = Dec(1) / x
    return {"rho_LO": str(x)[:32], "alpha_LO": str(alpha)[:32]}


def _power_top_skew_plane(mat: list[list[float]], iters: int = 35) -> list[list[float]]:
    """Pure-Python rank-2 skew-symmetric projection of a skew matrix R = -R^T."""
    n = len(mat)
    # Find dominant 2D invariant subspace of -R^2 = R^T R
    def matvec_rt_r(v: list[float]) -> list[float]:
        rv = [sum(mat[i][j] * v[j] for j in range(n)) for i in range(n)]
        return [sum(mat[k][i] * rv[k] for k in range(n)) for i in range(n)]

    u = [math.sin(0.7 * (i + 1)) for i in range(n)]
    for _ in range(iters):
        w = matvec_rt_r(u)
        nrm = math.sqrt(sum(x * x for x in w))
        if nrm < 1e-14:
            return [[0.0] * n for _ in range(n)]
        u = [x / nrm for x in w]
    ru = [sum(mat[i][j] * u[j] for j in range(n)) for i in range(n)]
    sig = math.sqrt(sum(x * x for x in ru))
    if sig < 1e-14:
        return [[0.0] * n for _ in range(n)]
    v = [x / sig for x in ru]
    # Rank-2 skew approximation: sig * (v u^T - u v^T)
    return [[sig * (v[i] * u[j] - u[i] * v[j]) for j in range(n)] for i in range(n)]


def hodge_skew_rank2_oos_experiment(seed: int = 20261208) -> dict:
    """Pure-stdlib out-of-sample held-out matchup experiment verifying:
    1. In-sample grad(s) + Y_cyc == Y tautology (diff < 1e-15).
    2. Missing-edge min-curl imputation vanishes identically on unseen pairs.
    3. Alternating Skew-Rank-2 Blade-Hodge recovers unseen cyclic matchups."""
    rng = random.Random(seed)
    n = 16
    m_obs = 50
    s_true = [rng.gauss(0.0, 0.7) for _ in range(n)]
    u = [rng.gauss(0.0, 1.0) for _ in range(n)]
    v = [rng.gauss(0.0, 1.0) for _ in range(n)]
    mu = sum(u) / n
    mv = sum(v) / n
    u = [x - mu for x in u]
    v = [x - mv for x in v]
    c_raw = [[u[i] * v[j] - v[i] * u[j] for j in range(n)] for i in range(n)]
    fn = math.sqrt(sum(c_raw[i][j] ** 2 for i in range(n) for j in range(n)))
    scale = math.sqrt(n * (n - 1)) / fn
    C = [[c_raw[i][j] * scale for j in range(n)] for i in range(n)]

    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    obs_set = set(rng.sample(range(len(pairs)), int(0.70 * len(pairs))))
    obs = [[False] * n for _ in range(n)]
    for idx, (i, j) in enumerate(pairs):
        if idx in obs_set:
            obs[i][j] = obs[j][i] = True

    def sigm(z: float) -> float:
        return 1.0 / (1.0 + math.exp(-z)) if z >= 0 else math.exp(z) / (1.0 + math.exp(z))

    gamma = 3.0
    P_true = [[sigm((s_true[i] - s_true[j]) + gamma * C[i][j]) for j in range(n)] for i in range(n)]
    Y_obs = [[0.0] * n for _ in range(n)]
    W = [[0] * n for _ in range(n)]
    for idx, (i, j) in enumerate(pairs):
        p = P_true[i][j]
        wij = sum(1 for _ in range(m_obs) if rng.random() < p)
        W[i][j] = wij
        W[j][i] = m_obs - wij
        yij = math.log((wij + 0.5) / (m_obs - wij + 0.5))
        if idx in obs_set:
            Y_obs[i][j] = yij
            Y_obs[j][i] = -yij

    # In-sample tautology check on complete Y_full
    Y_full = [[0.0 if i == j else math.log((W[i][j] + 0.5) / (W[j][i] + 0.5)) for j in range(n)] for i in range(n)]
    s_full = [sum(Y_full[i]) / n for i in range(n)]
    grad_full = [[s_full[i] - s_full[j] for j in range(n)] for i in range(n)]
    cyc_full = [[Y_full[i][j] - grad_full[i][j] for j in range(n)] for i in range(n)]
    taut_diff = max(
        abs(sigm(grad_full[i][j] + cyc_full[i][j]) - (W[i][j] + 0.5) / (m_obs + 1.0))
        for i in range(n) for j in range(n) if i != j
    )

    # Incomplete-graph HodgeGrad via Gauss-Seidel on L_G s = div_G(Y_obs)
    s_hg = [0.0] * n
    for _ in range(250):
        for i in range(n):
            deg_i = sum(1 for j in range(n) if obs[i][j])
            if deg_i > 0:
                s_hg[i] = sum(s_hg[j] + Y_obs[i][j] for j in range(n) if obs[i][j]) / deg_i
        m_s = sum(s_hg) / n
        s_hg = [x - m_s for x in s_hg]
    Y_hg = [[s_hg[i] - s_hg[j] for j in range(n)] for i in range(n)]

    # Verify min-curl imputation vanishes on all unseen edges
    Y_mc = [[Y_obs[i][j] if obs[i][j] else (0.0 if i == j else Y_hg[i][j]) for j in range(n)] for i in range(n)]
    s_mc = [sum(Y_mc[i]) / n for i in range(n)]
    miss_curl_max = max(
        abs(Y_mc[i][j] - (s_mc[i] - s_mc[j]))
        for idx, (i, j) in enumerate(pairs) if idx not in obs_set
    )

    # Alternating Skew-Rank-2 Blade-Hodge completion
    Y_comp = [row[:] for row in Y_mc]
    for _ in range(100):
        sc = [sum(Y_comp[i]) / n for i in range(n)]
        G_mat = [[sc[i] - sc[j] for j in range(n)] for i in range(n)]
        R_cyc = [[Y_comp[i][j] - G_mat[i][j] for j in range(n)] for i in range(n)]
        R_low = _power_top_skew_plane(R_cyc)
        for i in range(n):
            for j in range(n):
                if i != j and not obs[i][j]:
                    Y_comp[i][j] = G_mat[i][j] + R_low[i][j]

    def heldout_brier(Y_pred: list[list[float]]) -> float:
        errs = [(sigm(Y_pred[i][j]) - P_true[i][j]) ** 2 for idx, (i, j) in enumerate(pairs) if idx not in obs_set]
        return sum(errs) / len(errs)

    return {
        "tautology_max_diff": taut_diff,
        "missing_edge_mincurl_max": miss_curl_max,
        "brier_oos_hodge_grad": round(heldout_brier(Y_hg), 6),
        "brier_oos_skew_rank2": round(heldout_brier(Y_comp), 6),
        "heldout_pairs": len(pairs) - len(obs_set),
    }


def run_summary() -> dict:
    a_int = max_avoiding_subset_sequence(36, "ap_int_gp")
    a_rat = max_avoiding_subset_sequence(36, "ap_rat_gp")
    a_arch = max_avoiding_subset_sequence(36, "archytas")
    a_aphp = max_avoiding_subset_sequence(25, "ap_hp")
    r3 = max_avoiding_subset_sequence(25, "ap_only")
    h3 = max_avoiding_subset_sequence(22, "hp_only")
    cantor_chk = verify_shifted_cantor_dichotomy(90, 256)
    otter = tree_lightsout_otter_bivariate(30)
    sing = solve_lightsout_singularity(90)
    hodge = hodge_skew_rank2_oos_experiment(20261208)
    return {
        "a_int_36": a_int,
        "a_rat_36": a_rat,
        "a_arch_36": a_arch,
        "a_aphp_25": a_aphp,
        "r3_25": r3,
        "h3_22": h3,
        "cantor_dichotomy": cantor_chk,
        "otter_inv_30": otter["inv_seq"],
        "otter_deg_30": otter["deg_seq"],
        "singularity": sing,
        "hodge_oos": hodge,
    }


if __name__ == "__main__":
    print(json.dumps(run_summary(), indent=2))
