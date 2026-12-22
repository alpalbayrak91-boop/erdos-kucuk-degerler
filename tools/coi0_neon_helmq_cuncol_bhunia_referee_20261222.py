#!/usr/bin/env python3
"""
COI=0 Independent Neon Referee Verification Script (2026-12-22, pure stdlib)
Targets:
  1. OEIS-23906-6371CB-1: Q(n) = C_uncol(H_n) / (n - 3)! for n >= 3
  2. OEIS-11821-7C59AA-1: C_uncol(H_n) for n = 3..12
  3. OEIS-23626-B8DC81-1: Bhunia a(2..54) (53 terms)

Referee: keremp309@gmail.com (Neon, COI=0 vs fsporkulubu9@gmail.com & hortazork@gmail.com)
Verification methods:
  - Helm H_n Method A: Zero-assumption full bitmask 2-threshold burning DP (n=3..7)
  - Helm H_n Method B: Exact rational power-series division for E'''(x) = P(x)/(1-x)^6 (n=3..25)
  - Helm H_n Method C: Closed-form polynomial + binomial convolution + finite differences
                       Delta^5 Q(n)=120, Delta^6 Q(n)=0 (n>=7) + n! | C_uncol(H_n) <=> n in {3,4,5,11}
  - Bhunia a(n) Method A: Zero-assumption brute-force permutation count (n=2..8)
  - Bhunia a(n) Method B: Lemma 6.1 gcd-avoidance DFS (n=2..10)
  - Bhunia a(n) Method C: Structural factorization formula (n=2..54)
"""

import hashlib
import itertools
import json
import math
import pathlib
import time

DB_HELM_Q_23906 = [36, 216, 900, 2808, 7154, 15696, 30960, 56300, 95634, 153648]
DB_HELM_C_11821 = [36, 216, 1800, 16848, 171696, 1883520, 22291200, 283752000, 3871929600, 56443806720]
DB_BHUNIA_23626 = [
    1, 2, 2, 4, 24, 6, 16, 18, 320, 10,
    2304, 12, 2688, 840, 2048, 16, 373248, 18, 409600, 9324,
    112640, 22, 33030144, 2500, 638976, 118098, 38535168, 28, 21676032000, 30,
    67108864, 1183380, 17825792, 432600, 2435416326144, 36, 89653248, 12758616, 919391436800, 40,
    159530046455808, 42, 263905607680, 5144825160, 2122317824, 46, 13101780556578816, 705894,
    655360000000000, 1377504288, 22319871295488, 52, 12635683568857645056,
]


def must(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION_FAILED: " + msg)


# --- PART 1: HELM GRAPH H_n (2-THRESHOLD BURNING) ---

def build_helm_adj(n):
    """Helm graph H_n: hub 0, cycle 1..n, pendant leaves n+1..2n."""
    vcount = 2 * n + 1
    adj = [[] for _ in range(vcount)]
    for i in range(n):
        u = 1 + i
        u_next = 1 + ((i + 1) % n)
        leaf = n + 1 + i
        adj[0].append(u)
        adj[u].append(0)
        adj[u].append(u_next)
        adj[u_next].append(u)
        adj[u].append(leaf)
        adj[leaf].append(u)
    return adj


def step_2threshold(adj, mask):
    out = mask
    for v, nbrs in enumerate(adj):
        if (mask >> v) & 1:
            continue
        burned_nbrs = 0
        for u in nbrs:
            if (mask >> u) & 1:
                burned_nbrs += 1
                if burned_nbrs >= 2:
                    out |= (1 << v)
                    break
    return out


def helm_exact_bitmask_dp(n):
    """Zero-assumption exact uncolored 2-threshold burning DP on H_n."""
    adj = build_helm_adj(n)
    vcount = 2 * n + 1
    full_mask = (1 << vcount) - 1
    prop_cache = {}
    dp = {0: 1}
    for rnd in range(1, n + 3):
        nxt = {}
        for mask, count in dp.items():
            pm = prop_cache.get(mask)
            if pm is None:
                pm = step_2threshold(adj, mask)
                prop_cache[mask] = pm
            for v in range(vcount):
                if (mask >> v) & 1:
                    continue
                nm = pm | (1 << v)
                nxt[nm] = nxt.get(nm, 0) + count
        if full_mask in nxt:
            return rnd, nxt[full_mask]
        dp = nxt
    raise RuntimeError(f"H_{n} did not burn within n+2 rounds")


def helm_q_closed_form(n):
    q = n * (n**4 - 5 * n**3 + 4 * n**2 + 30 * n - 70)
    if n == 3:
        q += 30
    elif n == 4:
        q += 16
    elif n == 6:
        q -= 12
    return q


def helm_c_closed_form(n):
    return helm_q_closed_form(n) * math.factorial(n - 3)


def helm_egf_long_division(max_n=25):
    """
    Exact power-series division of
      P(x) = 2*(18 + 72x^2 - 36x^3 + 13x^4 - 42x^5 + 87x^6 - 82x^7 + 36x^8 - 6x^9)
    by
      D(x) = (1 - x)^6 = 1 - 6x + 15x^2 - 20x^3 + 15x^4 - 6x^5 + x^6.
    Since E(x) = sum_{n>=3} C_uncol(H_n) x^n / n!,
    E'''(x) = sum_{n>=3} (C_uncol(H_n) / (n-3)!) x^{n-3} = sum_{m>=0} Q(m+3) x^m.
    """
    num = [36, 0, 144, -72, 26, -84, 174, -164, 72, -12]
    den = [1, -6, 15, -20, 15, -6, 1]
    terms = max_n - 2  # m = 0..max_n-3 => n = 3..max_n
    q_list = []
    for m in range(terms):
        val = num[m] if m < len(num) else 0
        for j in range(1, min(m, len(den) - 1) + 1):
            val -= den[j] * q_list[m - j]
        q_list.append(val)
    c_list = [q_list[m] * math.factorial(m) for m in range(terms)]
    return q_list, c_list


def helm_egf_binomial(max_n=25):
    num = [36, 0, 144, -72, 26, -84, 174, -164, 72, -12]
    q_list = []
    for n in range(3, max_n + 1):
        m = n - 3
        val = sum(c * math.comb(m - deg + 5, 5) for deg, c in enumerate(num) if deg <= m and c != 0)
        q_list.append(val)
    return q_list


# --- PART 2: BHUNIA a(2..54) ---

def factorint(n):
    pf = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            pf[d] = pf.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        pf[x] = pf.get(x, 0) + 1
    return pf


def euler_phi(n):
    res = n
    for p in factorint(n):
        res = (res // p) * (p - 1)
    return res


def phi_rad(n):
    res = 1
    for p in factorint(n):
        res *= (p - 1)
    return res


def bhunia_bruteforce(n):
    phi_n = euler_phi(n)
    cnt = 0
    for tail in itertools.permutations(range(1, n)):
        f = (0,) + tail
        good = 0
        for m in range(n):
            seen = 0
            ok = True
            for x in range(n):
                bit = 1 << ((f[x] - m * x) % n)
                if seen & bit:
                    ok = False
                    break
                seen |= bit
            if ok:
                good += 1
        if good == phi_n:
            cnt += 1
    return cnt


def bhunia_lemma61_dfs(n):
    gcds = [[math.gcd(abs(x - y), n) for y in range(n)] for x in range(n)]
    allowed0 = [[v for v in range(n) if gcds[x][0] != gcds[v][0]] for x in range(n)]
    vals = [0] * n
    cnt = 0

    def dfs(x):
        nonlocal cnt
        if x == n:
            cnt += 1
            return
        gx = gcds[x]
        for v in allowed0[x]:
            gv = gcds[v]
            if all(gx[y] != gv[vals[y]] for y in range(1, x)):
                vals[x] = v
                dfs(x + 1)

    dfs(1)
    return cnt


def bhunia_g0_structural(n):
    pf = factorint(n)
    if len(pf) == 1:
        p, e = next(iter(pf.items()))
        return p ** (((p**e - 1) // (p - 1)) - e)
    if len(pf) == 2 and 2 not in pf:
        items = sorted(pf.items())
        if items[0][1] == 1 and items[1][1] == 1:
            p, q = items[0][0], items[1][0]
            return q ** (p - 1) + p ** (q - 1) - 1
        if sorted([items[0][1], items[1][1]]) == [1, 2]:
            p = items[0][0] if items[0][1] == 2 else items[1][0]
            q = items[1][0] if items[0][1] == 2 else items[0][0]
            return (p ** (q - 1) - 1) * (p ** (p * q - 1)) + ((p * q) ** (p - 1)) * (
                (q ** (p - 1) + p ** (q - 1) - 1) ** p
            )
    if pf.get(2, 0) == 1:
        m = n // 2
        g0_m = bhunia_g0_structural(m)
        return (2 ** (m - 1)) * m * (g0_m**2)
    if len(pf) == 2 and pf.get(2, 0) >= 2:
        k = pf[2]
        q = next(p for p in pf if p != 2)
        if pf[q] == 1:
            g = (2 ** (q - 1)) * q
            for j in range(2, k + 1):
                g = (2 ** (j - 1)) * q * (g**2) + (2 ** (q - 1) - 1) * q * (2 ** (q * (2**j - 2) - j + 1))
            return g
        if k == 2 and pf[q] == 2:
            p = q
            return (2 ** (2 * p * p - 1)) * (p ** (2 * p)) * (
                p ** (2 * p + 2)
                - p ** (2 * p)
                + (p * p + 2 ** (p - 1) - 1) * ((2 * p * p + 2**p - 2) ** (p - 1))
            )
    raise RuntimeError(f"Unsupported n={n}")


def main():
    t0 = time.perf_counter()

    # 1. Helm H_n: Exact bitmask DP (n=3..7)
    helm_dp = {}
    for n in range(3, 8):
        b2, c_val = helm_exact_bitmask_dp(n)
        must(b2 == n + 1, f"Expected b2(H_{n})={n+1}, got {b2}")
        must(c_val % math.factorial(n - 3) == 0, f"(n-3)! does not divide C_uncol(H_{n})")
        q_val = c_val // math.factorial(n - 3)
        must(q_val == helm_q_closed_form(n), f"DP Q({n})={q_val} != closed form {helm_q_closed_form(n)}")
        helm_dp[n] = {"b2": b2, "C_uncol": c_val, "Q": q_val}

    # 2. Helm H_n: Power-series long division vs binomial convolution vs closed form (n=3..25)
    q_div, c_div = helm_egf_long_division(25)
    q_bin = helm_egf_binomial(25)
    for idx, n in enumerate(range(3, 26)):
        must(q_div[idx] == q_bin[idx] == helm_q_closed_form(n), f"EGF Q({n}) mismatch")
        must(c_div[idx] == helm_c_closed_form(n), f"EGF C({n}) mismatch")

    # 3. Finite differences for n >= 7 (indices 4..22)
    q_tail = q_div[4:]  # n = 7..25
    d5 = [sum(((-1) ** (5 - j)) * math.comb(5, j) * q_tail[i + j] for j in range(6)) for i in range(len(q_tail) - 5)]
    d6 = [sum(((-1) ** (6 - j)) * math.comb(6, j) * q_tail[i + j] for j in range(7)) for i in range(len(q_tail) - 6)]
    must(all(v == 120 for v in d5), f"Delta^5 Q(n) != 120: {d5}")
    must(all(v == 0 for v in d6), f"Delta^6 Q(n) != 0: {d6}")

    # 4. Divisibility characterization n! | C_uncol(H_n) for n=3..25
    div_hits = [n for idx, n in enumerate(range(3, 26)) if c_div[idx] % math.factorial(n) == 0]
    must(div_hits == [3, 4, 5, 11], f"Unexpected n! divisibility hits: {div_hits}")
    must(c_div[11 - 3] // math.factorial(11) == 97, "C_uncol(H_11)/11! != 97")

    # 5. Compare against PG17 OEIS-23906-6371CB-1 (Q(n), n=3..12)
    q_true_3_12 = q_div[:10]
    q_mismatches = []
    for i, n in enumerate(range(3, 13)):
        if DB_HELM_Q_23906[i] != q_true_3_12[i]:
            q_mismatches.append({
                "n": n,
                "db_val": DB_HELM_Q_23906[i],
                "true_val": q_true_3_12[i],
                "diff": DB_HELM_Q_23906[i] - q_true_3_12[i],
            })
    must(len(q_mismatches) == 2 and q_mismatches[0]["n"] == 11 and q_mismatches[1]["n"] == 12,
         f"Unexpected Q(n) mismatch list: {q_mismatches}")

    # 6. Compare against PG17 OEIS-11821-7C59AA-1 (C_uncol(H_n), n=3..12)
    c_true_3_12 = c_div[:10]
    must(c_true_3_12 == DB_HELM_C_11821, "OEIS-11821-7C59AA-1 mismatch")

    # 7. Bhunia a(2..54): Brute-force (n=2..8), Lemma 6.1 DFS (n=2..10), Structural (n=2..54)
    for n in range(2, 9):
        bf = bhunia_bruteforce(n)
        dfs_val = phi_rad(n) * bhunia_lemma61_dfs(n)
        st_val = phi_rad(n) * bhunia_g0_structural(n)
        must(bf == dfs_val == st_val == DB_BHUNIA_23626[n - 2], f"Bhunia mismatch at n={n}")
    for n in range(9, 11):
        dfs_val = phi_rad(n) * bhunia_lemma61_dfs(n)
        st_val = phi_rad(n) * bhunia_g0_structural(n)
        must(dfs_val == st_val == DB_BHUNIA_23626[n - 2], f"Bhunia DFS mismatch at n={n}")
    bhunia_53 = [phi_rad(n) * bhunia_g0_structural(n) for n in range(2, 55)]
    must(bhunia_53 == DB_BHUNIA_23626, "Bhunia 53-term structural mismatch")

    self_path = pathlib.Path(__file__)
    self_sha256 = hashlib.sha256(self_path.read_bytes()).hexdigest() if self_path.exists() else None

    result = {
        "status": "ALL_CHECKS_PASSED",
        "self_sha256": self_sha256,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
        "helm_dp_n3_to_7": helm_dp,
        "helm_q_true_n3_to_15": q_div[:13],
        "helm_c_true_n3_to_12": c_true_3_12,
        "helm_delta5_const_120_len": len(d5),
        "helm_delta6_zero_len": len(d6),
        "helm_nfact_divisible_n3_to_25": div_hits,
        "oeis_23906_q_mismatches": q_mismatches,
        "oeis_11821_c_exact_10_terms": True,
        "oeis_23626_bhunia_exact_53_terms": True,
        "bhunia_tail_check": {"a45": bhunia_53[43], "a48": bhunia_53[46], "a54": bhunia_53[52]},
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
