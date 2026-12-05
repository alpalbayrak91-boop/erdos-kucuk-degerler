"""
Harmonic Index H(G) vs Randic Connectivity Index R(G) Single-Chord Ring-Closure Census
Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Package: SAAT-hortazork-202612051335 | Topic: KONU-10-DISIPLINLERARASI-BILIM

Exact rational (Fraction) enumeration for H(G) and 60-digit Decimal verification for R(G)
across all 32,506 unlabeled trees of order n = 3..16 (A000055 exact), plus Pure-AST
zero-global topological pre-filter gate (harmonic_ring_closure_gate).
"""

import json
import math
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60
DEC_ZERO_TOL = Decimal("1e-40")

A000055 = {
    3: 1,
    4: 2,
    5: 3,
    6: 6,
    7: 11,
    8: 23,
    9: 47,
    10: 106,
    11: 235,
    12: 551,
    13: 1301,
    14: 3159,
    15: 7741,
    16: 19320,
}


def harmonic_ring_closure_gate(du, dv, nbr_degs_u, nbr_degs_v):
    """Pure-AST zero-global (__code__.co_names == ()) O(d_u + d_v) integer-cleared
    Harmonic Index ring-closure sign classifier.

    Returns tuple (sign, num, den) where exact Delta H = num / den:
      sign == -1: Harmonic-decreasing ring closure (Delta H < 0)
      sign ==  0: Exact Harmonic-neutral ring closure (Delta H == 0)
      sign ==  1: Harmonic-increasing ring closure (Delta H > 0)
    Includes the universal Leaf-Leaf barrier: if du == 1 and dv == 1 and both
    neighbors have degree >= 2, Delta H >= 1/6 > 0 immediately.
    """
    if du == 1 and dv == 1:
        if nbr_degs_u and nbr_degs_v and nbr_degs_u[0] >= 2 and nbr_degs_v[0] >= 2:
            a = nbr_degs_u[0]
            b = nbr_degs_v[0]
            da = (a + 1) * (a + 2)
            db = (b + 1) * (b + 2)
            num = da * db - 4 * db - 4 * da
            den = 2 * da * db
            return (1, num, den)

    num = 2
    den = du + dv + 2
    for dw in nbr_degs_u:
        s = du + dw
        d_term = s * (s + 1)
        num = num * d_term - 2 * den
        den = den * d_term
    for dw in nbr_degs_v:
        s = dv + dw
        d_term = s * (s + 1)
        num = num * d_term - 2 * den
        den = den * d_term

    if num < 0:
        return (-1, num, den)
    if num == 0:
        return (0, 0, 1)
    return (1, num, den)


_ROOTED_CACHE = {1: [()]}


def gen_rooted(n):
    if n in _ROOTED_CACHE:
        return _ROOTED_CACHE[n]
    res = []

    def build(rem, max_sz, max_idx, cur):
        if rem == 0:
            res.append(tuple(cur))
            return
        for sz in range(min(rem, max_sz), 0, -1):
            trees_sz = gen_rooted(sz)
            hi = max_idx if (sz == max_sz and max_idx is not None) else len(trees_sz) - 1
            for idx in range(hi, -1, -1):
                cur.append(trees_sz[idx])
                build(rem - sz, sz, idx, cur)
                cur.pop()

    build(n - 1, n - 1, None, [])
    _ROOTED_CACHE[n] = res
    return res


def free_trees(n):
    max_sub = (n - 1) // 2

    def build_centroid(rem, max_sz, max_idx, cur):
        if rem == 0:
            yield tuple(cur)
            return
        for sz in range(min(rem, max_sz), 0, -1):
            trees_sz = gen_rooted(sz)
            hi = max_idx if (sz == max_sz and max_idx is not None) else len(trees_sz) - 1
            for idx in range(hi, -1, -1):
                cur.append(trees_sz[idx])
                yield from build_centroid(rem - sz, sz, idx, cur)
                cur.pop()

    for t in build_centroid(n - 1, max_sub, None, []):
        yield ("C", t)
    if n % 2 == 0:
        half = gen_rooted(n // 2)
        m = len(half)
        for i in range(m):
            for j in range(i, m):
                yield ("B", half[i], half[j])


def tree_to_adj(ft):
    adj = []

    def add_rooted(node):
        u = len(adj)
        adj.append([])
        for ch in node:
            v = add_rooted(ch)
            adj[u].append(v)
            adj[v].append(u)
        return u

    if ft[0] == "C":
        add_rooted(ft[1])
    else:
        u = add_rooted(ft[1])
        v = add_rooted(ft[2])
        adj[u].append(v)
        adj[v].append(u)
    return adj


def exact_dR_decimal(adj, deg, u, v):
    du, dv = deg[u], deg[v]
    gain = Decimal(1) / Decimal((du + 1) * (dv + 1)).sqrt()
    loss_u = sum(
        (Decimal(1) / Decimal(du * deg[w]).sqrt() - Decimal(1) / Decimal((du + 1) * deg[w]).sqrt())
        for w in adj[u]
    )
    loss_v = sum(
        (Decimal(1) / Decimal(dv * deg[w]).sqrt() - Decimal(1) / Decimal((dv + 1) * deg[w]).sqrt())
        for w in adj[v]
    )
    return gain - loss_u - loss_v


def run_census(max_n=16, verify_gate_upto=11):
    results = []
    gate_checked = 0
    gate_mismatches = 0
    borderline_R_checked = 0
    for n in range(3, max_n + 1):
        T_n = 0
        P_H = 0
        E_H = 0
        E_HR = 0
        C_H = 0
        P_R = 0
        C_R = 0
        H_only = 0
        R_only = 0
        chem_T = 0
        chem_P_H = 0
        chem_P_R = 0
        for ft in free_trees(n):
            T_n += 1
            adj = tree_to_adj(ft)
            deg = [len(a) for a in adj]
            md = max(deg)
            loss_Hf = [0.0] * n
            loss_R = [0.0] * n
            for u in range(n):
                du = deg[u]
                lhf = 0.0
                lr = 0.0
                s_du = 1.0 / math.sqrt(du) - 1.0 / math.sqrt(du + 1)
                for w in adj[u]:
                    dw = deg[w]
                    s = du + dw
                    lhf += 2.0 / (s * (s + 1))
                    lr += s_du / math.sqrt(dw)
                loss_Hf[u] = lhf
                loss_R[u] = lr
            loss_Hex = None
            has_H_dec = False
            has_H_eq = False
            has_HR_eq = False
            has_R_dec = False
            cnt_H = 0
            cnt_R = 0
            has_ho = False
            has_ro = False
            for u in range(n):
                du = deg[u]
                au = adj[u]
                lhu = loss_Hf[u]
                lru = loss_R[u]
                for v in range(u + 1, n):
                    if v in au:
                        continue
                    dv = deg[v]
                    dHf = 2.0 / (du + dv + 2) - lhu - loss_Hf[v]
                    dRf = 1.0 / math.sqrt((du + 1) * (dv + 1)) - lru - loss_R[v]
                    h_sign = 1
                    if dHf < 1e-11:
                        if loss_Hex is None:
                            loss_Hex = [
                                sum(
                                    Fraction(2, (deg[x] + deg[w]) * (deg[x] + deg[w] + 1))
                                    for w in adj[x]
                                )
                                for x in range(n)
                            ]
                        dHex = Fraction(2, du + dv + 2) - loss_Hex[u] - loss_Hex[v]
                        if dHex < 0:
                            h_sign = -1
                            has_H_dec = True
                            cnt_H += 1
                        elif dHex == 0:
                            h_sign = 0
                            has_H_eq = True
                    if n <= verify_gate_upto:
                        g_sign, _, _ = harmonic_ring_closure_gate(
                            du, dv, [deg[w] for w in au], [deg[w] for w in adj[v]]
                        )
                        gate_checked += 1
                        if g_sign != h_sign:
                            gate_mismatches += 1
                    if abs(dRf) < 1e-8:
                        borderline_R_checked += 1
                        dR_dec = exact_dR_decimal(adj, deg, u, v)
                        if abs(dR_dec) < DEC_ZERO_TOL:
                            r_sign = 0
                        elif dR_dec < 0:
                            r_sign = -1
                        else:
                            r_sign = 1
                    else:
                        r_sign = -1 if dRf < 0 else 1
                    if r_sign == -1:
                        has_R_dec = True
                        cnt_R += 1
                    if h_sign == 0 and r_sign == 0:
                        has_HR_eq = True
                    if h_sign == -1 and r_sign == 1:
                        has_ho = True
                    if r_sign == -1 and h_sign >= 0:
                        has_ro = True
            if has_H_dec:
                P_H += 1
                C_H += cnt_H
            if has_H_eq:
                E_H += 1
            if has_HR_eq:
                E_HR += 1
            if has_R_dec:
                P_R += 1
                C_R += cnt_R
            if has_ho:
                H_only += 1
            if has_ro:
                R_only += 1
            if md <= 4:
                chem_T += 1
                if has_H_dec:
                    chem_P_H += 1
                if has_R_dec:
                    chem_P_R += 1
        if n in A000055:
            assert T_n == A000055[n], f"A000055 mismatch at n={n}: {T_n} != {A000055[n]}"
        results.append(
            {
                "n": n,
                "T": T_n,
                "P_H": P_H,
                "M_H": T_n - P_H,
                "E_H": E_H,
                "E_HR": E_HR,
                "C_H": C_H,
                "P_R": P_R,
                "M_R": T_n - P_R,
                "C_R": C_R,
                "H_only": H_only,
                "R_only": R_only,
                "chem_T": chem_T,
                "chem_P_H": chem_P_H,
                "chem_P_R": chem_P_R,
            }
        )
    return {
        "rows": results,
        "gate_co_names": harmonic_ring_closure_gate.__code__.co_names,
        "gate_checked": gate_checked,
        "gate_mismatches": gate_mismatches,
        "borderline_R_checked": borderline_R_checked,
    }


if __name__ == "__main__":
    max_n = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    t0 = time.time()
    out = run_census(max_n=max_n)
    out["elapsed_s"] = round(time.time() - t0, 3)
    assert out["gate_co_names"] == (), f"Expected empty co_names, got {out['gate_co_names']}"
    assert out["gate_mismatches"] == 0
    print(json.dumps(out, indent=2))
