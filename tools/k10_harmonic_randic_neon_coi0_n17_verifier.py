#!/usr/bin/env python3
"""
Clean-room COI=0 Neon Independent Referee Verifier & n=17 Extension
for K10-HARMONIC-RANDIC-CIFT-HAKEM (SAAT-hortazork-202612051335).

Referee: alchengtang7@gmail.com (Neon, COI=0 != producer hortazork@gmail.com).
"""

from __future__ import annotations

import decimal
import fractions
import json
import math
import time
from typing import Dict, List, Tuple

decimal.getcontext().prec = 60

A000055 = [
    1, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867
]

CANDIDATES_N3_16 = {
    "OEIS-35703-8B03AF-1": [0, 0, 0, 1, 2, 7, 16, 42, 98, 255, 652, 1718, 4501, 11945],
    "OEIS-35703-8B03AF-2": [0, 0, 0, 0, 0, 1, 3, 10, 25, 67, 180, 495, 1360, 3785],
    "OEIS-35703-8B03AF-3": [0, 0, 0, 0, 0, 0, 0, 1, 3, 8, 24, 72, 207, 603],
    "OEIS-35703-8B03AF-4": [0, 0, 0, 1, 2, 6, 14, 37, 100, 254, 685, 1799, 4774, 12691],
    "OEIS-35703-8B03AF-5": [0, 2, 4, 15, 41, 130, 365, 1105, 3117, 9132, 26334, 76669, 221963, 646318],
}

H_LCM = math.lcm(*range(1, 37))
assert all(H_LCM % k == 0 for k in range(1, 37))
H_TERM = [0] + [2 * (H_LCM // k) for k in range(1, 37)]

SF_PART = [0] * 401
SF_DEN = [0] * 401
INV_SQRT = [0.0] * 401

for _x in range(1, 401):
    _tmp = _x
    _s, _r = 1, 1
    _p = 2
    while _p * _p <= _tmp:
        _cnt = 0
        while _tmp % _p == 0:
            _tmp //= _p
            _cnt += 1
        _r *= _p ** (_cnt // 2)
        if _cnt % 2 == 1:
            _s *= _p
        _p += 1
    if _tmp > 1:
        _s *= _tmp
    SF_PART[_x] = _s
    SF_DEN[_x] = _r * _s
    INV_SQRT[_x] = 1.0 / math.sqrt(_x)


def exact_delta_R_sign(u: int, v: int, deg: List[int], adj: List[List[int]]) -> int:
    du, dv = deg[u], deg[v]
    coeffs: Dict[int, fractions.Fraction] = {}

    def add(prod: int, sign: int) -> None:
        s = SF_PART[prod]
        coeffs[s] = coeffs.get(s, fractions.Fraction(0)) + fractions.Fraction(sign, SF_DEN[prod])

    add((du + 1) * (dv + 1), +1)
    for w in adj[u]:
        dw = deg[w]
        add((du + 1) * dw, +1)
        add(du * dw, -1)
    for w in adj[v]:
        dw = deg[w]
        add((dv + 1) * dw, +1)
        add(dv * dw, -1)

    if all(c == 0 for c in coeffs.values()):
        return 0

    total = decimal.Decimal(0)
    for s, frac in coeffs.items():
        if frac != 0:
            total += (decimal.Decimal(frac.numerator) / decimal.Decimal(frac.denominator)) * decimal.Decimal(s).sqrt()
    assert abs(total) > decimal.Decimal("1e-45")
    return 1 if total > 0 else -1


def bh_rooted_trees(k: int) -> List[List[int]]:
    if k == 1:
        return [[-1]]
    L = list(range(k + 1))
    res: List[List[int]] = []
    while True:
        par = [-1] * k
        last = [0] * (k + 2)
        last[1] = 0
        for i in range(2, k + 1):
            lv = L[i]
            par[i - 1] = last[lv - 1]
            last[lv] = i - 1
        res.append(par)

        p = k
        while p >= 1 and L[p] <= 2:
            p -= 1
        if p == 0:
            break
        q = p - 1
        while L[q] != L[p] - 1:
            q -= 1
        diff = p - q
        for i in range(p, k + 1):
            L[i] = L[i - diff]
    return res


def enumerate_free_trees_centroid(n: int):
    max_branch = (n - 1) // 2
    L = list(range(n + 1))
    last = [0] * (n + 2)
    while True:
        ok = True
        cur_sz = 0
        for i in range(2, n + 1):
            if L[i] == 2:
                if cur_sz > max_branch:
                    ok = False
                    break
                cur_sz = 1
            else:
                cur_sz += 1
        if cur_sz > max_branch:
            ok = False

        if ok:
            par = [-1] * n
            last[1] = 0
            for i in range(2, n + 1):
                lv = L[i]
                par[i - 1] = last[lv - 1]
                last[lv] = i - 1
            yield par

        p = n
        while p >= 1 and L[p] <= 2:
            p -= 1
        if p == 0:
            break
        q = p - 1
        while L[q] != L[p] - 1:
            q -= 1
        diff = p - q
        for i in range(p, n + 1):
            L[i] = L[i - diff]

    if n % 2 == 0:
        m = n // 2
        rt = bh_rooted_trees(m)
        cnt = len(rt)
        for i in range(cnt):
            ti = rt[i]
            for j in range(i, cnt):
                tj = rt[j]
                yield ti + [0] + [m + tj[u] for u in range(1, m)]


def analyze_tree_fast(n: int, par: List[int]) -> Tuple[bool, bool, bool, bool, bool, bool, int]:
    adj: List[List[int]] = [[] for _ in range(n)]
    deg = [0] * n
    for i in range(1, n):
        p = par[i]
        adj[i].append(p)
        adj[p].append(i)
        deg[i] += 1
        deg[p] += 1

    SH = [0] * n
    SR = [0.0] * n
    ht = H_TERM
    isq = INV_SQRT
    for u in range(n):
        du = deg[u]
        du1 = du + 1
        sh = 0
        sr = 0.0
        for w in adj[u]:
            dw = deg[w]
            sh += ht[du1 + dw] - ht[du + dw]
            sr += isq[du1 * dw] - isq[du * dw]
        SH[u] = sh
        SR[u] = sr

    has_H_neg = False
    has_R_neg = False
    has_EH = False
    has_EHR = False
    has_H_only = False
    has_R_only = False
    n_H_dec = 0

    for u in range(n):
        du1 = deg[u] + 1
        shu = SH[u]
        sru = SR[u]
        au = adj[u]
        for v in range(u + 1, n):
            if v in au:
                continue
            dv = deg[v]
            dH = ht[du1 + dv + 1] + shu + SH[v]
            dR = isq[du1 * (dv + 1)] + sru + SR[v]

            if -1e-11 < dR < 1e-11:
                r_sign = exact_delta_R_sign(u, v, deg, adj)
            else:
                r_sign = 1 if dR > 0.0 else -1

            if dH < 0:
                has_H_neg = True
                n_H_dec += 1
                if r_sign > 0:
                    has_H_only = True
            elif dH == 0:
                has_EH = True
                if r_sign == 0:
                    has_EHR = True
            if r_sign < 0:
                has_R_neg = True
                if dH >= 0:
                    has_R_only = True

    return (not has_H_neg, not has_R_neg, has_EH, has_EHR, has_H_only, has_R_only, n_H_dec)


def verify_up_to(max_n: int = 12) -> Dict[str, List[int]]:
    out = {k: [] for k in ("tree_counts", "M_H", "M_R", "E_H", "E_HR", "H_only", "R_only", "total_H_dec")}
    for n in range(3, max_n + 1):
        cnt = mh = mr = eh = ehr = ho = ro = thd = 0
        for par in enumerate_free_trees_centroid(n):
            cnt += 1
            imh, imr, ieh, iehr, iho, iro, ind = analyze_tree_fast(n, par)
            mh += int(imh)
            mr += int(imr)
            eh += int(ieh)
            ehr += int(iehr)
            ho += int(iho)
            ro += int(iro)
            thd += ind
        assert cnt == A000055[n]
        out["tree_counts"].append(cnt)
        out["M_H"].append(mh)
        out["M_R"].append(mr)
        out["E_H"].append(eh)
        out["E_HR"].append(ehr)
        out["H_only"].append(ho)
        out["R_only"].append(ro)
        out["total_H_dec"].append(thd)
    return out


if __name__ == "__main__":
    t0 = time.time()
    res = verify_up_to(17)
    assert res["E_H"][:14] == CANDIDATES_N3_16["OEIS-35703-8B03AF-1"]
    assert res["E_HR"][:14] == CANDIDATES_N3_16["OEIS-35703-8B03AF-2"]
    assert res["H_only"][:14] == CANDIDATES_N3_16["OEIS-35703-8B03AF-3"]
    assert res["R_only"][:14] == CANDIDATES_N3_16["OEIS-35703-8B03AF-4"]
    assert res["total_H_dec"][:14] == CANDIDATES_N3_16["OEIS-35703-8B03AF-5"]
    print(json.dumps({"elapsed_sec": round(time.time() - t0, 2), "n17": {k: v[-1] for k, v in res.items()}}, indent=2))
