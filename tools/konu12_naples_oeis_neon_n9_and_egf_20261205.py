#!/usr/bin/env python3
"""
IS-BLG-621DAB95-OEIS: Independent COI=0 Neon Verification, O(n^2) Recurrence
(EGF exp(A225052(x) - 1)), Asymptotic Singularity, and Live OEIS JSON API Check
for 1-Naples Parking Function L1 Braess Sequences E(n) and B(n).

Author: AlpLab Research (taylanyaylan78@gmail.com, COI=0 Neon Referee)
Package: FLEX-202612052247-132505
"""

from __future__ import annotations

import hashlib
import json
import math
import sys
import urllib.request
from typing import Dict, List, Tuple


def compute_f_e_b_poly(n_max: int) -> Tuple[List[int], List[int], List[int]]:
    """
    Exact O(n^2) combinatorial recurrence:
      F(0) = 1
      F(m) = sum_{q=0}^{m-1} C(m-1, q) * max(1, q) * F(q) * F(m-1-q)   [OEIS A225052]
      E(0) = 1
      E(n) = sum_{p=0}^{n-1} C(n-1, p) * (p+1) * E(p) * F(n-1-p)
      B(n) = (n+1)^(n-1) - E(n)  for n >= 1

    Equivalently, the exponential generating functions satisfy:
      F'(x) = F(x) / (1 - x * F(x)),   F(0) = 1
      E(x)  = exp(F(x) - 1)
    """
    F = [0] * (n_max + 1)
    E = [0] * (n_max + 1)
    F[0] = 1
    E[0] = 1
    for m in range(1, n_max + 1):
        F[m] = sum(
            math.comb(m - 1, q) * (q if q >= 1 else 1) * F[q] * F[m - 1 - q]
            for q in range(m)
        )
    for n in range(1, n_max + 1):
        E[n] = sum(
            math.comb(n - 1, p) * (p + 1) * E[p] * F[n - 1 - p]
            for p in range(n)
        )
    B = [(n + 1) ** (n - 1) - E[n] for n in range(1, n_max + 1)]
    return F, E, B


def compute_e_via_exp_transform(F: List[int]) -> List[int]:
    """Independent check of E_hat(x) = exp(F_hat(x) - 1) via E(n) = sum_{k=1}^n C(n-1,k-1) F(k) E(n-k)."""
    n_max = len(F) - 1
    E_exp = [0] * (n_max + 1)
    E_exp[0] = 1
    for n in range(1, n_max + 1):
        E_exp[n] = sum(
            math.comb(n - 1, k - 1) * F[k] * E_exp[n - k]
            for k in range(1, n + 1)
        )
    return E_exp


def compute_e_bitmask_dp(n: int) -> int:
    """Independent O(n * 2^n) bitmask DP for small n."""
    size = 1 << n
    dp = [0] * size
    dp[0] = 1
    for mask in range(size - 1):
        ways = dp[mask]
        if ways == 0:
            continue
        for p in range(n):
            if (mask >> p) & 1:
                continue
            r = 0
            idx = p - 1
            while idx >= 0 and ((mask >> idx) & 1):
                r += 1
                idx -= 1
            if idx < 0:
                choices = r + 1
            else:
                choices = r if r >= 1 else 1
            dp[mask | (1 << p)] += ways * choices
    return dp[size - 1]


def compute_asymptotic_decay_rate() -> Dict[str, float]:
    """
    Solve y* * exp(-y*) * integral_1^{y*} (e^t / t) dt = 1 via Simpson + bisection.
    Dominant singularity of F_hat(x) and E_hat(x)=exp(F_hat(x)-1) is rho = 1/y*.
    Since (n+1)^(n-1)/n! has singularity 1/e, E(n)/(n+1)^(n-1) = Theta((y*/e)^n) -> 0.
    """
    def ei_diff(y: float, steps: int = 4000) -> float:
        h = (y - 1.0) / steps
        s = math.exp(1.0) + math.exp(y) / y
        for i in range(1, steps):
            t = 1.0 + i * h
            s += (4.0 if (i & 1) else 2.0) * math.exp(t) / t
        return s * h / 3.0

    lo, hi = 1.5, 4.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if mid * math.exp(-mid) * ei_diff(mid) < 1.0:
            lo = mid
        else:
            hi = mid
    y_star = 0.5 * (lo + hi)
    rho = 1.0 / y_star
    return {
        "y_star": y_star,
        "rho": rho,
        "decay_base_y_star_over_e": y_star / math.e,
    }


def query_oeis_live(terms: List[int], timeout: int = 15) -> Dict[str, object]:
    """Live OEIS JSON API query using stdlib urllib only."""
    q = ",".join(str(x) for x in terms)
    url = f"https://oeis.org/search?q={q}&fmt=json"
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "Mozilla/5.0 (compatible; Google-Agent; +https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        status = resp.status
        raw = resp.read().decode("utf-8").strip()
        data = json.loads(raw)
    if data is None:
        return {"http_status": status, "match_count": 0, "first_a_number": None}
    if isinstance(data, list):
        first = f"A{data[0]['number']:06d}" if data else None
        return {"http_status": status, "match_count": len(data), "first_a_number": first}
    if isinstance(data, dict):
        res = data.get("results") or []
        first = f"A{res[0]['number']:06d}" if res else None
        return {"http_status": status, "match_count": int(data.get("count") or len(res)), "first_a_number": first}
    return {"http_status": status, "match_count": -1, "first_a_number": None}


def main() -> int:
    F, E, B = compute_f_e_b_poly(20)
    E_exp = compute_e_via_exp_transform(F)
    assert E == E_exp, "E_hat(x) = exp(F_hat(x) - 1) identity mismatch!"

    for n in range(1, 11):
        assert compute_e_bitmask_dp(n) == E[n], f"Bitmask DP mismatch at n={n}"

    ref_E14 = [
        1, 3, 15, 107, 997, 11503, 158531, 2543355,
        46588833, 959845623, 21975642711, 553649507883,
        15224100231357, 453768102477567,
    ]
    ref_B14 = [
        0, 0, 1, 18, 299, 5304, 103613, 2239614,
        53411167, 1398102068, 39941721513, 1238510886154,
        41469812143939, 1492426965881808,
    ]
    assert E[1:15] == ref_E14, "E(1..14) mismatch!"
    assert B[:14] == ref_B14, "B(1..14) mismatch!"

    for n in range(1, 21):
        assert E[n] + B[n - 1] == (n + 1) ** (n - 1)

    asymp = compute_asymptotic_decay_rate()

    out: Dict[str, object] = {
        "E_1_20": E[1:21],
        "B_1_20": B[:20],
        "F_0_10_A225052": F[:11],
        "majority_transition_n": next(n for n in range(1, 21) if 2 * B[n - 1] > (n + 1) ** (n - 1)),
        "B9_ratio": B[8] / (10 ** 8),
        "asymptotics": asymp,
        "exp_identity_verified_n0_20": True,
        "bitmask_dp_verified_n1_10": True,
    }

    if "--live-oeis" in sys.argv:
        out["live_oeis"] = {
            "control_A000272": query_oeis_live([1, 3, 16, 125, 1296, 16807]),
            "auxiliary_A225052": query_oeis_live(F[:9]),
            "E_1_8": query_oeis_live(E[1:9]),
            "E_1_14": query_oeis_live(E[1:15]),
            "B_1_8": query_oeis_live(B[:8]),
            "B_1_14": query_oeis_live(B[:14]),
        }

    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
