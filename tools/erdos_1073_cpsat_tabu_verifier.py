#!/usr/bin/env python3
"""
Erdos Problem #1073 (eylem_hatti id=59914, OEIS A256519) Reproducible Verifier,
Exact A(x) Scanner, OR-Tools CP-SAT Witness Optimizer, and Seeded Tabu Search.

Formal definition (FormalConjectures/ErdosProblems/1073.lean):
    A(x) = #{ u < x : u is composite and exists n in N such that n! + 1 == 0 (mod u) }
Open question: Is A(x) <= x^{o(1)}?

Proven structural inequalities verified here:
    (1) If u is composite and u | (n! + 1), then every prime p | u satisfies p >= n + 1,
        hence (n + 1)^2 <= u.
    (2) For n in {0, 1, 2, 3}, n! + 1 in {2, 2, 3, 7} are all prime, so n >= 4 and 25 <= u.
"""

from __future__ import annotations

import hashlib
import json
import math
import platform
import random
import time
from collections import defaultdict
from dataclasses import asdict, dataclass
from typing import Dict, List, Tuple

try:
    import ortools
    from ortools.sat.python import cp_model
    ORTOOLS_VERSION = getattr(ortools, "__version__", "unknown")
except ImportError:
    cp_model = None
    ORTOOLS_VERSION = "unavailable"


EXISTING_8_WITNESSES: List[int] = [25, 121, 169, 437, 551, 667, 721, 1349]

OEIS_A256519_LT_5200: List[int] = [
    25, 121, 169, 437, 551, 667, 721, 1037, 1159, 1273, 1349, 1403,
    1541, 1769, 1943, 2209, 2329, 2363, 2419, 3071, 3713, 4087, 5041, 5111,
]


@dataclass
class WitnessRecord:
    u: int
    n: int
    factors: Dict[int, int]
    omega: int
    is_composite: bool
    divides_n_fact_plus_1: bool
    sq_bound_ok: bool
    min25_bound_ok: bool
    ratio_u_over_n_plus_1_sq: float
    wilson_triggered: bool
    method: str
    seed: int
    ortools_version: str
    python_version: str
    status: str  # "DOGRULANMIS" | "REDDEDILMIS"
    reason: str


def sieve_primes(limit: int) -> List[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i, v in enumerate(sieve) if v]


def factorize(n: int) -> Dict[int, int]:
    factors: Dict[int, int] = {}
    if n < 2:
        return factors
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def is_composite(u: int) -> bool:
    if u < 4:
        return False
    fac = factorize(u)
    return sum(fac.values()) >= 2


def factorial_plus1_mod_zero(n: int, u: int) -> bool:
    if u <= 1 or n < 0:
        return False
    f = 1 % u
    for k in range(2, n + 1):
        f = (f * k) % u
        if f == 0:
            return False
    return (f + 1) % u == 0


def verify_witness(u: int, n: int, method: str, seed: int) -> WitnessRecord:
    fac = factorize(u)
    omega = sum(fac.values())
    comp = (u >= 4) and (omega >= 2)
    div_ok = factorial_plus1_mod_zero(n, u) if u > 1 else False
    sq_ok = ((n + 1) ** 2 <= u) if n >= 0 else False
    m25_ok = u >= 25
    ratio = round(u / ((n + 1) ** 2), 6) if n >= 0 else 0.0
    pmin = min(fac.keys()) if fac else 0
    wilson = bool(comp and pmin > 0 and n == pmin - 1)

    if comp and div_ok and sq_ok and m25_ok:
        status = "DOGRULANMIS"
        reason = "bilesik u | (n!+1), (n+1)^2 <= u ve 25 <= u dogrulandi"
    else:
        reasons = []
        if not comp:
            reasons.append("u bilesik degil")
        if not div_ok:
            reasons.append("u | (n!+1) saglanmiyor")
        if not sq_ok:
            reasons.append("(n+1)^2 <= u saglanmiyor")
        if not m25_ok:
            reasons.append("25 <= u saglanmiyor")
        status = "REDDEDILMIS"
        reason = "; ".join(reasons)

    return WitnessRecord(
        u=u,
        n=n,
        factors=fac,
        omega=omega,
        is_composite=comp,
        divides_n_fact_plus_1=div_ok,
        sq_bound_ok=sq_ok,
        min25_bound_ok=m25_ok,
        ratio_u_over_n_plus_1_sq=ratio,
        wilson_triggered=wilson,
        method=method,
        seed=seed,
        ortools_version=ORTOOLS_VERSION,
        python_version=platform.python_version(),
        status=status,
        reason=reason,
    )


def exact_scan_prime_hits(x_limit: int) -> Tuple[Dict[int, List[Tuple[int, int]]], int]:
    """
    Exact prime-power divisor scan for all composite u < x_limit dividing n! + 1.
    Since (n+1)^2 <= u < x_limit, we only need n <= isqrt(x_limit - 1) - 1
    and primes 5 <= p <= (x_limit - 1) // 5.
    """
    n_max = math.isqrt(x_limit - 1) - 1
    p_max = (x_limit - 1) // 5
    primes = sieve_primes(p_max)
    hits: Dict[int, List[Tuple[int, int]]] = defaultdict(list)

    for p in primes:
        if p < 5:
            continue
        lim = min(p - 1, ((x_limit - 1) // p) - 1, n_max)
        if lim < 4:
            continue
        f = 1
        pm1 = p - 1
        for n in range(1, lim + 1):
            f = (f * n) % p
            if n >= 4 and f == pm1:
                e = 1
                pe = p
                while pe <= (x_limit - 1) // p:
                    next_pe = pe * p
                    if factorial_plus1_mod_zero(n, next_pe):
                        e += 1
                        pe = next_pe
                    else:
                        break
                hits[n].append((p, e))
    return hits, n_max


def generate_composite_divisors(hits: Dict[int, List[Tuple[int, int]]], x_limit: int) -> Dict[int, List[int]]:
    """Return mapping u -> sorted list of n such that u < x_limit is composite and u | (n! + 1)."""
    u_to_ns: Dict[int, List[int]] = defaultdict(list)
    for n, p_list in hits.items():
        stack: List[Tuple[int, int, int]] = [(0, 1, 0)]
        while stack:
            idx, cur, tot_e = stack.pop()
            if idx == len(p_list):
                if tot_e >= 2 and cur < x_limit:
                    u_to_ns[cur].append(n)
                continue
            p, e = p_list[idx]
            val = cur
            for a in range(e + 1):
                stack.append((idx + 1, val, tot_e + a))
                if val > (x_limit - 1) // p:
                    break
                val *= p
    for u in u_to_ns:
        u_to_ns[u].sort()
    return dict(u_to_ns)


def extended_prime_pool_for_n_range(n_max: int, prime_bound: int) -> Dict[int, List[Tuple[int, int]]]:
    """Build prime-factor pool of n! + 1 for n in [4, n_max] over all primes p <= prime_bound."""
    primes = sieve_primes(prime_bound)
    hits: Dict[int, List[Tuple[int, int]]] = defaultdict(list)
    for p in primes:
        if p < 5:
            continue
        lim = min(p - 1, n_max)
        if lim < 4:
            continue
        f = 1
        pm1 = p - 1
        for n in range(1, lim + 1):
            f = (f * n) % p
            if n >= 4 and f == pm1:
                e = 1
                if factorial_plus1_mod_zero(n, p * p):
                    e = 2
                    if factorial_plus1_mod_zero(n, p * p * p):
                        e = 3
                hits[n].append((p, e))
    return hits


def cpsat_optimize_witnesses(
    hits: Dict[int, List[Tuple[int, int]]],
    u_cap: int,
    seed: int = 1073,
) -> Dict[str, object]:
    """
    Use OR-Tools CP-SAT to solve two exact witness optimization problems:
      (1) Max prime-factor multiplicity Omega(u) for composite u < u_cap dividing n! + 1.
      (2) Min ratio u / (n+1)^2 (equivalently min log(u) - 2 log(n+1)) across n.
      (3) Negative infeasibility check for u < 25 (must be INFEASIBLE).
    """
    if cp_model is None:
        raise RuntimeError("ortools is not installed")

    SCALE = 100000
    log_cap = int(math.floor(SCALE * math.log(u_cap - 1)))

    neg_model = cp_model.CpModel()
    neg_vars = [neg_model.NewIntVar(0, 2, f"e_{p}") for p in [5, 7, 11, 13]]
    neg_model.Add(sum(neg_vars) >= 2)
    neg_model.Add(
        sum(v * int(math.floor(SCALE * math.log(p))) for v, p in zip(neg_vars, [5, 7, 11, 13]))
        <= int(math.floor(SCALE * math.log(24)))
    )
    neg_solver = cp_model.CpSolver()
    neg_solver.parameters.random_seed = seed
    neg_solver.parameters.num_search_workers = 1
    neg_status = neg_solver.StatusName(neg_solver.Solve(neg_model))

    best_omega_witnesses: List[WitnessRecord] = []
    tightest_ratio_witnesses: List[WitnessRecord] = []

    for n, p_list in sorted(hits.items()):
        tot_avail = sum(e for _, e in p_list)
        if tot_avail < 2:
            continue
        m1 = cp_model.CpModel()
        xs = [m1.NewIntVar(0, e, f"a_{i}") for i, (_, e) in enumerate(p_list)]
        m1.Add(sum(xs) >= 2)
        m1.Add(sum(x * int(math.floor(SCALE * math.log(p))) for x, (p, _) in zip(xs, p_list)) <= log_cap)
        m1.Maximize(sum(xs))
        s1 = cp_model.CpSolver()
        s1.parameters.random_seed = seed
        s1.parameters.num_search_workers = 1
        st1 = s1.Solve(m1)
        if st1 in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            u_val = 1
            for x, (p, _) in zip(xs, p_list):
                u_val *= p ** int(s1.Value(x))
            if u_val < u_cap:
                rec = verify_witness(u_val, n, method="CP-SAT_max_omega", seed=seed)
                if rec.omega >= 3:
                    best_omega_witnesses.append(rec)

        m2 = cp_model.CpModel()
        ys = [m2.NewIntVar(0, e, f"b_{i}") for i, (_, e) in enumerate(p_list)]
        m2.Add(sum(ys) >= 2)
        log_expr = sum(y * int(math.floor(SCALE * math.log(p))) for y, (p, _) in zip(ys, p_list))
        m2.Add(log_expr <= log_cap)
        m2.Minimize(log_expr)
        s2 = cp_model.CpSolver()
        s2.parameters.random_seed = seed
        s2.parameters.num_search_workers = 1
        st2 = s2.Solve(m2)
        if st2 in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            u_val = 1
            for y, (p, _) in zip(ys, p_list):
                u_val *= p ** int(s2.Value(y))
            if u_val < u_cap:
                rec = verify_witness(u_val, n, method="CP-SAT_min_ratio", seed=seed)
                tightest_ratio_witnesses.append(rec)

    best_omega_witnesses.sort(key=lambda r: (-r.omega, r.u))
    tightest_ratio_witnesses.sort(key=lambda r: (r.ratio_u_over_n_plus_1_sq, r.u))

    return {
        "seed": seed,
        "ortools_version": ORTOOLS_VERSION,
        "u_cap": u_cap,
        "negative_u_lt_25_status": neg_status,
        "negative_u_lt_25_label": "REDDEDILMIS" if neg_status == "INFEASIBLE" else "BEKLENMEYEN",
        "top_max_omega": [asdict(r) for r in best_omega_witnesses[:10]],
        "top_tightest_ratio": [asdict(r) for r in tightest_ratio_witnesses[:15]],
    }


def tabu_search_high_yield_n(
    hits: Dict[int, List[Tuple[int, int]]],
    n_min: int = 4,
    n_max: int = 2500,
    seed: int = 107302,
    iterations: int = 400,
    tabu_tenure: int = 25,
) -> Dict[str, object]:
    """
    Seeded Tabu Search over n in [n_min, n_max] maximizing composite witness yield.
    """
    rng = random.Random(seed)

    def score_n(n: int) -> Tuple[int, int]:
        plist = hits.get(n, [])
        if not plist:
            return (0, 0)
        total_div = 1
        for _, e in plist:
            total_div *= (e + 1)
        comp_cnt = max(0, total_div - 1 - len(plist))
        return (comp_cnt, len(plist))

    cur = rng.randint(n_min, n_max)
    tabu: Dict[int, int] = {}
    best_seen: Dict[int, Tuple[int, int]] = {}
    offsets = [-23, -19, -13, -11, -7, -5, -3, -2, -1, 1, 2, 3, 5, 7, 11, 13, 19, 23]

    for step in range(iterations):
        sc = score_n(cur)
        if sc[0] > 0:
            best_seen[cur] = sc
        tabu[cur] = step + tabu_tenure

        candidates = []
        for d in offsets:
            nxt = cur + d
            if n_min <= nxt <= n_max and tabu.get(nxt, -1) <= step:
                candidates.append((score_n(nxt), nxt))
        for _ in range(4):
            jmp = rng.randint(n_min, n_max)
            if tabu.get(jmp, -1) <= step:
                candidates.append((score_n(jmp), jmp))

        if not candidates:
            cur = rng.randint(n_min, n_max)
        else:
            candidates.sort(key=lambda item: (item[0], -item[1]), reverse=True)
            cur = candidates[0][1]

    ranked = sorted(best_seen.items(), key=lambda kv: (-kv[1][0], -kv[1][1], kv[0]))[:12]
    witnesses: List[Dict[str, object]] = []
    for n_val, (comp_cnt, p_cnt) in ranked:
        plist = hits[n_val]
        u_small = plist[0][0] ** 2 if plist[0][1] >= 2 else plist[0][0] * plist[1][0]
        rec = verify_witness(u_small, n_val, method="Tabu_high_yield_n", seed=seed)
        witnesses.append({
            "n": n_val,
            "prime_factors_in_pool": plist,
            "composite_divisor_count_in_pool": comp_cnt,
            "smallest_witness": asdict(rec),
        })

    return {
        "seed": seed,
        "n_range": [n_min, n_max],
        "iterations": iterations,
        "tabu_tenure": tabu_tenure,
        "top_high_yield_n": witnesses,
    }


def run_full_audit(x_limit: int = 1_000_000, ext_n_max: int = 2500, ext_p_max: int = 50_000) -> Dict[str, object]:
    t0 = time.time()

    hits, n_max_exact = exact_scan_prime_hits(x_limit)
    u_to_ns = generate_composite_divisors(hits, x_limit)
    sorted_us = sorted(u_to_ns.keys())

    w8_records = [verify_witness(u, u_to_ns[u][0], method="exact_verify_8_witnesses", seed=0) for u in EXISTING_8_WITNESSES]

    found_lt_5200 = [u for u in sorted_us if u < 5200]
    a256519_match = (found_lt_5200 == OEIS_A256519_LT_5200)
    min_n_seq_24 = [u_to_ns[u][0] for u in found_lt_5200]

    checkpoints = [25, 26, 100, 500, 1000, 5000, 5200, 10000, 50000, 100000, 500000, 1000000]
    checkpoints = [c for c in checkpoints if c <= x_limit]
    ax_table = []
    for c in checkpoints:
        cnt = sum(1 for u in sorted_us if u < c)
        wil = sum(1 for u in sorted_us if u < c and any(n == min(factorize(u).keys()) - 1 for n in u_to_ns[u]))
        ratio = round(math.log(cnt) / math.log(c), 6) if cnt > 0 and c > 1 else 0.0
        ax_table.append({"x": c, "A_x": cnt, "wilson_triggered": wil, "logA_over_logx": ratio})

    ext_hits = extended_prime_pool_for_n_range(ext_n_max, ext_p_max)
    cpsat_res = cpsat_optimize_witnesses(ext_hits, u_cap=10**8, seed=1073)
    tabu_res = tabu_search_high_yield_n(ext_hits, n_min=4, n_max=ext_n_max, seed=107302, iterations=400)

    negative_tests = [
        verify_witness(7, 3, method="negative_prime_divisor", seed=0),
        verify_witness(24, 4, method="negative_u_lt_25_non_divisor", seed=0),
        verify_witness(15, 4, method="negative_sq_bound_violation", seed=0),
        verify_witness(100, 9, method="negative_non_divisor", seed=0),
    ]

    payload = {
        "meta": {
            "eylem_hatti_id": 59914,
            "problem": "Erdos #1073 (FormalConjectures/ErdosProblems/1073.lean)",
            "oeis_reference": "A256519",
            "python_version": platform.python_version(),
            "ortools_version": ORTOOLS_VERSION,
            "x_limit_exact": x_limit,
            "n_max_exact": n_max_exact,
            "ext_n_max": ext_n_max,
            "ext_p_max": ext_p_max,
            "elapsed_sec": round(time.time() - t0, 3),
        },
        "existing_8_witnesses": [asdict(r) for r in w8_records],
        "a256519_lt_5200_exact_match": a256519_match,
        "a256519_lt_5200_count": len(found_lt_5200),
        "a256519_min_n_first_24": min_n_seq_24,
        "exact_ax_checkpoints": ax_table,
        "cpsat_optimization": cpsat_res,
        "tabu_search": tabu_res,
        "negative_rejected_cases": [asdict(r) for r in negative_tests],
    }
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    payload["sha256"] = digest
    return payload


if __name__ == "__main__":
    res = run_full_audit()
    print(json.dumps({
        "meta": res["meta"],
        "a256519_lt_5200_exact_match": res["a256519_lt_5200_exact_match"],
        "a256519_min_n_first_24": res["a256519_min_n_first_24"],
        "exact_ax_checkpoints": res["exact_ax_checkpoints"],
        "cpsat_negative_u_lt_25": res["cpsat_optimization"]["negative_u_lt_25_status"],
        "cpsat_top_omega": [(r["u"], r["n"], r["omega"], r["factors"], r["status"]) for r in res["cpsat_optimization"]["top_max_omega"][:5]],
        "cpsat_top_tightest": [(r["u"], r["n"], r["ratio_u_over_n_plus_1_sq"], r["factors"], r["status"]) for r in res["cpsat_optimization"]["top_tightest_ratio"][:8]],
        "tabu_top3": [(r["n"], r["composite_divisor_count_in_pool"], r["smallest_witness"]["u"], r["smallest_witness"]["status"]) for r in res["tabu_search"]["top_high_yield_n"][:5]],
        "negative_statuses": [(r["u"], r["n"], r["status"]) for r in res["negative_rejected_cases"]],
        "sha256": res["sha256"],
    }, indent=2, ensure_ascii=False))
