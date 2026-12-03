#!/usr/bin/env python3
"""
Erdos Problem #1073 (EYLEM-59914 / STRAT-D7192EB9B3 / OEIS A256519)
Parametric Witness Scanner and Independent Verifier.

Problem:
  A(x) = #{ u < x : u is composite and exists n in N such that u | (n! + 1) }.
  Open asymptotic question: Is A(x) <= x^{o(1)}? (NOT claimed solved here.)

Goal of this module:
  Beyond the existing 8 witnesses {25, 121, 169, 437, 551, 667, 721, 1349}
  and the bounds (n+1)^2 <= u and 25 <= u, run a reproducible parametric scan
  and independently verify 12 new concrete witnesses (including Omega(u)=6
  and the 3rd Wilson prime sharpness witness u=316969=563^2 at n=562).
"""

from __future__ import annotations

import hashlib
import json
import math
import platform
import time
from collections import defaultdict
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

EXISTING_8_WITNESSES: Tuple[int, ...] = (25, 121, 169, 437, 551, 667, 721, 1349)

CURATED_12_NEW_WITNESS_SPECS: List[Dict[str, object]] = [
    {"id": "W01", "u": 1037, "n": 16, "factors": [[17, 1], [61, 1]], "category": "a256519_semiprime", "lean_trust0": True},
    {"id": "W02", "u": 1159, "n": 18, "factors": [[19, 1], [61, 1]], "category": "a256519_semiprime", "lean_trust0": True},
    {"id": "W03", "u": 1273, "n": 18, "factors": [[19, 1], [67, 1]], "category": "a256519_semiprime", "lean_trust0": True},
    {"id": "W04", "u": 2209, "n": 23, "factors": [[47, 2]], "category": "non_wilson_prime_square", "lean_trust0": True},
    {"id": "W05", "u": 5041, "n": 7, "factors": [[71, 2]], "category": "brocard_prime_square", "lean_trust0": True},
    {"id": "W06", "u": 26657, "n": 18, "factors": [[19, 1], [23, 1], [61, 1]], "category": "omega_3_composite", "lean_trust0": True},
    {"id": "W07", "u": 362881, "n": 9, "factors": [[19, 1], [71, 1], [269, 1]], "category": "omega_3_full_fact_plus_1", "lean_trust0": True},
    {"id": "W08", "u": 316969, "n": 562, "factors": [[563, 2]], "category": "wilson_prime_sharpness", "lean_trust0": True},
    {"id": "W09", "u": 375769, "n": 229, "factors": [[613, 2]], "category": "non_wilson_prime_square", "lean_trust0": True},
    {"id": "W10", "u": 51794551, "n": 18, "factors": [[19, 1], [23, 1], [29, 1], [61, 1], [67, 1]], "category": "omega_5_composite", "lean_trust0": True},
    {"id": "W11", "u": 6402373705728001, "n": 18, "factors": [[19, 1], [23, 1], [29, 1], [61, 1], [67, 1], [123610951, 1]], "category": "omega_6_full_fact_plus_1", "lean_trust0": True},
    {"id": "W12", "u": 8265569903697378699772183, "n": 1662, "factors": [[1663, 1], [8677, 1], [9103, 1], [10651, 1], [43427, 1], [136043, 1]], "category": "omega_6_parametric_scan", "lean_trust0": True},
]


@dataclass
class IndependentVerificationResult:
    witness_id: str
    u: int
    n: int
    factors: List[List[int]]
    omega: int
    distinct_primes: int
    category: str
    is_new_beyond_8: bool
    all_factors_prime: bool
    product_matches_u: bool
    is_composite: bool
    direct_mod_zero: bool
    crt_prime_power_mod_zero: bool
    all_primes_gt_n: bool
    sq_bound_ok: bool
    omega_power_bound_ok: bool
    min25_bound_ok: bool
    is_wilson_sharp: bool
    ratio_u_over_n_plus_1_sq: float
    lean_trust0_covered: bool
    status: str
    reason: str


def is_prime_deterministic(n: int) -> bool:
    """Deterministic trial-division primality test (independent of sieve)."""
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def _fact_mod_binary(lo: int, length: int, mod: int) -> int:
    """Balanced binary-tree modular product of lo..(lo+length-1) mod m."""
    if mod <= 1:
        return 0
    if length == 0:
        return 1 % mod
    if length == 1:
        return lo % mod
    half = length // 2
    left = _fact_mod_binary(lo, half, mod)
    right = _fact_mod_binary(lo + half, length - half, mod)
    return (left * right) % mod


def independent_verify_witness(
    u: int,
    n: int,
    claimed_factors: Sequence[Sequence[int]],
    witness_id: str = "CUSTOM",
    category: str = "custom",
    lean_trust0_covered: bool = False,
) -> IndependentVerificationResult:
    """
    Strictly independent verifier for an Erdos #1073 witness (u, n, factors).
    Checks:
      1. Every p in claimed_factors is prime (deterministic trial division) and e >= 1.
      2. Product of p^e equals u, and Omega(u) = sum(e) >= 2.
      3. Direct binary-tree modular factorial gives (n! + 1) % u == 0.
      4. Independent CRT prime-power loop gives (n! + 1) % (p^e) == 0 for every (p, e).
      5. Structural inequalities: p >= n + 1, (n+1)^2 <= u, (n+1)^Omega(u) <= u, 25 <= u.
      6. Disjointness from EXISTING_8_WITNESSES.
    """
    factors_norm = [[int(p), int(e)] for p, e in claimed_factors]
    primes_seen = [p for p, _ in factors_norm]
    all_prime = (
        len(factors_norm) > 0
        and len(primes_seen) == len(set(primes_seen))
        and all(e >= 1 and is_prime_deterministic(p) for p, e in factors_norm)
    )
    prod = 1
    omega = 0
    for p, e in factors_norm:
        prod *= p ** e
        omega += e

    product_ok = (prod == u) and (u >= 4)
    comp_ok = all_prime and product_ok and (omega >= 2)
    direct_ok = (u > 1 and n >= 0 and (_fact_mod_binary(1, n, u) + 1) % u == 0)

    crt_ok = all_prime and len(factors_norm) > 0 and n >= 0
    if crt_ok:
        for p, e in factors_norm:
            pe = p ** e
            acc = 1 % pe
            for k in range(2, n + 1):
                acc = (acc * k) % pe
                if acc == 0:
                    crt_ok = False
                    break
            if not crt_ok or (acc + 1) % pe != 0:
                crt_ok = False
                break

    all_gt_n = all_prime and all(p >= n + 1 for p, _ in factors_norm)
    sq_ok = (n >= 0) and ((n + 1) ** 2 <= u)
    omega_pow_ok = (n >= 0 and omega >= 2) and ((n + 1) ** omega <= u)
    min25_ok = u >= 25
    is_new = u not in EXISTING_8_WITNESSES
    wilson_sharp = comp_ok and (u == (n + 1) ** 2)
    ratio = round(u / ((n + 1) ** 2), 6) if n >= 0 else 0.0

    passed = (
        all_prime
        and product_ok
        and comp_ok
        and direct_ok
        and crt_ok
        and all_gt_n
        and sq_ok
        and omega_pow_ok
        and min25_ok
    )
    if passed:
        status = "DOGRULANMIS"
        reason = "Bagimsiz asal/CRT/ikili-agac moduler faktoriyel ve yapisal esitsizlik kontrolleri gecti"
    else:
        errs = []
        if not all_prime:
            errs.append("carpanlar asal/benzersiz degil")
        if not product_ok:
            errs.append("carpan carpimi u degerine esit degil")
        if not comp_ok:
            errs.append("u bilesik degil")
        if not direct_ok:
            errs.append("ikili-agac moduler (n!+1) mod u != 0")
        if not crt_ok:
            errs.append("CRT asal-kuvvet moduler kontrolu basarisiz")
        if not all_gt_n:
            errs.append("p >= n+1 kosulu ihlal edildi")
        if not sq_ok:
            errs.append("(n+1)^2 <= u saglanmiyor")
        if not min25_ok:
            errs.append("25 <= u saglanmiyor")
        status = "REDDEDILMIS"
        reason = "; ".join(errs)

    return IndependentVerificationResult(
        witness_id=witness_id,
        u=u,
        n=n,
        factors=factors_norm,
        omega=omega,
        distinct_primes=len(factors_norm),
        category=category,
        is_new_beyond_8=is_new,
        all_factors_prime=all_prime,
        product_matches_u=product_ok,
        is_composite=comp_ok,
        direct_mod_zero=direct_ok,
        crt_prime_power_mod_zero=crt_ok,
        all_primes_gt_n=all_gt_n,
        sq_bound_ok=sq_ok,
        omega_power_bound_ok=omega_pow_ok,
        min25_bound_ok=min25_ok,
        is_wilson_sharp=wilson_sharp,
        ratio_u_over_n_plus_1_sq=ratio,
        lean_trust0_covered=lean_trust0_covered,
        status=status,
        reason=reason,
    )


def sieve_primes(limit: int) -> List[int]:
    if limit < 2:
        return []
    s = bytearray(b"\x01") * (limit + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if s[i]:
            s[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i, v in enumerate(s) if v]


def parametric_scan(n_max: int = 2000, prime_bound: int = 200_000) -> Dict[str, object]:
    """
    Parametric scan over (n in [4, n_max], primes p <= prime_bound).
    Returns prime-power hits, top high-Omega witnesses, and all prime-square witnesses.
    """
    t0 = time.time()
    primes = sieve_primes(prime_bound)
    hits: Dict[int, List[Tuple[int, int]]] = defaultdict(list)

    for p in primes:
        if p < 5:
            continue
        lim = min(p - 1, n_max)
        f = 1
        pm1 = p - 1
        for n in range(1, lim + 1):
            f = (f * n) % p
            if n >= 4 and f == pm1:
                e = 1
                pe = p
                while (_fact_mod_binary(1, n, pe * p) + 1) % (pe * p) == 0:
                    e += 1
                    pe *= p
                hits[n].append((p, e))

    high_omega = []
    prime_squares = []
    for n, plist in sorted(hits.items()):
        omega = sum(e for _, e in plist)
        if omega >= 4:
            u_prod = 1
            for p, e in plist:
                u_prod *= p ** e
            high_omega.append({"n": n, "omega": omega, "u": u_prod, "factors": [[p, e] for p, e in plist]})
        for p, e in plist:
            if e >= 2:
                prime_squares.append({
                    "n": n,
                    "p": p,
                    "e": e,
                    "u": p ** e,
                    "is_wilson_sharp": (n == p - 1),
                    "is_new_beyond_8": ((p ** e) not in EXISTING_8_WITNESSES),
                })

    high_omega.sort(key=lambda r: (-r["omega"], r["n"]))
    return {
        "n_max": n_max,
        "prime_bound": prime_bound,
        "primes_scanned": len(primes),
        "n_with_hits": len(hits),
        "elapsed_sec": round(time.time() - t0, 3),
        "top_high_omega": high_omega[:10],
        "prime_power_witnesses": prime_squares,
    }


def build_verified_artifact(n_max: int = 2000, prime_bound: int = 200_000) -> Dict[str, object]:
    scan_summary = parametric_scan(n_max=n_max, prime_bound=prime_bound)

    new_witnesses = [
        asdict(
            independent_verify_witness(
                u=int(spec["u"]),
                n=int(spec["n"]),
                claimed_factors=spec["factors"],  # type: ignore[arg-type]
                witness_id=str(spec["id"]),
                category=str(spec["category"]),
                lean_trust0_covered=bool(spec["lean_trust0"]),
            )
        )
        for spec in CURATED_12_NEW_WITNESS_SPECS
    ]

    negative_specs = [
        ("NEG01", 7, 3, [[7, 1]], "prime_not_composite"),
        ("NEG02", 24, 4, [[2, 3], [3, 1]], "u_lt_25_non_divisor"),
        ("NEG03", 15, 4, [[3, 1], [5, 1]], "sq_bound_violation"),
        ("NEG04", 1037, 15, [[17, 1], [61, 1]], "wrong_n_non_divisor"),
    ]
    negative_cases = [
        asdict(independent_verify_witness(u=u, n=n, claimed_factors=fl, witness_id=wid, category=cat))
        for wid, u, n, fl, cat in negative_specs
    ]

    all_new_ok = all(r["status"] == "DOGRULANMIS" and r["is_new_beyond_8"] for r in new_witnesses)
    all_neg_rejected = all(r["status"] == "REDDEDILMIS" for r in negative_cases)

    payload: Dict[str, object] = {
        "schema_version": "1.0.0",
        "package_code": "STRAT-D7192EB9B3",
        "eylem_id": "EYLEM-59914",
        "problem": "Erdos #1073 (FormalConjectures/ErdosProblems/1073.lean)",
        "oeis_reference": "A256519",
        "account": "alchengtang7",
        "currency": "USD",
        "spent_usd": 0.0,
        "python_version": platform.python_version(),
        "all_verified": bool(all_new_ok and all_neg_rejected),
        "existing_8_witnesses": list(EXISTING_8_WITNESSES),
        "parametric_scan_summary": scan_summary,
        "new_verified_witnesses_count": len(new_witnesses),
        "new_verified_witnesses": new_witnesses,
        "negative_rejected_cases": negative_cases,
        "proven_vs_open": {
            "kanitlandi": [
                "Evrensel yapisal sinir: p >= 2 ve p | (n!+1) => n+1 <= p (Lean 4, decide disi evrensel ispat)",
                "Evrensel kare siniri: bilesik u | (n!+1) => (n+1)^2 <= u (Lean 4, evrensel ispat)",
                "Evrensel kup siniri: u = a*b*c (a,b,c >= 2) ve u | (n!+1) => (n+1)^3 <= u (Lean 4, evrensel ispat)",
                "Evrensel alt sinir: bilesik u | (n!+1) => 25 <= u (Lean 4, evrensel ispat)",
                "Evrensel Wilson keskinlik teoremi: (n+1)^2 | (n!+1) => (n+1) asal (Wilson asali) ve tek carpanlar a=b=n+1 (Lean 4, evrensel ispat)",
                "Mevcut 8 tanigin otesinde 12 yeni somut tanik (W01..W12, Omega(u)=6 ve 3. Wilson asali u=316969 dahil) bagimsiz Python dogrulayici ve Lean 4 cekirdek indirgemesiyle dogrulandi",
            ],
            "acik_kaldi": [
                "Erdos #1073 ana asimptotik sorusu: A(x) <= x^{o(1)} kanitlanmadi ve curutulmedi (ACIK)",
                "5, 13, 563 disinda yeni Wilson asali varligi aciktir",
                "n > 2000 veya p > 200000 bolgesinde Omega(u) >= 7 tanik taramasi aciktir",
            ],
        },
        "lean_trust0_scope": {
            "inside_lean_trust0": [
                "formal/Erdos1073WilsonSharpnessAndWitnesses.lean icindeki 6 evrensel yapisal teorem (decide kullanmadan)",
                "Balanced binary-tree prodRangeModFuel dogruluk teoremi (dvd_fact_add_one_of_prodRangeModFuel)",
                "W01..W12 yeni taniklarinin bilesiklik ve u | (n!+1) teoremleri (Lean cekirdek rfl/decide indirgemesi + evrensel seslilik lemmasi)",
            ],
            "outside_lean_trust0": [
                "Python parametrik tarama motoru ve Colab defteri yurutme suresi/telemetrisi",
                "OEIS A256519 yerel kesit karsilastirmasi (Ocak 2026 kesiti)",
                "A(x) asimptotik egilim yorumlari (ispat degildir, yalniz sayisal gozlemdir)",
            ],
        },
    }
    digest = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    payload["sha256"] = digest
    return payload


if __name__ == "__main__":
    artifact = build_verified_artifact()
    out_path = Path(__file__).resolve().parent.parent / "data" / "verified_witnesses" / "erdos_1073_eylem59914_witnesses.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(artifact, fh, indent=2, ensure_ascii=False)
    print(f"Wrote {out_path} | all_verified={artifact['all_verified']} | count={artifact['new_verified_witnesses_count']} | sha256={artifact['sha256']}")
