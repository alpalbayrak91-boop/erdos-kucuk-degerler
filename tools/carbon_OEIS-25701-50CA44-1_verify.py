#!/usr/bin/env python3
"""Independent Carbon blind-referee verifier for OEIS-25701-50CA44-1.

Definition (offset 1):
    a(n) = smallest m >= 1 such that {p_n, p_{n+1}, ..., p_{n+m}} covers
    all residue classes modulo some prime q <= m + 1.

Two independent algorithms are executed and cross-checked:
  1. Direct definition search over all primes q <= m + 1.
  2. Number-theoretic reduction over candidate moduli q = p_k (k >= n),
     exploiting the fact that 0 mod q occurs in a set of primes iff q is in the set.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys


CLAIMED_TERMS_30 = [
    1, 2, 5, 6, 15, 21, 20, 35, 42, 56,
    74, 73, 78, 77, 105, 104, 110, 152, 151, 195,
    194, 193, 216, 215, 214, 272, 271, 300, 299, 298,
]


def sieve_odd_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0] = flags[1] = 0
    for even in range(4, limit + 1, 2):
        flags[even] = 0
    p = 3
    while p * p <= limit:
        if flags[p]:
            step = 2 * p
            for mult in range(p * p, limit + 1, step):
                flags[mult] = 0
        p += 2
    return [2] + [x for x in range(3, limit + 1, 2) if flags[x]]


def compute_direct(primes: list[int], n_max: int) -> tuple[list[int], list[int]]:
    terms: list[int] = []
    witnesses: list[int] = []
    for n in range(1, n_max + 1):
        start = n - 1
        m = 1
        while True:
            window = primes[start : start + m + 1]
            found_q = None
            for q in primes:
                if q > m + 1:
                    break
                if len({val % q for val in window}) == q:
                    found_q = q
                    break
            if found_q is not None:
                terms.append(m)
                witnesses.append(found_q)
                break
            m += 1
    return terms, witnesses


def compute_reduced(primes: list[int], n_max: int) -> list[int]:
    terms: list[int] = []
    for start in range(n_max):
        best_end: int | None = None
        k = start
        while True:
            q = primes[k]
            min_possible_end = max(k, start + q - 1)
            if best_end is not None and min_possible_end >= best_end:
                break
            residues: set[int] = set()
            r = start
            while True:
                if best_end is not None and r >= best_end:
                    break
                residues.add(primes[r] % q)
                if len(residues) == q and (r - start + 1) >= q:
                    best_end = r
                    break
                r += 1
            k += 1
        assert best_end is not None
        terms.append(best_end - start)
    return terms


def main() -> int:
    primes = sieve_odd_primes(250_000)
    direct_terms, witnesses = compute_direct(primes, 40)
    reduced_terms = compute_reduced(primes, 40)

    if direct_terms != reduced_terms:
        print("ERROR: independent methods disagree", file=sys.stderr)
        return 1
    if direct_terms[:30] != CLAIMED_TERMS_30:
        print("ERROR: mismatch against claimed terms", file=sys.stderr)
        return 1

    self_sha256 = hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()
    terms_json = json.dumps(direct_terms[:30], separators=(",", ":"))
    terms_csv = ",".join(map(str, direct_terms[:30]))

    report = {
        "aday_id": "OEIS-25701-50CA44-1",
        "hakem_ailesi": "carbon",
        "ofset": 1,
        "kod_cikis_kodu": 0,
        "kod_sha256": self_sha256,
        "dogrulanan_terimler_30": direct_terms[:30],
        "ek_terimler_31_40": direct_terms[30:40],
        "tanik_asallar_30": witnesses[:30],
        "terimler_json_sha256": hashlib.sha256(terms_json.encode("utf-8")).hexdigest(),
        "terimler_csv_sha256": hashlib.sha256(terms_csv.encode("utf-8")).hexdigest(),
        "exact_match_30": True,
        "dual_method_match_40": True,
    }
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
