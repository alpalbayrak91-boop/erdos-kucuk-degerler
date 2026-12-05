#!/usr/bin/env python3
"""Independent verifier for STRAT-BD5047C3C9 Erdos #770 q == 1 (mod 8) full sieve JSON."""

from __future__ import annotations

import hashlib
import json
import math
import sys
from pathlib import Path

SMALL_PRIMES = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
]

EXPECTED_TERMS = [
    1, 3, 11, 35, 155, 239, 779, 2855, 5279, 9095,
    15695, 183395, 2040179, 6268859, 15353039, 18207995,
    41318159, 60146939, 65743379, 1464955799,
]

EXPECTED_SHA256 = "36168e854cf5e140467f28ad8d1469234af8889308f01a2908574b7337506800"


def is_prime_det64(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def mult_order(a: int, q: int, m: int, factors: dict[str, int]) -> int:
    ord_a = m
    for p_str in factors:
        p = int(p_str)
        while ord_a % p == 0 and pow(a, ord_a // p, q) == 1:
            ord_a //= p
    return ord_a


def verify_report(json_path: Path) -> dict:
    data = json.loads(json_path.read_text(encoding="utf-8"))
    assert data["paket_kodu"] == "STRAT-BD5047C3C9"
    assert data["status"] == "PASS"
    assert data["dogrulanan_terimler"] == EXPECTED_TERMS
    canonical_sha = hashlib.sha256(
        json.dumps(data["dogrulanan_terimler"], separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    assert canonical_sha == EXPECTED_SHA256 == data["dogrulanan_terimler_sha256"]

    summary = data["sieve_summary"]
    total_gt5m = summary["total_eliminated_primes_gt5m"]
    assert total_gt5m == 132275220
    assert summary["cross_check_primes_le5m"] == 87027
    assert summary["counterexamples_found"] == 0
    assert summary["all_k14_to_k20_uncontested_in_range"] is True

    # Exact partition checks across bands, fail_hist, and e_hist
    bands = data["band_counts"]
    assert bands[0]["primes_q1mod8"] == 87027
    assert sum(b["primes_q1mod8"] for b in bands[1:]) == total_gt5m
    assert sum(data["fail_hist_gt5m"].values()) == total_gt5m
    assert sum(data["e_hist_gt5m"].values()) == total_gt5m

    # Re-verify every high-run candidate (r >= 7) in (5M, 11.72B]
    cands = data["high_run_candidates_gt5m_verified"]
    assert len(cands) == 68
    r7_cnt = 0
    r8_cnt = 0
    for c in cands:
        q, e, m, r = c["q"], c["e"], c["m"], c["r"]
        assert 5_000_000 < q <= 11_719_646_393
        assert q % 8 == 1 and is_prime_det64(q)
        assert (q - 1) == (1 << e) * m and (m & 1) == 1
        prod = 1
        for p_str, exp in c["m_factors"].items():
            p_int = int(p_str)
            assert is_prime_det64(p_int)
            prod *= p_int ** exp
        assert prod == m
        lcm_ord = 1
        for j in range(r):
            pj = SMALL_PRIMES[j]
            assert pow(pj, m, q) == 1
            oj = mult_order(pj, q, m, c["m_factors"])
            assert oj == c["orders"][str(pj)]
            lcm_ord = math.lcm(lcm_ord, oj)
        assert pow(SMALL_PRIMES[r], m, q) != 1
        assert lcm_ord == c["lcm_order_n"]
        assert c["eliminated_against_k1_20"] is True
        assert c["contradictions"] == []
        if r == 7:
            r7_cnt += 1
        elif r == 8:
            r8_cnt += 1
        else:
            raise AssertionError(f"Unexpected r={r} for q={q}")
    assert r7_cnt == 57 and r8_cnt == 11

    # Re-verify all 20 claimed terms
    claimed = data["claimed_20_terms_verified"]
    assert len(claimed) == 20
    for item in claimed:
        n = item["n"]
        p = item["p_witness"]
        assert p == 2 * n + 1 and is_prime_det64(p)
        if item["k"] >= 2:
            assert p % 8 == 7
        r = item["r"]
        for j in range(r):
            assert pow(SMALL_PRIMES[j], n, p) == 1
        assert pow(SMALL_PRIMES[r], n, p) != 1
        assert item["h_witness"] == SMALL_PRIMES[r]
        assert item["lcm_order"] == n

    return {
        "status": "VERIFIED",
        "total_gt5m": total_gt5m,
        "candidates_verified": len(cands),
        "r7_count": r7_cnt,
        "r8_count": r8_cnt,
        "claimed_terms_verified": len(claimed),
    }


def main() -> int:
    default_path = Path(__file__).resolve().parents[1] / "data" / "erdos770_q1mod8_full_sieve_STRAT-BD5047C3C9.json"
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else default_path
    res = verify_report(target)
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
