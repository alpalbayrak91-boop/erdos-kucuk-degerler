"""
Modal 1.7.0 parallel runner & local verifier for sum-free Sidon sets S_SF(p) in Z/pZ
(41 <= p <= 109 extension + PATROLL 90/015,443 Known References JSON audit).
Paket: STRAT-A4E0CF10B2 | Konu: KONU-4-ONCU-ARGE-VITRIN | Maliyet: 0.00 USD.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

try:
    import modal
except ImportError:
    modal = None


def verify_sum_free_sidon_witness(p: int, witness: list[int]) -> bool:
    if len(witness) != len(set(witness)):
        return False
    if any(x <= 0 or x >= p for x in witness):
        return False
    sums: set[int] = set()
    wset = set(witness)
    for i, a in enumerate(witness):
        for j in range(i, len(witness)):
            s = (a + witness[j]) % p
            if s in sums or s in wset:
                return False
            sums.add(s)
    return True


def exact_s_sf_python(p: int) -> tuple[int, list[int]]:
    """Exact branch-and-bound for S_SF(p) in Z/pZ for odd prime p (WLOG 1 in A)."""
    best = [1]
    best_set: list[int] = [1]
    half1 = (1 + p) // 2

    def bt(start: int, cur: list[int], a_mask: int, used: int, forbid: int) -> None:
        k = len(cur)
        if k > best[0]:
            best[0] = k
            best_set[:] = cur
        blocked = used | a_mask | forbid
        cands: list[int] = []
        for x in range(start, p):
            if (blocked >> x) & 1:
                continue
            s2 = (2 * x) % p
            if (used | a_mask) & (1 << s2) or s2 == x:
                continue
            nm = 1 << s2
            ok = True
            for a in cur:
                s = (a + x) % p
                bit = 1 << s
                if (used | a_mask | nm) & bit or s == x:
                    ok = False
                    break
                nm |= bit
            if ok:
                cands.append(x)
        rem = len(cands)
        if k + rem <= best[0]:
            return
        for idx, x in enumerate(cands):
            if k + (rem - idx) <= best[0]:
                return
            nm = 1 << ((2 * x) % p)
            nf = forbid | (1 << (x // 2 if x % 2 == 0 else (x + p) // 2))
            for a in cur:
                nm |= 1 << ((a + x) % p)
                nf |= 1 << ((a - x) % p)
                nf |= 1 << ((x - a) % p)
            cur.append(x)
            bt(x + 1, cur, a_mask | (1 << x), used | nm, nf)
            cur.pop()

    bt(2, [1], 1 << 1, 1 << (2 % p), (1 << 0) | (1 << half1))
    return best[0], list(best_set)


if modal is not None:
    app = modal.App("alplab-ssf-p-41-109-audit")

    @app.function(cpu=1.0, timeout=300)
    def modal_solve_prime_shard(p: int) -> dict:
        val, wit = exact_s_sf_python(p)
        return {
            "p": p,
            "S_SF_p": val,
            "sf_witness": wit,
            "verified": verify_sum_free_sidon_witness(p, wit),
        }

    @app.local_entrypoint()
    def modal_main(primes_csv: str = "41,43,47,53,59,61") -> None:
        primes = [int(x.strip()) for x in primes_csv.split(",") if x.strip()]
        results = list(modal_solve_prime_shard.map(primes))
        print(json.dumps({"results": results, "cost_usd": 0.0}, indent=2))


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify S_SF(p) JSON dataset locally.")
    parser.add_argument(
        "--json",
        default=str(
            Path(__file__).resolve().parents[1]
            / "data"
            / "ssf_p_41_109_and_patroll_90015443_audit_STRAT-A4E0CF10B2.json"
        ),
    )
    args = parser.parse_args()
    data = json.loads(Path(args.json).read_text(encoding="utf-8"))
    rows = data["part2_sidon_sum_free_ssf_p"]["table"]
    for row in rows:
        p = row["p"]
        assert verify_sum_free_sidon_witness(p, row["sf_witness"]), f"Witness failed for p={p}"
        assert len(row["sf_witness"]) == row["S_SF_p"]
    print(f"OK: verified {len(rows)} primes (p={rows[0]['p']}..{rows[-1]['p']}), cost=0.00 USD")


if __name__ == "__main__":
    main()
