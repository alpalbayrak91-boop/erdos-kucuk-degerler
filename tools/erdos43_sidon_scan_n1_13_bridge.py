# SPDX-License-Identifier: MIT
"""Exact exhaustive Sidon & disjoint-difference Sidon pair scanner for Erdos Problem #43 (N = 1..13).

Resolves TRT-830A2B26 points (3) and (4) on BLG-BA5ECC4F:
- Persists the deterministic N=1..13 scanner on disk.
- Computes all 13 rows (N = 1..13): f(N), C(f(N),2), max_{A,B} (C(|A|,2)+C(|B|,2)),
  excess over C(f(N),2), trivial upper bound N-1, and canonical witnesses (A, B).
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Dict, List, Tuple


def pos_diffs(xs: List[int]) -> List[int]:
    return [xs[j] - xs[i] for i in range(len(xs)) for j in range(i + 1, len(xs))]


def is_strictly_sorted(xs: List[int]) -> bool:
    return all(xs[i] < xs[i + 1] for i in range(len(xs) - 1))


def is_sidon_in_range(xs: List[int], n: int) -> bool:
    if not is_strictly_sorted(xs):
        return False
    if any(x < 1 or x > n for x in xs):
        return False
    diffs = pos_diffs(xs)
    return len(diffs) == len(set(diffs))


def all_sidon_sets(n: int) -> List[Tuple[Tuple[int, ...], int]]:
    res: List[Tuple[Tuple[int, ...], int]] = [((), 0)]

    def dfs(start: int, cur: Tuple[int, ...], diff_mask: int) -> None:
        for x in range(start, n + 1):
            new_mask = 0
            ok = True
            for a in cur:
                bit = 1 << (x - a)
                if (diff_mask & bit) or (new_mask & bit):
                    ok = False
                    break
                new_mask |= bit
            if ok:
                nxt = cur + (x,)
                nm = diff_mask | new_mask
                res.append((nxt, nm))
                dfs(x + 1, nxt, nm)

    dfs(1, (), 0)
    return res


def scan_range(max_n: int = 13) -> List[Dict[str, object]]:
    rows: List[Dict[str, object]] = []
    for n in range(1, max_n + 1):
        sids = all_sidon_sets(n)
        f_n = max(len(s) for s, _ in sids)
        c_fn = f_n * (f_n - 1) // 2
        by_mask: Dict[int, Tuple[int, Tuple[int, ...]]] = {}
        for s, m in sids:
            c = len(s) * (len(s) - 1) // 2
            prev = by_mask.get(m)
            if prev is None or c > prev[0] or (c == prev[0] and s < prev[1]):
                by_mask[m] = (c, s)
        items = list(by_mask.items())
        best_sum = -1
        best_pair: Tuple[List[int], List[int]] = ([], [])
        for i, (m1, (c1, s1)) in enumerate(items):
            for m2, (c2, s2) in items[i:]:
                if (m1 & m2) == 0:
                    tot = c1 + c2
                    if tot > best_sum:
                        best_sum = tot
                        best_pair = (list(s1), list(s2))
        w_a, w_b = best_pair
        assert is_sidon_in_range(w_a, n)
        assert is_sidon_in_range(w_b, n)
        assert set(pos_diffs(w_a)).isdisjoint(pos_diffs(w_b))
        assert best_sum == len(w_a) * (len(w_a) - 1) // 2 + len(w_b) * (len(w_b) - 1) // 2
        assert best_sum <= n - 1
        rows.append(
            {
                "N": n,
                "f_N": f_n,
                "C_fN_2": c_fn,
                "max_pair_sum": best_sum,
                "excess_over_C_fN_2": best_sum - c_fn,
                "upper_bound_N_minus_1": n - 1,
                "witness_A": w_a,
                "witness_B": w_b,
                "total_sidon_subsets": len(sids),
            }
        )
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description="Erdos #43 exact Sidon pair scanner")
    parser.add_argument("--max-n", type=int, default=13)
    parser.add_argument("--out", type=str, default="")
    args = parser.parse_args()
    rows = scan_range(args.max_n)
    for r in rows:
        print(
            f"N={r['N']:2d} | f(N)={r['f_N']} | C(f(N),2)={r['C_fN_2']:2d} | "
            f"max_pair={r['max_pair_sum']:2d} | excess={r['excess_over_C_fN_2']:+d} | "
            f"N-1={r['upper_bound_N_minus_1']:2d} | A={r['witness_A']} B={r['witness_B']}"
        )
    payload = json.dumps({"max_n": args.max_n, "rows": rows}, indent=2, sort_keys=True) + "\n"
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(payload, encoding="utf-8")
        digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
        print(f"WROTE {out_path} sha256={digest}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
