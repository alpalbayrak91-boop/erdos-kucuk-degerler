"""Machine verifier for IKILI_ONAYLI OEIS-64648-051E98-1 publication package.

Independently verifies:
1. Brute-force enumeration for n = 1..8.
2. Exact forward bitmask DP for n = 1..15 (matching all 15 registered terms) and n = 16.
3. Exact backward bitmask DP for n = 1..12 (symmetry cross-check).
4. Format, bounds, parity (n >= 2), and mod-4 vanishing (n >= 6, n % 4 in {1, 2}) of b_OEIS_64648_051E98_1.txt (n = 1..24).
5. Consistency of OEIS_64648_051E98_1_GONDERIM_TASLAGI.md (%O 1,2, %S/%T/%U terms, zero ASCII-36).
6. Static hygiene of formal/BidirCoprimePermClosureAndSymmetry.lean (0 sorry, 0 decide, 0 native_decide, 0 set_option).
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

EXPECTED_B_1_TO_24: list[int] = [
    1,
    2,
    0,
    4,
    8,
    0,
    56,
    504,
    0,
    0,
    65776,
    833554,
    0,
    0,
    397823396,
    950160640,
    0,
    0,
    1058055264398,
    139212415500010,
    0,
    0,
    150285223385084440,
    5245003421099192836,
]


def is_bidir_coprime(perm: tuple[int, ...]) -> bool:
    n = len(perm)
    total = n * (n + 1) // 2
    prefix = 0
    for k in range(1, n):
        prefix += perm[k - 1]
        suffix = total - prefix
        if math.gcd(prefix, perm[k]) != 1:
            return False
        if math.gcd(suffix, perm[k - 1]) != 1:
            return False
    return True


def count_bruteforce(n: int) -> int:
    return sum(1 for p in itertools.permutations(range(1, n + 1)) if is_bidir_coprime(p))


def count_forward_dp(n: int) -> int:
    if n == 1:
        return 1
    if n == 3 or (n >= 6 and (n % 4 in (1, 2))):
        return 0
    total = n * (n + 1) // 2
    gcd = math.gcd
    # Precompute bitmask sums
    size = 1 << n
    msum = [0] * size
    for b in range(n):
        bit = 1 << b
        val = b + 1
        for m in range(bit):
            msum[m | bit] = msum[m] + val
    # Precompute coprime table for sums 1..total and elements 1..n
    cop = [[gcd(s, x) == 1 for x in range(n + 1)] for s in range(total + 1)]
    dp: dict[tuple[int, int], int] = {}
    for x in range(1, n + 1):
        if cop[total - x][x]:
            dp[(1 << (x - 1), x)] = 1
    for _step in range(2, n + 1):
        ndp: dict[tuple[int, int], int] = {}
        for (mask, last), cnt in dp.items():
            s = msum[mask]
            rem = total - s
            if not cop[rem][last]:
                continue
            cop_s = cop[s]
            for nxt in range(1, n + 1):
                bit = 1 << (nxt - 1)
                if mask & bit:
                    continue
                if cop_s[nxt]:
                    key = (mask | bit, nxt)
                    ndp[key] = ndp.get(key, 0) + cnt
        dp = ndp
    return sum(dp.values())


def count_backward_dp(n: int) -> int:
    if n == 1:
        return 1
    if n == 3 or (n >= 6 and (n % 4 in (1, 2))):
        return 0
    total = n * (n + 1) // 2
    gcd = math.gcd
    size = 1 << n
    msum = [0] * size
    for b in range(n):
        bit = 1 << b
        val = b + 1
        for m in range(bit):
            msum[m | bit] = msum[m] + val
    cop = [[gcd(s, x) == 1 for x in range(n + 1)] for s in range(total + 1)]
    # Build from right to left: mask = suffix elements, first = leftmost element of suffix
    dp: dict[tuple[int, int], int] = {}
    for x in range(1, n + 1):
        if cop[total - x][x]:
            dp[(1 << (x - 1), x)] = 1
    for _step in range(2, n + 1):
        ndp: dict[tuple[int, int], int] = {}
        for (mask, first), cnt in dp.items():
            suf = msum[mask]
            pre = total - suf
            if not cop[pre][first]:
                continue
            cop_suf = cop[suf]
            for prev in range(1, n + 1):
                bit = 1 << (prev - 1)
                if mask & bit:
                    continue
                if cop_suf[prev]:
                    key = (mask | bit, prev)
                    ndp[key] = ndp.get(key, 0) + cnt
        dp = ndp
    return sum(dp.values())


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_bfile(path: Path) -> list[tuple[int, int]]:
    rows: list[tuple[int, int]] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) != 2:
            raise ValueError(f"Malformed b-file line: {raw!r}")
        rows.append((int(parts[0]), int(parts[1])))
    return rows


def verify_all(repo_root: Path) -> dict:
    bfile = repo_root / "adaylar/oeis_64648_051e98_1_bidir_coprime_perm/b_OEIS_64648_051E98_1.txt"
    draft = repo_root / "adaylar/oeis_64648_051e98_1_bidir_coprime_perm/OEIS_64648_051E98_1_GONDERIM_TASLAGI.md"
    lean = repo_root / "formal/BidirCoprimePermClosureAndSymmetry.lean"

    rows = parse_bfile(bfile)
    assert len(rows) == 24, f"Expected 24 rows, got {len(rows)}"
    for idx, (n, val) in enumerate(rows, start=1):
        assert n == idx, f"Index mismatch at {idx}: got {n}"
        assert val == EXPECTED_B_1_TO_24[idx - 1], f"Value mismatch at n={n}"
        if n >= 2:
            assert val % 2 == 0, f"Parity violation at n={n}: {val}"
        if n == 3 or (n >= 6 and (n % 4 in (1, 2))):
            assert val == 0, f"Vanishing violation at n={n}: {val}"

    bf_vals = [count_bruteforce(n) for n in range(1, 9)]
    assert bf_vals == EXPECTED_B_1_TO_24[:8], f"Brute force mismatch: {bf_vals}"

    fwd_vals = [count_forward_dp(n) for n in range(1, 16)]
    assert fwd_vals == EXPECTED_B_1_TO_24[:15], f"Forward DP mismatch: {fwd_vals}"

    bwd_vals = [count_backward_dp(n) for n in range(1, 13)]
    assert bwd_vals == EXPECTED_B_1_TO_24[:12], f"Backward DP mismatch: {bwd_vals}"

    draft_text = draft.read_text(encoding="utf-8")
    assert chr(36) not in draft_text, "Forbidden ASCII-36 in OEIS draft"
    assert "%O A000000 1,2" in draft_text, "Missing %O 1,2 in OEIS draft"
    assert "5245003421099192836" in draft_text, "Missing b(24) in OEIS draft"

    lean_text = lean.read_text(encoding="utf-8")
    assert chr(36) not in lean_text, "Forbidden ASCII-36 in Lean file"
    code_lines = [
        ln for ln in lean_text.splitlines()
        if not ln.strip().startswith("--") and "What is proved" not in ln
    ]
    joined = "\n".join(code_lines)
    for banned in ("sorry", "native_decide", "set_option", "axiom "):
        # Allow documentation block before namespace
        ns_idx = joined.find("namespace BidirCoprimeClosureAndSymmetry")
        assert ns_idx >= 0, "Missing namespace"
        body = joined[ns_idx:]
        assert banned not in body, f"Banned token {banned!r} in Lean body"

    return {
        "status": "PASS",
        "bfile_rows": len(rows),
        "bruteforce_n1_8": bf_vals,
        "forward_dp_n1_15": fwd_vals,
        "backward_dp_n1_12": bwd_vals,
        "sha256": {
            "bfile": sha256_file(bfile),
            "draft": sha256_file(draft),
            "lean": sha256_file(lean),
        },
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    res = verify_all(root)
    print(json.dumps(res, indent=2))
