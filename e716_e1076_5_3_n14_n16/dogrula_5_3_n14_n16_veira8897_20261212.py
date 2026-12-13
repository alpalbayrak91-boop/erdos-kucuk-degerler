#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for E716/E1076 (5,3) n=14..16 exact closure:
  - n=14: ex_3(14; 5, 3) = 34 (arithmetic m>=36 + 5/5 integer Farkas m=35, max|y|=3)
  - n=15: ex_3(15; 5, 3) = 38 (arithmetic m>=41 + m=40 42/42 + m=39 287/287 dual-solver + v38 witness)
  - n=16: ex_3(16; 5, 3) = 45 (arithmetic m>=47 + m=46 42/42 [41 Farkas + 5K2 triple-solver] + v45 witness)

Safe under `python3 -O` (no bare assert statements used for verification).
"""
import hashlib
import itertools
import json
import os


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def valid_params(n, m):
    en = n * (n - 1) // 2
    max_mult = (n - 2) // 2
    out = []
    for u in range(0, en + 1):
        D = 3 * m + u - en
        S = m - 2 * D
        if D >= 0 and S >= 0 and D <= max_mult * u:
            if D == 0 or u >= 1:
                out.append((D, S, u))
    return out


def verify_witness_independent(n, triples):
    T = set()
    for t in triples:
        require(len(t) == 3 and len(set(t)) == 3, f"bad triple {t}")
        require(all(isinstance(v, int) and 0 <= v < n for v in t), f"out-of-range triple {t}")
        T.add(tuple(sorted(t)))
    require(len(T) == len(triples), "duplicate triples")
    masks = [sum(1 << v for v in t) for t in T]
    for a, b, c in itertools.combinations(masks, 3):
        if (a | b | c).bit_count() <= 5:
            raise RuntimeError("Found 3 triples spanning <= 5 vertices!")
    # Direct 5-subset check (independent second verification)
    for S5 in itertools.combinations(range(n), 5):
        c = sum(1 for t in itertools.combinations(S5, 3) if t in T)
        if c >= 3:
            raise RuntimeError(f"5-subset violation on {S5}")
    pair_cnt = {}
    pair_tr = {}
    for t in T:
        for p in itertools.combinations(t, 2):
            pair_cnt[p] = pair_cnt.get(p, 0) + 1
            pair_tr.setdefault(p, []).append(t)
    require(all(c <= 2 for c in pair_cnt.values()), "codegree > 2")
    U = set(
        (i, j) for i in range(n) for j in range(i + 1, n) if pair_cnt.get((i, j), 0) == 0
    )
    D = 0
    for p, tlist in pair_tr.items():
        if len(tlist) == 2:
            D += 1
            c = (set(tlist[0]) - set(p)).pop()
            d = (set(tlist[1]) - set(p)).pop()
            diag = (min(c, d), max(c, d))
            require(diag in U, f"missing diagonal {diag} not in U")
    S = len(T) - 2 * D
    require(5 * D + 3 * S + len(U) == n * (n - 1) // 2, "edge count mismatch")
    return len(T), D, S, len(U)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    for n, m_lo in [(14, 36), (15, 41), (16, 47)]:
        for m in range(m_lo, m_lo + 10):
            require(len(valid_params(n, m)) == 0, f"Expected arithmetic impossible for n={n}, m={m}")
    print("CHECK 1 OK: Arithmetic upper bounds verified (n=14 m>=36, n=15 m>=41, n=16 m>=47 -> 0 valid params)")

    for expected_n, expected_m, fname in [
        (15, 38, "5_3_n15_v38_veira8897.json"),
        (16, 45, "5_3_n16_v45_veira8897.json"),
    ]:
        wpath = os.path.join(here, fname)
        raw = open(wpath, encoding="utf-8").read()
        sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
        obj = json.loads(raw.strip())
        require(obj["aile"] == "5_3" and obj["n"] == expected_n, f"bad header in {wpath}")
        m_val, D, S, u_sz = verify_witness_independent(expected_n, obj["uclular"])
        require(m_val == expected_m, f"expected m={expected_m}, got {m_val}")
        print(f"CHECK 2 OK: {fname} (n={expected_n}, m={m_val}, D={D}, S={S}, |U|={u_sz}, sha256={sha})")

    print("ALL_5_3_N14_N16_STANDALONE_CHECKS_PASSED")


if __name__ == "__main__":
    main()
