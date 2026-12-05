#!/usr/bin/env python3
"""
Independent COI=0 Neon Blind Referee Verification for OEIS-82837-296776-1.
Account: mulayimabi98 (COI=0 vs kaynak_hesap=hortazork@gmail.com)
Sequence: S(k) = sum_{x = a(k)}^{a(k+1)-1} (solutionCount(x) - x)
where a(k) is Rosen's sequence (Erdos Problem #954, OEIS A390642 with a(0)=0, a(1)=1).
Two independent engines:
  Engine 1: Direct brute-force definition of a(k) and R(x) = #{(i,j): 0<=i<=j, j>=1, a[i]+a[j]<=x}
  Engine 2: Incremental pair-sum histogram + sliding prefix sum up to k=100
"""
import hashlib
import json
import sys

EXPECTED_S_0_30 = [
    0, 0, 0, 1, 1, 1, 5, 2, 1, 1, 5, 9, 26, 14, 9, 18,
    10, 16, 9, 64, 5, 53, 20, 57, 35, 14, 74, 1, 138, 80, 6
]
EXPECTED_SHA256 = "42d774d6d05114686fa16fb99298289601d2f7d7daea0a37d1b67c75cc41d9fa"
OEIS_A390642_FIRST_32 = [
    1, 3, 5, 9, 13, 17, 24, 31, 38, 45, 53, 61, 75, 87, 97, 112,
    124, 139, 147, 175, 182, 205, 219, 242, 265, 277, 309, 313, 349, 378, 386, 430
]


def engine1_direct(max_k: int):
    a = [0, 1]
    pair_sums = [1, 2]
    while len(a) <= max_k + 1:
        n = 0
        while True:
            if sum(1 for s in pair_sums if s <= n) < n:
                break
            n += 1
        a.append(n)
        for v in a:
            pair_sums.append(v + n)

    def R(x: int) -> int:
        cnt = 0
        for j in range(1, len(a)):
            aj = a[j]
            if aj > x:
                break
            for i in range(j + 1):
                if a[i] + aj <= x:
                    cnt += 1
                else:
                    break
        return cnt

    S = [sum(R(x) - x for x in range(a[k], a[k + 1])) for k in range(max_k + 1)]
    return a[: max_k + 2], S


def engine2_incremental(max_k: int):
    a = [0, 1]
    freq = {1: 1, 2: 1}
    S = [0]
    cur_x = 1
    cur_R = freq.get(1, 0)
    assert cur_R == 1

    for k in range(1, max_k + 1):
        interval_excess = 0
        while True:
            diff = cur_R - cur_x
            if diff < 0:
                break
            interval_excess += diff
            cur_x += 1
            cur_R += freq.get(cur_x, 0)
        S.append(interval_excess)
        new_a = cur_x
        a.append(new_a)
        for v in a:
            s = v + new_a
            freq[s] = freq.get(s, 0) + 1
            if s <= cur_x:
                cur_R += 1
        assert cur_R == cur_x, f"Invariant R(a[k])==a[k] failed at k={k+1}"
    return a, S


def main():
    a1, s1 = engine1_direct(30)
    a2, s2 = engine2_incremental(100)
    assert a1 == a2[:32], "Engine 1 vs Engine 2 Rosen sequence mismatch!"
    assert s1 == s2[:31], "Engine 1 vs Engine 2 S(0..30) mismatch!"
    assert a2[1:33] == OEIS_A390642_FIRST_32, "Mismatch against OEIS A390642!"
    assert s1 == EXPECTED_S_0_30, f"Mismatch against candidate S(0..30): {s1}"
    h = hashlib.sha256(json.dumps(s1, separators=(",", ":")).encode()).hexdigest()
    assert h == EXPECTED_SHA256, f"SHA-256 mismatch: {h} != {EXPECTED_SHA256}"
    with open(__file__, "rb") as f:
        code_sha = hashlib.sha256(f.read()).hexdigest()
    print(json.dumps({
        "status": "OK",
        "code_sha256": code_sha,
        "terimler_sha256": h,
        "matched_k_0_30": True,
        "extended_k_31_100_count": len(s2) - 31,
        "S_31_60": s2[31:61],
        "S_61_100": s2[61:101],
        "a_101": a2[101]
    }))
    return 0


if __name__ == "__main__":
    sys.exit(main())
