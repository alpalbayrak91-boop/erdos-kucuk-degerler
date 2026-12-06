# OEIS Submission Draft: OEIS-64648-051E98-1 (IKILI_ONAYLI)

- **Status**: `IKILI_ONAYLI` (Neon COI=0 `hakem_id=333` + Carbon COI=0 `hakem_id=483`; `uyusmazlik_ozeti={}`). Ready for OEIS slot; NOT externally submitted.
- **Author / Kunye**: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477.
- **AI Disclosure**: Computations, Lean 4.36.0 proofs, and verification scripts were developed with AI assistance (Gemini/Claude); Alp Albayrak takes full responsibility for all mathematical claims and code.
- **Novelty Check (2026-12-06)**: 0 matches in local OEIS 2026-01 snapshot (392,167 sequences) and 0 matches on `site:oeis.org` web search.
- **b-file**: `adaylar/oeis_64648_051e98_1_bidir_coprime_perm/b_OEIS_64648_051E98_1.txt` (`n = 1..24`).
- **Lean 4.36.0 Proof**: `formal/BidirCoprimePermClosureAndSymmetry.lean` (Pure-Init, 9 universal theorems, no `sorry`, no `decide`, no `native_decide`, no `set_option`).

## OEIS Internal Format Draft

```text
%I A000000
%S A000000 1,2,0,4,8,0,56,504,0,0,65776,833554,0,0,397823396,950160640,0,0,
%T A000000 1058055264398,139212415500010,0,0,150285223385084440,
%U A000000 5245003421099192836
%N A000000 Number of permutations p(1),...,p(n) of {1,...,n} such that gcd(Sum_{i=1..k} p(i), p(k+1)) = 1 and gcd(Sum_{i=k+1..n} p(i), p(k)) = 1 for all 1 <= k <= n-1.
%C A000000 Bidirectional prefix-suffix coprime permutations of {1..n}.
%C A000000 Theorem (Universal Vanishing): a(n) = 0 for n = 3 and for all n >= 6 with n == 1 or 2 (mod 4). Proof: For n == 1, 2 (mod 4), the total sum S = n*(n+1)/2 is odd. When n >= 6, at least one of the three even numbers {2, 4, 6} occupies an interior position i (2 <= i <= n-1); coprimality forces both the prefix sum before p(i) and the suffix sum after p(i) to be odd, making S = prefix + p(i) + suffix even, a contradiction. For n = 3, S = 6 forces both endpoints p(1) and p(3) to be coprime to 6, leaving only 1, impossible.
%C A000000 Theorem (Evenness for n >= 2): Reversing p maps any valid permutation to a distinct valid permutation (fixed-point-free involution), so a(n) is even for all n >= 2.
%C A000000 Both theorems are machine-verified in Pure-Init Lean 4.36.0 (formal/BidirCoprimePermClosureAndSymmetry.lean); values a(1..24) were cross-checked by brute force (n <= 9), forward bitmask DP, and backward bitmask DP in Python and C++17 (__uint128_t).
%H A000000 Alp Albayrak, <a href="/A000000/b000000.txt">Table of n, a(n) for n = 1..24</a>
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/formal/BidirCoprimePermClosureAndSymmetry.lean">Pure-Init Lean 4.36.0 proofs and Python/C++17 verification scripts</a>, GitHub (2026).
%e A000000 a(1) = 1: (1) vacuously satisfies the condition.
%e A000000 a(2) = 2: (1, 2) and (2, 1).
%e A000000 a(3) = 0: S = 6, so both endpoints must be coprime to 6, impossible.
%e A000000 a(4) = 4: (1, 4, 2, 3), (3, 2, 4, 1), (1, 2, 4, 3), (3, 4, 2, 1).
%e A000000 a(5) = 8: the two even numbers {2, 4} must occupy the two endpoints, leaving (2,1,3,5,4), (2,1,5,3,4), (2,3,5,1,4), (2,5,3,1,4) and their reverses.
%o A000000 (Python)
%o A000000 from math import gcd
%o A000000 def a(n):
%o A000000     if n == 1: return 1
%o A000000     if n == 3 or (n >= 6 and (n % 4 in (1, 2))): return 0
%o A000000     total = n * (n + 1) // 2
%o A000000     dp = {(1 << (x - 1), x): 1 for x in range(1, n + 1) if gcd(total - x, x) == 1}
%o A000000     for step in range(2, n + 1):
%o A000000         ndp = {}
%o A000000         for (mask, last), cnt in dp.items():
%o A000000             s = sum(i + 1 for i in range(n) if (mask >> i) & 1)
%o A000000             for nxt in range(1, n + 1):
%o A000000                 if (mask >> (nxt - 1)) & 1: continue
%o A000000                 if gcd(s, nxt) == 1 and gcd(total - s, last) == 1:
%o A000000                     key = (mask | (1 << (nxt - 1)), nxt)
%o A000000                     ndp[key] = ndp.get(key, 0) + cnt
%o A000000         dp = ndp
%o A000000     return sum(dp.values())
%Y A000000 Cf. A000142, A307507.
%K A000000 nonn,more,hard
%O A000000 1,2
%A A000000 _Alp Albayrak_, Dec 06 2026
```
