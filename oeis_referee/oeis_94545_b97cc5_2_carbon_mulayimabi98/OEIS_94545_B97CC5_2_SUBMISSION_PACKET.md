# OEIS-94545-B97CC5-2 Submission Draft & Dual COI=0 Referee Dossier (Carbon + Neon)

- **Candidate ID:** `OEIS-94545-B97CC5-2`
- **Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Dual Independent Referee Status:**
  - **COI=0 Neon Referee (`hakem_id = 981`):** `ONAY` (`mahokardas1`, `FLEX-202612180711-91A472`, 2026-12-18)
  - **COI=0 Carbon Referee:** `ONAY` (`mulayimabi98`, `Gemini 4 Carbon`, `FLEX-202612180711-E6AFE2`, 2026-12-18)
- **OEIS Match Verification:** Local OEIS 2026-01 (`392,167` sequences) = `0` matches; Live `oeis.org` JSON API (`HTTP 200`, `application/json`, positive control `A000045` = `10` matches) = `0` matches across `R=1..12`, `R=5..14`, `R=13..20`, `R=16..20`, first differences, plateau-deduplicated sequence, even/odd slices, and `8m` plateau slice.

## Proposed OEIS Entry Fields

```text
%N A_CANDIDATE GF(2)-rank of the 2^(n+8) X 2^(n+8) Set Cover threshold incidence matrix M_{n+8, n} indexed by subsets A, B of {1, ..., n+8} with M[A, B] = 1 iff A union B = {1, ..., n+8} and |A intersect B| >= n, for n >= 1.
%S A_CANDIDATE 256,496,628,1092,1094,1822,2062,3214,3214,4846,5226,7546,7548,10628
%T A_CANDIDATE 11180,15276,15276,20476,21232,27840,27842,35962,36954,46938,46938
%U A_CANDIDATE 58906,60166,74518,74520,91392,92952,112792,112792,135752,137644
%O A_CANDIDATE 1,1
%C A_CANDIDATE Under row/column complementation U = [n+8] \ A, V = [n+8] \ B, M_{n+8, n} has the same GF(2)-rank as the bounded disjointness incidence matrix D_{n+8, 8}[U, V] = [U intersect V = empty and |U| + |V| <= 8].
%C A_CANDIDATE Exhibits exact twin plateaus a(8*m + 1) = a(8*m) (e.g., a(8) = a(9) = 3214, a(16) = a(17) = 15276, a(24) = a(25) = 46938) and near-plateaus a(8*m + 5) = a(8*m + 4) + 2 (e.g., a(4) = 1092, a(5) = 1094; a(12) = 7546, a(13) = 7548; a(20) = 27840, a(21) = 27842).
%C A_CANDIDATE In the 5-step anti-diagonal staircase elimination (W_8<->W_0, W_7<->W_1, W_6<->K_1+W_2, W_5<->K_2+W_3, K_3+W_4), every individual layer rank (r_0, r_1, r_2, r_3, r_4) satisfies r_j(8*m + 1) = r_j(8*m) = binomial(8*m + 8, j) for j = 0..4.
%F A_CANDIDATE Period-8 degree-4 binomial quasi-polynomial: let h = n + 8 and C(m) for m = n mod 8 be: C(0) = (2,2,2,2,1), C(1) = (1,1,1,1,1), C(2) = (1,0,1,2,1), C(3) = (1,2,2,1,1), C(4) = (1,2,2,2,1), C(5) = (2,1,1,1,1), C(6) = (2,0,1,2,1), C(7) = (2,2,2,1,1); then a(n) = Sum_{k=0..4} C(n mod 8)_k * binomial(n + 8, k).
%F A_CANDIDATE G.f.: x*(256 + 240*x - 124*x^2 + 224*x^3 - 642*x^4 - 216*x^5 + 486*x^6 - 24*x^7 + 20*x^8 - 48*x^9 - 96*x^10 - 160*x^11 + 614*x^12 + 280*x^13 - 458*x^14 + 88*x^15 - 312*x^16 - 128*x^17 + 256*x^18) / ((1 - x)^5 * (1 + x)^4 * (1 + x^2)^3 * (1 + x^4)).
%F A_CANDIDATE Minimal order-19 linear recurrence for n >= 20: a(n) = a(n-1) + a(n-2) - a(n-3) + 2*a(n-4) - 2*a(n-5) - 2*a(n-6) + 2*a(n-7) - 2*a(n-12) + 2*a(n-13) + 2*a(n-14) - 2*a(n-15) + a(n-16) - a(n-17) - a(n-18) + a(n-19).
%e A_CANDIDATE For n = 1 (h = 9), D_{9, 8}[U, V] differs over GF(2) from the 512 X 512 full disjointness matrix [U intersect V = empty] only along the anti-diagonal V = {1..9} \ U, yielding GF(2)-rank a(1) = 256.
%o A_CANDIDATE (Python)
%o A_CANDIDATE from math import comb
%o A_CANDIDATE COEFFS = ((2,2,2,2,1),(1,1,1,1,1),(1,0,1,2,1),(1,2,2,1,1),(1,2,2,2,1),(2,1,1,1,1),(2,0,1,2,1),(2,2,2,1,1))
%o A_CANDIDATE def a(n):
%o A_CANDIDATE     c = COEFFS[n & 7]
%o A_CANDIDATE     return sum(c[k] * comb(n + 8, k) for k in range(5))
%K A_CANDIDATE nonn,easy
%A A_CANDIDATE _Alp Albayrak_, Dec 18 2026
```
