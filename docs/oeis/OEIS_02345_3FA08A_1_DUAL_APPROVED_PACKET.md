# OEIS-02345-3FA08A-1 Dual-Approved (NEON + CARBON COI=0) Submission Packet

- **Candidate ID:** `OEIS-02345-3FA08A-1`
- **Producer Account:** `mahokardas1@gmail.com` (`IS-KESIF-01`, `2026-12-11`)
- **NEON Blind Referee (`COI=0`):** `hakem_id = 938` (`gugilokan7@gmail.com`, `ONAY`, `2026-12-12`)
- **CARBON Blind Referee (`COI=0`):** `mahmutmaho3169@gmail.com` (`Carbon`, `FLEX-202612121947-E33795`, `ONAY`, `2026-12-17`)
- **Canonical 64-Term JSON SHA-256:** `c70beaefcea466165bf8325e1b6753851bec19a28af88606c601843720bfbb2c`
- **Extended 144-Term JSON SHA-256:** `49cca2ff01675419a6c3beea291f20221cd40d073bd7954cef26918cd9478c8b`
- **Local OEIS 2026-01 (`392,167` sequences) & Live `oeis.org` JSON API (`2026-12-17`):** `0` matches (`HTTP 200`, JSON `null` across full prefix, shifted prefix, and odd-modulus subsequence `a(2m-1)`).
- **Compute Cost:** `0.00 USD`

## OEIS Style-Sheet Ready Draft (`%I` .. `%A`)

```text
%I A000000
%S A000000 1,1,1,2,1,3,2,4,1,5,1,6,1,7,4,8,2,9,1,10,5,11,3,12,1,13,1,14,1,15,8,16,5,17,4,18,1,19,7,20,3,21,5,22,4,23,5,24,2,25,11,26,1,27,6,28,5,29,1,30,1,31,16,32
%T A000000 10,33,1,34,6,35,4,36,16,37,4,38,4,39,3,40,1,41,1,42,21,43,7,44,16,45,13,46,17,47,7,48,4,49,5,50,1,51,4,52,17,53,1,54,8,55,7,56,9,57,6,58,24,59,11,60,1,61,20,62,1,63,32,64
%U A000000 20,65,1,66,14,67,4,68,5,69,1,70,7,71,7,72
%N A000000 Maximum size of a subset A of Z/nZ avoiding all modular Mersenne differences, i.e., (x - y) mod n != (2^k - 1) mod n for all distinct x, y in A and all k >= 1.
%C A000000 Equivalently, independence number alpha(G_n) of the undirected circulant Cayley graph G_n = Cay(Z/nZ, S_n) with generator set S_n = ({(2^k - 1) mod n : k >= 1} union {-(2^k - 1) mod n : k >= 1}) \ {0}.
%C A000000 For all m >= 1, a(2*m) = m, achieved by the even coset {0, 2, ..., 2*m - 2} since every Mersenne number 2^k - 1 (k >= 1) is odd, while 2^1 - 1 = 1 partitions Z/(2*m)Z into m adjacent pairs.
%C A000000 a(n) = 1 if and only if n in {1, 2} or n is an odd prime power p^e for which 2 is a primitive root modulo p^e (ord_n(2) = phi(n); cf. A001122 and A217045). In particular, if n = u*v with coprime odd u, v >= 3, then choosing x == -1 (mod u) and x == 1 (mod v) makes both x + 1 and 1 - x non-units in Z/nZ, so {0, x} is difference-free and a(n) >= 2.
%C A000000 For Mersenne moduli n = 2^r - 1 (A000225), the quarter-even coset {0, 2, ..., 2^(r-1) - 2} proves a(2^r - 1) >= 2^(r-2) for all r >= 2, and equality a(2^r - 1) = 2^(r-2) holds for r = 2..7 (n = 3, 7, 15, 31, 63, 127: a(n) = 1, 2, 4, 8, 16, 32), strictly below the floor of the Hoffman-Delsarte spectral bound (1, 2, 5, 12, 26, 55).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/feat/FLEX-202612121947-E33795/data/oeis_02345_3fa08a_1_bfile_1_144.txt">Table of n, a(n) for n = 1..144</a>.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/feat/FLEX-202612121947-E33795/tools/carbon_coi0_oeis_02345_mersenne_cayley_verifier.py">Clean-room Python/CP-SAT/HiGHS verifier and Pure-Init Lean 4 structural proofs</a>, GitHub (2026).
%F A000000 a(2*m) = m for all m >= 1.
%F A000000 a(2^r - 1) >= 2^(r-2) for all r >= 2 (with equality verified for 2 <= r <= 7).
%e A000000 For n = 7, the powers of 2 mod 7 are {1, 2, 4}, so the nonzero modular Mersenne differences and their negatives form S_7 = {1, 3, 4, 6}; G_7 is the complement of C_7, and {0, 2} is a maximum difference-free subset, giving a(7) = 2.
%e A000000 For n = 15, S_15 = {1, 3, 7, 8, 12, 14}, and {0, 2, 4, 13} (or {0, 2, 4, 6}) is a maximum difference-free subset of size a(15) = 4.
%o A000000 (Python)
%o A000000 def a(n):
%o A000000     if n <= 1: return n
%o A000000     if n % 2 == 0: return n // 2
%o A000000     seen, cur = set(), 2 % n
%o A000000     while cur not in seen:
%o A000000         seen.add(cur); cur = (cur * 2) % n
%o A000000     diffs = {d for p in seen for d in ((p - 1) % n, (1 - p) % n) if d}
%o A000000     if len(diffs) == n - 1: return 1
%o A000000     full = (1 << n) - 1
%o A000000     comp = [full ^ (1 << u) ^ sum(1 << ((u + d) % n) for d in diffs) for u in range(n)]
%o A000000     best = 1
%o A000000     def expand(cand, sz):
%o A000000         nonlocal best
%o A000000         if not cand:
%o A000000             if sz > best: best = sz
%o A000000             return
%o A000000         order, bounds, rem, col = [], [], cand, 0
%o A000000         while rem:
%o A000000             col += 1; av = rem
%o A000000             while av:
%o A000000                 lsb = av & -av; v = lsb.bit_length() - 1
%o A000000                 rem ^= lsb; av = (av ^ lsb) & ~comp[v]
%o A000000                 order.append(v); bounds.append(col)
%o A000000         for i in range(len(order) - 1, -1, -1):
%o A000000             if sz + bounds[i] <= best: return
%o A000000             v = order[i]; bit = 1 << v; nxt = cand & comp[v]
%o A000000             if nxt:
%o A000000                 if sz + 1 + nxt.bit_count() > best: expand(nxt, sz + 1)
%o A000000             elif sz + 1 > best: best = sz + 1
%o A000000             cand ^= bit
%o A000000     expand(comp[0], 1)
%o A000000     return best
%Y A000000 Cf. A000225, A001122, A217045.
%K A000000 nonn
%O A000000 1,4
%A A000000 Alp Albayrak, Dec 17 2026
```
