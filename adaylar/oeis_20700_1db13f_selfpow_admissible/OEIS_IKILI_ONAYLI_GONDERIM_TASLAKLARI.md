# OEIS-20700-1DB13F-1 & OEIS-20700-1DB13F-2 (IKILI_ONAYLI) Gonderim Paketi ve Taban-b d_min(b) Yeni Adayi

- **Durum**: `OEIS-20700-1DB13F-1` (`IKILI_ONAYLI`: Neon `hakem_id=932`, Carbon `hakem_id=935`) ve `OEIS-20700-1DB13F-2` (`IKILI_ONAYLI`: Neon `hakem_id=933`, Carbon `hakem_id=936`).
- **Maliyet**: 0.00 USD
- **Lean 4.36.0 Kaniti**: `formal/Oeis20700SelfPowAdmissibleStructure.lean` (`--trust=0 -DwarningAsError=true`, 9 evrensel teorem, 0 `sorryAx`).

## 1. OEIS-20700-1DB13F-1 (`S_selfpow`, `IKILI_ONAYLI`, b-file: `b_OEIS_20700_1DB13F_1_selfpow.txt`, n = 1..67)

```text
%I A000000
%S A000000 1,16,32,64,243,729,1024,4096,15625,78125,279936,5764801,16777216,
%T A000000 387420489,1000000000,25937424601,743008370688,1792160394037,
%U A000000 56693912375296,129746337890625,4503599627370496,374813367582081024
%N A000000 Positive integers n equal to d^k for some integer k >= 0, where d is the number of decimal digits of n.
%C A000000 Every positive fixed point n = A113010(n) of A113010 (namely n = 1 and n = 32 among all n < 10^100000) belongs to this sequence with exponent k equal to the sum of decimal digits of n.
%C A000000 For d = 1..5, the d-digit bands contribute 1, 3, 2, 2, 2 terms respectively; for every d >= 6, at most one exponent k satisfies 10^(d-1) <= d^k < 10^d (formalized in Lean 4), inducing an order-preserving bijection between terms >= 279936 and admissible digit counts d >= 6.
%C A000000 This sequence is infinite: for every r >= 0, d = 10^(3^r) divides 10^(10^(3^r) - 1) via k = (10^(3^r) - 1)/3^r, producing the exact d-digit term 10^(10^(3^r) - 1).
%H A000000 Alp Albayrak, <a href="/A000000/b000000.txt">Table of n, a(n) for n = 1..67</a>
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/formal/Oeis20700SelfPowAdmissibleStructure.lean">Pure-Init Lean 4.36.0 structural proofs and Python/C++17 verifiers</a>, GitHub (2026).
%e A000000 1 has d = 1 digit and 1 = 1^0; 16, 32, 64 have d = 2 digits and equal 2^4, 2^5, 2^6; 1000000000 has d = 10 digits and equals 10^9.
%o A000000 (Python)
%o A000000 def terms_up_to_digits(max_d):
%o A000000     out = [1]
%o A000000     for d in range(2, max_d + 1):
%o A000000         lo, hi, v = 10**(d - 1), 10**d, 1
%o A000000         while v < hi:
%o A000000             if v >= lo: out.append(v)
%o A000000             v *= d
%o A000000     return out
%Y A000000 Cf. A014950, A113010.
%K A000000 nonn,base
%O A000000 1,2
%A A000000 _Alp Albayrak_, Dec 12 2026
```

## 2. OEIS-20700-1DB13F-2 (`D_admissible`, `IKILI_ONAYLI`, b-file: `b_OEIS_20700_1DB13F_2_dadmissible.txt`, n = 1..1000)

```text
%I A000000
%S A000000 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,30,32,34,
%T A000000 36,37,38,39,41,43,45,47,48,50,52,54,56,57,59,61,63,64,66,68,69,71,
%U A000000 73,76,78,80,81,83,85,86,88,90,91,93,95,96,98,101,103,106,108,111
%N A000000 Positive integers d such that some integer power d^k (k >= 0) has d digits in base 10.
%C A000000 Every d in {1, ..., 16} is a term, while d = 17 is the least non-member (17^13 < 10^16 and 17^14 > 10^17). Coincides with A032966, A122937, and A204315 for the first 26 terms before diverging at a(27) = 37 (since 37^23 has 37 decimal digits).
%C A000000 For d >= 10, d is in the sequence if and only if the interval [(d - 1)/log_10(d), d/log_10(d)) of length 1/log_10(d) <= 1 contains an integer k; hence the counting function satisfies pi_adm(X) ~ (ln 10)*li(X) ~ X/log_10(X) (at X = 100000, pi_adm(100000) = 22180 vs 10 + int_{10}^{100000} dt/log_10(t) = 22169.26).
%C A000000 A power of 10, d = 10^m (m >= 1), belongs to this sequence if and only if m divides 10^m - 1 (i.e., m is in A014950). In particular, 10^(3^r) is a term for every r >= 0, while 10^m is absent whenever 2 | m or 5 | m.
%H A000000 Alp Albayrak, <a href="/A000000/b000000.txt">Table of n, a(n) for n = 1..1000</a>
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/formal/Oeis20700SelfPowAdmissibleStructure.lean">Pure-Init Lean 4.36.0 structural proofs and Python/C++17 verifiers</a>, GitHub (2026).
%F A000000 For d >= 2, d is a term iff floor((d - 1)/log_10(d)) < ceil(d/log_10(d)) - (1 if d is a rational power of 10 with integer d/log_10(d), else 0); equivalently ceil((d - 1)/log_10(d)) * log_10(d) < d.
%e A000000 d = 10 is a term because 10^9 = 1000000000 has 10 digits; d = 17 is not a term because 17^13 has 16 digits and 17^14 has 18 digits; d = 37 is a term because 37^23 = 132797410353908358548811859808970373 has 37 digits.
%o A000000 (Python)
%o A000000 def is_admissible(d):
%o A000000     if d == 1: return True
%o A000000     lo, hi, v = 10**(d - 1), 10**d, 1
%o A000000     while v < hi:
%o A000000         if v >= lo: return True
%o A000000         v *= d
%o A000000     return False
%Y A000000 Cf. A014950, A032966, A113010, A122937, A204315.
%K A000000 nonn,base
%O A000000 1,2
%A A000000 _Alp Albayrak_, Dec 12 2026
```

## 3. Yeni Cok-Tabanli Aday `d_min(b)` (b >= 2, b-file: `b_dmin_base_2_to_200.txt`)

- **OEIS_ADAY**: `3, 6, 7, 10, 8, 9, 16, 27, 17, 18, 17, 18, 24, 23, 24, 30, 29, 22, 23, 24, 28, 32, 33, 37, 41, 45, 49, 53, 57, 44, 42, 43, 62 | Smallest positive integer d such that no integer power d^k (k >= 0) has d digits in base b (offset 2) | tools/verify_carbon_OEIS_20700_1DB13F.py`
- **Yapisal Ozellik**: Her `b >= 2` icin `[1, b]` araligindaki tum tam sayilar kabul edilebilirdir (`admissibleBase_of_le_base`); `b = 2` icin `d_min(2) = 3` (`not_admissible_base2_three`), buna karsilik her `b >= 3` icin `(b + 1)^b < b^(b + 1)` Euler esitsizligi geregi `d = b + 1` daima kabul edilebilirdir ve `d_min(b) >= b + 2` alt siniri evrensel olarak gecerlidir (`admissibleBase_succ_of_three_le`).
