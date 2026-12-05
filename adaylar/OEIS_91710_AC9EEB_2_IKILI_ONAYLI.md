# OEIS-91710-AC9EEB-2 (`IKILI_ONAYLI`, Ofset `3,1`)

- **Durum**: `IKILI_ONAYLI` (Neon COI=0 `hakem_id=328`, `veira8897` + Carbon COI=0 `hakem_id=345`, `fsporkulubu9`; `uyusmazlik_ozeti={}`).
- **Kaynak Paket**: `FLEX-202612051720-DBC767` / `FLEX-202612052107-C1F543` (`terimler_sha256=14a7ef7e5c0e7e0ed40da0b23a055649640ec9ba62c034459fbf37d47068908f`).
- **Maliyet**: `0.0000 USD` (`chr(36)=0`).
- **Bagimsiz Dogrulama Betikleri**:
  - Neon COI=0: `tools/k10_mobius_prism_kemeny_neon_coi0_verifier.py` (`exit_code=0`)
  - Carbon COI=0: `tools/k10_mobius_kemeny_carbon_coi0_verifier.py` (`exit_code=0`, indirgenmis payda kapali formu ve mod-6 sadelesme yasasi `n=3..30`)
  - Lean 4.36.0 Kanitlari: `formal/Konu10Kesif01MobiusPrismKemeny.lean` ve `formal/Konu10MobiusKemenyParityReduction.lean` (`--trust=0 -DwarningAsError=true`, `0 sorry`)
- **OEIS Tarama**: Yerel OEIS 2026-01 (392,167 dizi) ve canli `oeis.org` aramasi: `0` eslesme.

```text
%I A000000
%S A000000 2,28,22,52,82,388,34,724,1142,5404,4262,10084,5302,75268,59362,140452,221542,1048348
%N A000000 Denominators of Kemeny's constant K(M_{2n}) for the 3-regular Mobius ladder graph M_{2n} on 2n vertices (n >= 3).
%C A000000 Also the reduced denominators of (n^2 - 1)/4 + 3*n*U_{n-1}(2)/(2*(T_n(2) + 1)). Non-monotonic drops occur whenever n == 3 (mod 6) due to 3-adic cancellation between n and U_{(n-1)/2}(2) - U_{(n-3)/2}(2); for instance at n = 9, U_4(2) - U_3(2) = 209 - 56 = 153 = 9*17 collapses the denominator from 388 (at n = 8) to 34 = 2*17, and at n = 15 it drops from 10084 (at n = 14) to 5302.
%F A000000 For n = 2*m with 4 | n: a(n) = (4*T_m(2)) / gcd(m, T_m(2)).
%F A000000 For n = 2*m with n == 2 (mod 4): a(n) = (2*T_m(2)) / gcd(m, T_m(2)).
%F A000000 For odd n = 2*m + 1: a(n) = (2*(U_m(2) - U_{m-1}(2))) / gcd(n, U_m(2) - U_{m-1}(2)).
%e A000000 Fractions K(M_{2n}) for n = 3..9 are 9/2, 201/28, 227/22, 725/52, 1481/82, 8799/388, 945/34.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">Verification scripts and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 A. Azimi and M. Farrokhi D. G., <a href="https://arxiv.org/abs/2306.10497">Resistance distance in ladder-like graphs</a>, arXiv:2306.10497 [math.CO], 2023.
%H A000000 S. Faught, M. Kempton, and A. Knudson, <a href="https://arxiv.org/abs/2108.01061">Resistance distance, Kirchhoff index, and Kemeny's constant in flower graphs</a>, arXiv:2108.01061 [math.CO], 2021.
%Y A000000 Cf. A001075 (Chebyshev T_n(2)), A001353 (Chebyshev U_{n-1}(2)).
%K A000000 nonn,frac
%O A000000 3,1
%A A000000 _Alp Albayrak_, Dec 05 2026
```
