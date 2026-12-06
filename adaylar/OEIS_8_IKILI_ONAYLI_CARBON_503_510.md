# 8x `IKILI_ONAYLI` OEIS Gonderim Paketi (`hakem_id = 503..510`) + `OEIS-54554-053679-1` (`CARBON_ONAY`, `hakem_id = 511`)

- **Paket Kodu**: `IS-KESIF-HTIGHT-CARBON-COI0`
- **Carbon COI=0 Hakem Hesabi**: `mahmutmaho3169@gmail.com` (Uretici `mulayimabi98@gmail.com` ve Neon Hakem `alpeinstein2018@gmail.com` disi; `OEIS-54554-053679-1` icin de uretici `alpeinstein2018@gmail.com` disi)
- **Maliyet**: `0.0000 USD`
- **SHA-256 Kanitlari**:
  - `tools/carbon_coi0_htight_and_oeis8_verifier.py`: `28df5eab4f006be9f18e623d1bcd3a1eb415ff5e75b3a98c4f30c017ba253292`
  - `tools/carbon_coi0_htight_and_oeis8_ext.cpp`: `75f6582cb538c20cbcaa07803a8dd840b50cb11c69eee62894b2add9f068e625`
  - `tests/test_carbon_coi0_htight_and_oeis8_verifier.py`: `49740d9cff7900fbf466a6b5f3515f20e4063b7f85b60deb8450b57a0c800e18`
  - `formal/CarbonRefereeFirefighterHtightAndOeis8Soundness.lean`: `338a577a8dfe08808a5cd40f33d3167ba5470d57a9248b813cd753a15c8ec3a1` (`lean --trust=0 -DwarningAsError=true` RC=0, `0 sorryAx`, `0 Classical.choice`, `0 Quot.sound`, `0 decide`)
  - `formal/FirefighterHandshakingAndBroadcastPartitionSoundness.lean`: `feeaabf7a27daf9487e3ecf28c3d1b166494d02aedd8147fc0308850f6612780` (`lean --trust=0 -DwarningAsError=true` RC=0)

## 1. `OEIS-03438-4F9CC6-1` (`IKILI_ONAYLI`: Neon #461, Carbon #503)

```text
%I A000000
%S A000000 1,1,2,3,7,11,29,48,136,231,683,1199,3638,6511,20131,36642,114777,211566,669440,1246487,3975757,7462958,23959172,45275451,146142349,277706667,900515669,1719313852,5597160010,10729886912
%N A000000 Number of unlabeled cographs on n vertices whose closed-neighborhood matrix A(G) + I_n is invertible over GF(2) (uniquely solvable Lights-Out games).
%C A000000 Under disjoint union, GF(2) nullity is additive, so this sequence is the Euler transform of the corresponding sequence for connected unlabeled cographs.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">erdos-kucuk-degerler</a>, GitHub (2026).
%Y A000000 Cf. A000084, A000669.
%K A000000 nonn
%O A000000 1,3
%A A000000 _Alp Albayrak_, Dec 06 2026
```

## 2. `OEIS-03438-4F9CC6-2` (`IKILI_ONAYLI`: Neon #462, Carbon #505)

```text
%I A000000
%S A000000 1,0,1,1,4,3,17,14,80,64,404,339,2153,1829,11917,10341,67948,59761,396263,352808,2353002,2115011,14177696,12847321,86465612,78881199,532718536,488798004,3310694956,3052813504
%N A000000 Number of connected unlabeled cographs on n vertices whose closed-neighborhood matrix A(G) + I_n is invertible over GF(2).
%C A000000 Computed in polynomial time via the 3-type (A, B0, B1) symmetric rank-1 (+J) involution over GF(2) along canonical cotrees.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">erdos-kucuk-degerler</a>, GitHub (2026).
%Y A000000 Cf. A000669.
%K A000000 nonn
%O A000000 1,5
%A A000000 _Alp Albayrak_, Dec 06 2026
```

## 3. `OEIS-03438-4F9CC6-3` (`IKILI_ONAYLI`: Neon #463, Carbon #504)

```text
%I A000000
%S A000000 1,3,8,27,83,301,1049,3956,14886,58133,228593,917929,3713906,15213557,62776607,261149606,1092907561,4601021422,19464207924,82718418307,352932964823,1511371254720,6493426109928,27982426318475,120917398340069,523831019573329
%N A000000 Total number of GF(2) quiet Lights-Out patterns summed over all unlabeled cographs on n vertices: Sum_{G} 2^(nullity_{GF(2)}(A(G) + I_n)).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">erdos-kucuk-degerler</a>, GitHub (2026).
%Y A000000 Cf. A000084.
%K A000000 nonn
%O A000000 1,2
%A A000000 _Alp Albayrak_, Dec 06 2026
```

## 4. `OEIS-04718-49CDF0-1` (`IKILI_ONAYLI`: Neon #464, Carbon #506)

```text
%I A000000
%S A000000 1,2,5,15,46,159,561,2090,7864,30690,120700,484387,1960191,8028919,33129095,137816697,576747422,2428007429,10271293409,43649982280,186237388352,797516574509,3426384342736,14765282303211,63802768766546,276399135008851
%N A000000 Total number of GF(2) quiet Lights-Out patterns summed over all connected unlabeled cographs on n vertices: Sum_{G connected} 2^(nullity_{GF(2)}(A(G) + I_n)).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">erdos-kucuk-degerler</a>, GitHub (2026).
%Y A000000 Cf. A000669.
%K A000000 nonn
%O A000000 1,2
%A A000000 _Alp Albayrak_, Dec 06 2026
```

## 5. `OEIS-04940-63E392-1` (`IKILI_ONAYLI`: Neon #465, Carbon #507)

```text
%I A000000
%S A000000 0,0,0,0,0,1,1,3,6,16,34,84,199,495,1213,3058,7704,19663
%N A000000 Number of non-radial unlabeled trees on n vertices (trees T with broadcast domination number gamma_b(T) < rad(T)).
%C A000000 At n = 6, the unique non-radial tree is the path P_6 (rad(P_6) = 3, gamma_b(P_6) = 2).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">erdos-kucuk-degerler</a>, GitHub (2026).
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 1,8
%A A000000 _Alp Albayrak_, Dec 06 2026
```

## 6. `OEIS-04940-63E392-2` (`IKILI_ONAYLI`: Neon #466, Carbon #508 — Zorunlu Ofset `%O 4,2`)

```text
%I A000000
%S A000000 1,2,5,8,13,19,28,39,54,74,99,132,174,228,295,382,488,624,790,999,1253,1572,1956,2433,3008,3715,4563,5601,6840,8346,10141,12307
%N A000000 Number of unlabeled trees on n >= 4 vertices with broadcast domination number gamma_b(T) = 2.
%C A000000 Decomposes into three disjoint structural families on n >= 4 vertices: (1) diameter-4 radius-2 trees in bijection with integer partitions of n - 1 having at least two parts >= 2, counted by A000041(n - 1) - (n - 1); (2) diameter-3 double stars, counted by floor((n - 2)/2); and (3) diameter-5 P_4-core trees dominated by two strength-1 broadcasts at distance 3, counted by floor((n - 4)/2).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">erdos-kucuk-degerler</a>, GitHub (2026).
%F A000000 a(n) = A000041(n - 1) - 2 - (n mod 2) for all n >= 4.
%Y A000000 Cf. A000041, A000055.
%K A000000 nonn,easy
%O A000000 4,2
%A A000000 _Alp Albayrak_, Dec 06 2026
```

## 7. `OEIS-13130-129292-1` (`IKILI_ONAYLI`: Neon #468, Carbon #509)

```text
%I A000000
%S A000000 1,0,1,0,2,1,3,3,7,4,8,6,17,8,27,24,40,43,85,81,167
%N A000000 GF(2) nullity of the closed-neighborhood matrix A(Gamma_n) + I of the Fibonacci cube Gamma_n (n >= 1).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">erdos-kucuk-degerler</a>, GitHub (2026).
%Y A000000 Cf. A000045.
%K A000000 nonn,more
%O A000000 1,5
%A A000000 _Alp Albayrak_, Dec 06 2026
```

## 8. `OEIS-13130-129292-2` (`IKILI_ONAYLI`: Neon #469, Carbon #510)

```text
%I A000000
%S A000000 0,0,1,0,1,4,2,2,7,4,5,18,8,14,37,28,33,106,40,74,203
%N A000000 GF(2) nullity of the closed-neighborhood matrix A(Lambda_n) + I of the Lucas cube Lambda_n (n >= 1, with |V(Lambda_1)| = 1).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">erdos-kucuk-degerler</a>, GitHub (2026).
%Y A000000 Cf. A000032.
%K A000000 nonn,more
%O A000000 1,6
%A A000000 _Alp Albayrak_, Dec 06 2026
```

## 9. `OEIS-54554-053679-1` (`CARBON_ONAY`: Carbon #511; COI=0 Neon 2. Hakem Devredildi)

```text
%I A000000
%S A000000 1,1,1,2,3,6,9,17,26,46,74,131,221,392,675,1192,2067,3636,6332,11125,19438,34141,59771,104950,183924,322860,566126,993635,1742907,3058865,5366555,9418162,16525327,29000828,50888671,89304919,156711722,275012560,482600290,846909223
%N A000000 Number of unlabeled trees on n vertices attaining the minimum total firefighter burned count max(1, 2*n - 2) (equivalently, caterpillars with no two vertices of degree >= 3 at distance 2).
%F A000000 G.f.: x*(1 - 2*x - 2*x^2 + 7*x^3 - 2*x^4 - 7*x^5 + 5*x^6 + 2*x^7 - 5*x^8 + 3*x^9 + 2*x^10 - 4*x^11 + 3*x^13 - 2*x^14 + x^16 - x^17) / ((1 - 2*x + x^2 - x^3)*(1 - x + x^3)*(1 - x^2 + x^3)*(1 - x^2 - x^3)*(1 - x^2 + x^6)).
%F A000000 For n >= 19, a(n) = 3*a(n-1) - 8*a(n-3) + 7*a(n-4) + 5*a(n-5) - 10*a(n-6) + 3*a(n-7) + 4*a(n-8) - 7*a(n-9) + 4*a(n-10) + 3*a(n-11) - 4*a(n-12) - a(n-13) + 3*a(n-14) - 2*a(n-15) + a(n-17) - a(n-18).
%K A000000 nonn,easy
%O A000000 1,4
%A A000000 _Alp Albayrak_, Dec 06 2026
```
