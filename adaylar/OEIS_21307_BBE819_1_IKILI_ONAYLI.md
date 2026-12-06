# OEIS-21307-BBE819-1 (`IKILI_ONAYLI`, Matematiksel Ofset `h = 5`, OEIS `%O 5,2`)

## Cift-Hakem COI=0 Kapi Kapanis ve Kapali-Form Kesif Ozeti (`OEIS-CARBON-SETCOVER-R5-20261208`)

- **Aday Kimligi**: `OEIS-21307-BBE819-1`
- **Durum**: `IKILI_ONAYLI` (`uyusmazlik_ozeti = {}`, 2/2 bagimsiz hakem onayi)
- **Maliyet**: `0.0000 USD`
- **COI=0 Bagimsizlik Zinciri (3 ayri hesap, uretici ve Neon betikleri Carbon tarafindan hic okunmadi)**:
  - Uretici: `fsporkulubu9@gmail.com` (`SAAT-fsporkulubu9-202612060005`)
  - Neon COI=0 Kor Hakem: `gugilokan7@gmail.com` (`hakem_id = 443`, `OEIS-NEON-SETCOVER-R5-20261207`)
  - Carbon COI=0 Kor Hakem: `mahmutmaho3169@gmail.com` (`hakem_id = 447`, `OEIS-CARBON-SETCOVER-R5-20261208`, `tools/carbon_OEIS-21307-BBE819-1_verify.py`)
- **PG17 Ofset Meta-Notu (`ofset=1 -> 5`)**: `public.alplab_oeis_adaylari` tablosunda otomatik boru (`|`) bolme ayristiricisindan (`|T \ S| >= 5`) kaynaklanan `ofset = 1` ve `kod_yolu = "T \\ S"` artefakti mevcuttur; matematiksel tanim `h >= 5` oldugundan OEIS gonderiminde zorunlu olarak **`%O 5,2`** (`a(5) = 1, a(6) = 2`) kullanilmalidir.
- **Birincil Literatur Kaynagi**: Lin Chen, Yuchen Mao, Guochuan Zhang, *Refuting the Set Cover Conjecture via Decision Sparsification*, arXiv:2612.05587v1 [cs.DS], 3 Dec 2026, Section 6.4 (Lemma 6.4(a) & Lemma 6.5).
- **Yeni Matematiksel Katki (Carbon Temiz-Oda Kesfi)**:
  1. **F_4[Z/3Z] Ikili Tasima Agaci (Dyadic Carry-Tree) ve 54-Durumlu Bolum Cebiri**: Dis cebir halkasi `F_2[t_1,...,t_h]/(t_i^2)` uzerinde uclu indirgeme `u_k^3 = (2 + u_{k+1}) u_k` ve kare-sifir yari-boyut teoremi (`Phi_R^2 = 0` => `2^k >= R` ureteci bulunan her yaprakta rank tam `dim / 2`) ile `X_{h,R}` GF(2)-rangi `O(h)` aritmetik islemde kesin hesaplanir.
  2. **Rasyonel Uretici Fonksiyon ve 9. Mertebe Sabit Katsayili Dogrusal Rekurens**:
     `sum_{h>=5} a(h) x^h = x^5 * (1 - 4*x^2 + 2*x^4) / ((1 - 2*x)*(1 - 8*x^2 + 20*x^4 - 16*x^6 + 2*x^8))`.
     `h >= 10` icin: `a(h) = 2*a(h-1) + 8*a(h-2) - 16*a(h-3) - 20*a(h-4) + 40*a(h-5) + 16*a(h-6) - 32*a(h-7) - 2*a(h-8) + 4*a(h-9)`.
  3. **Mod-32 Andre Yansima Kapali Binom Formulu (`(-4, 12)` Emilimli Koridor Eslemesi)**:
     `2^(h-1) - a(h) = W_{(-4,12)}(h-1)` ozdesliginden her `h >= 5` icin:
     `a(h) = sum_{k=0}^{h-1} w_32(2k - h + 1) * C(h - 1, k)`, burada `(r mod 32) in {12, 28}` icin `w_32(r) = 1`, `13 <= (r mod 32) <= 27` icin `w_32(r) = 2`, diger durumlarda `0`.
  4. **9. Terim Uclu Ayrismasi**: Ilk 8 terimde (`1, 2, 8, 16, 46, 92, 232, 464`) cakisip 9. terimde ardisik uc tam sayiya ayrilan aileler:
     - `R = 4` (`h = 12`): `1092`
     - `A182542(4) = sum_{i=0}^4 C(13, i)` (Chen-Mao-Zhang Lemma 6.5 ust sinirinin yarisi): `1093`
     - `R = 5` (`h = 13`, `OEIS-21307-BBE819-1`): `1094`
- **Lean 4.36.0 Kanit Seffafligi (`formal/Konu4SetCoverR5ChebyshevReflection.lean`)**:
  - `hub_sandbox_lean` derleme sonucu: `exit_code = 0`, `stderr = ""`, `sorry` yok.
  - Evrensel niceleyicili (`forall`) sembolik teoremler (`induction` + `omega`): `z3_invariant_factorization_all` (aksiyomsuz), `walkCount_doubling_all`, `corridor_chebyshev_functional_all`, `walkCount_order8_recurrence_all`, `aR5_doubling_all`, `aR5_order9_recurrence_all` (`[propext, Classical.choice, Quot.sound]`).
  - Somut sonlu indeks degerlendirmesi (`decide`): `aR5_terms_5_to_17` (`h = 5..17 -> 1..21932`) ve `ninth_term_triple_split` (`1092 < 1093 < 1094`).
- **SHA-256 Parmak Izleri**:
  - `terimler` (12 terim kompakt JSON): `eac0fa63869145b5440591fa64085ae1c1a6ab02079fccccb1b07746eaf84a06`
  - `tools/carbon_OEIS-21307-BBE819-1_verify.py`: `4b726d0bec527a1b86cc41494d598b7601bab96c430060393911f2d600bc226e`
  - `tests/test_carbon_oeis_21307_setcover_r5.py`: `b02eee535404a2b5c98dda1d632f15683011bd9f4a6fd2725411876f0b2c2ae6`
  - `formal/Konu4SetCoverR5ChebyshevReflection.lean`: `619b80a67baf09f778c320174f53d16aacef808a819f3e347eade42597d099ba`
  - `results/b_OEIS_21307_BBE819_1_h5_104.txt` (100 satir, `h = 5..104`): `354e6744ac6d1f9ec8454a76a29cdaae19b4624f8e7c18a7a2d0b68ade45e9d5`

## OEIS Gonderim Formati (`OEIS-21307-BBE819-1`)

```text
%I A000000
%S A000000 1,2,8,16,46,92,232,464,1094,2188,4960,9920,21932,43864,95344,190688,409476,818952,1742688,3485376,7364696,14729392,30949024,61898048,129459480,258918960,539433728,1078867456,2240289648,4480579296
%N A000000 GF(2)-rank of the 2^h X 2^h Boolean-lattice threshold-5 incidence matrix X_{h,5}[T, S] = [S subseteq T and |T \ S| >= 5] (h >= 5).
%C A000000 Arises in Section 6.4 (Lemma 6.4 and Lemma 6.5) of Chen, Mao, and Zhang (2026) as the exact characteristic-two rank of the remainder operator (I - M_{<5}) restricted to a typical swap-grid block of size h in the Set Cover decision-sparsifier / rational-interpolation algorithm.
%C A000000 Because X_{h,5}^2 = 0 over GF(2), a(h) <= 2^(h-1) for all h >= 1, and the defect 2^(h-1) - a(h) equals the number of simple +-1 walks of length h - 1 starting at 0 that stay strictly inside the open absorbing corridor (-4, 12) of width 16. Consequently a(h) = 2^(h-1) - O((2*cos(Pi/16))^h), sharpening the polynomial-factor upper bound 2*sum_{i=0}^{floor((h-5)/2)} binomial(h, i) of Lemma 6.5.
%C A000000 For h = 5..12 the first 8 terms coincide with the threshold-4 rank sequence (offset 4) and with the doubled binomial-tail sequence from A182542; at the 9th term they split into three consecutive integers: 1092 (threshold 4 at h = 12), 1093 (A182542(4) = sum_{i=0}^4 binomial(13, i)), and 1094 (a(13)).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">erdos-kucuk-degerler</a> (tools/carbon_OEIS-21307-BBE819-1_verify.py, formal/Konu4SetCoverR5ChebyshevReflection.lean, and results/b_OEIS_21307_BBE819_1_h5_104.txt), GitHub (2026).
%H A000000 Lin Chen, Yuchen Mao, and Guochuan Zhang, <a href="https://arxiv.org/abs/2612.05587">Refuting the Set Cover Conjecture via Decision Sparsification</a>, arXiv:2612.05587 [cs.DS], 2026, Section 6.4.
%F A000000 G.f.: x^5 * (1 - 4*x^2 + 2*x^4) / ((1 - 2*x) * (1 - 8*x^2 + 20*x^4 - 16*x^6 + 2*x^8)).
%F A000000 a(2*m + 2) = 2 * a(2*m + 1) for m >= 2.
%F A000000 a(h) = 2*a(h-1) + 8*a(h-2) - 16*a(h-3) - 20*a(h-4) + 40*a(h-5) + 16*a(h-6) - 32*a(h-7) - 2*a(h-8) + 4*a(h-9) for h >= 10.
%F A000000 a(h) = Sum_{k=0..h-1} w((2*k - h + 1) mod 32) * binomial(h - 1, k), where w(12) = w(28) = 1, w(r) = 2 for 13 <= r <= 27, and w(r) = 0 otherwise.
%o A000000 (Python)
%o A000000 from math import comb
%o A000000 def a(h):
%o A000000     n = h - 1
%o A000000     return sum((1 if r in (12, 28) else 2 if 13 <= r <= 27 else 0) * comb(n, k) for k in range(n + 1) if (r := (2*k - n) % 32) >= 12)
%o A000000 (PARI)
%o A000000 Vec(x^5*(1 - 4*x^2 + 2*x^4)/((1 - 2*x)*(1 - 8*x^2 + 20*x^4 - 16*x^6 + 2*x^8)) + O(x^35))
%Y A000000 Cf. A182542.
%K A000000 nonn,easy
%O A000000 5,2
%A A000000 _Alp Albayrak_, Dec 06 2026
```
