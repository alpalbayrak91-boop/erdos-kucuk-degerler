# OEIS Gönderim Durumu ve Onay Kuyruğu (26 Kasım 2026)

OEIS Style Sheet kuralı uyarınca `LINKS` satırları **yazar soyadına göre alfabetik** (`Albayrak` -> `Bloom` -> `Wikipedia`) sıralanmış ve `CROSSREFS` karşılıklı bağlantıları eklenmiştir. Canlı durumlar `alplab_dis_basvuru_ve_oeis_bekcisi.py` tarafından otomatik izlenir.

---

## Canlı OEIS Taslak Durumu (26 Kasım 2026 — 3/3 `proposed`)

| Dizi | Erdős Problemi | Durum | Editör Yorumu & Yapılacak İşlem |
|---|---|---|---|
| **[A400028](https://oeis.org/draft/A400028)** | **#600** (`r=2`, `T(n)`, `n=0..14`) | **`proposed`** (İncelemede) | Jason Yuen (24 Kas) `Szemerédi` aksanlarını düzeltti ve `proposed` kuyruğuna aldı. **Dokunma — yayına hazır.** |
| **[A400041](https://oeis.org/draft/A400041)** | **#642** (Hamburger–Szegedy) | **`proposed`** (İncelemede) | Sean A. Irvine alfabetik `LINKS` + Stefano Spezia `CROSSREFS` düzeltmeleri tamamlanıp `proposed` kuyruğuna alındı. **Dokunma — yayına hazır.** |
| **[A400042](https://oeis.org/draft/A400042)** | **#983** (Erdős–Straus) | **`proposed`** (İncelemede) | Sean A. Irvine alfabetik `LINKS` + Stefano Spezia `CROSSREFS` düzeltmeleri tamamlanıp `proposed` kuyruğuna alındı. **Dokunma — yayına hazır.** |

---

## 1. [A400041](https://oeis.org/draft/A400041) — Erdős #642 (Kopyala-Yapıştır Düzeltmesi)

**`LINKS` kutusundaki mevcut 3 satırı silip tam olarak şunu yapıştır (`Albayrak` -> `Bloom` soyadı alfabetik):**

```html
Alp Albayrak, <a href="https://doi.org/10.5281/zenodo.24457110">Data and scripts (Zenodo)</a>.
Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e642_kaba_kuvvet.py">Python program for Problem 642</a>.
Thomas Bloom, <a href="https://www.erdosproblems.com/642">Problem 642</a>, Erdős Problems.
```

*(İsteğe bağlı: `v1.1.0` C kanonik arama ile kanıtlanan `a(8)=17, a(9)=20` terimlerini şimdi değil `A400041` yayına alındıktan hemen sonra revizyonla veya istersen `DATA` satırını `0, 0, 1, 3, 6, 9, 11, 14, 17, 20` yaparak ekleyebilirsin; en hızlı onay için yalnız `LINKS` düzeltip `Submit` önerilir.)*

---

## 2. [A400042](https://oeis.org/draft/A400042) — Erdős #983 (Kopyala-Yapıştır Düzeltmesi)

**`LINKS` kutusundaki mevcut 3 satırı silip tam olarak şunu yapıştır (`Albayrak` -> `Bloom` soyadı alfabetik):**

```html
Alp Albayrak, <a href="https://doi.org/10.5281/zenodo.24457110">Data and scripts (Zenodo)</a>.
Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e983_kaba_kuvvet.py">Python program for Problem 983</a>.
Thomas Bloom, <a href="https://www.erdosproblems.com/983">Problem 983</a>, Erdős Problems.
```

*(Not: `e983/e983_exact_46.json` içindeki `n=2..46` Z3 CEGAR değerleri `A400042` onaylanır onaylanmaz `b400042.txt` b-file veya `DATA` genişletmesi olarak hazır bekliyor.)*

---

## 3. [A400028](https://oeis.org/draft/A400028) — Erdős #600 (`r = 2`, Onay Kuyruğunda)

- `DATA` (`n = 0..14`): `0, 0, 0, 1, 1, 2, 2, 3, 4, 6, 6, 7, 9, 10, 12` (`OFFSET 0,6`)
- `LINKS` zaten `Alp Albayrak` -> `Thomas Bloom` -> `Wikipedia` alfabetik sırasında; editör Jason Yuen inceleyip `proposed` statüsüne taşıdı.

---

## 4. Yeni Aday Diziler (Sonraki OEIS Gönderim Dalgası — `erdos-kucuk-degerler v1.2.0`)

### 4A. Erdős #23 — Üçgensiz Çizgelerde İki-Parçalı Yapma Engellenmişliği `b_Delta(N)`
```
%N Maximum over all triangle-free graphs G on n vertices of |E(G)| - MaxCut(G) (minimum number of edges whose deletion makes G bipartite).
%S 0,0,0,0,1,1,1,2,2,4
%C Erdős Problem #23 asks whether a(n) <= n^2/25 for all n, where equality holds at multiples of 5 via balanced blowups of C_5.
%C Note the jump from a(9) = 2 to a(10) = 4 achieved by the balanced blowup C_5[I_2, I_2, I_2, I_2, I_2] (20 edges, MaxCut = 16).
%H Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">Code, witness graphs and Lean 4 proofs</a>.
%H Thomas Bloom, <a href="https://www.erdosproblems.com/23">Problem 23</a>, Erdős Problems.
%K nonn,more,hard
%O 1,8
```

### 4B. Erdős #934 (`t = 2`, İsteğe Bağlı Kapalı Form)
```
%N Maximum number of edges in a graph with maximum degree at most n containing no induced 2K_2.
%S 1,5,10,20,29,45,58,80,97,125,146,180
%F a(n) = 5*n^2/4 for even n, (5*n^2 - 2*n + 1)/4 for odd n (Chung, Gyárfás, Tuza, Trotter, 1990).
%C Equals h_2(n) - 1 in Erdős Problem #934.
%H Thomas Bloom, <a href="https://www.erdosproblems.com/934">Problem 934</a>, Erdős Problems.
%K nonn,easy
%O 1,2
```

---

## Erdős #13, #34, #52 ve #73 — 9 Yeni OEIS Adayı (30 Kasım 2026)

Canlı `oeis.org` JSON API (`https://oeis.org/search?q=...&fmt=json`, 30 Kasım 2026) ve yerel OEIS `2026-01` (392.167 dizi) taramasında aşağıdaki 9 dizinin tamamı **0 eşleşme** döndürmüştür. Tüm değerler iki bağımsız algoritma (`betikler/e13_34_52_73_kucuk_degerler.py`) ve Lean 4.36.0 (`formal/Erdos13_34_52_73SmallValuesSoundness.lean`, `0 sorryAx`) ile doğrulanmıştır.

### Aday 1 (`Erdős #13`): `C_{13,2}(n)` — Maksimum Yasaklı-Üçlüsüz Altküme Sayısı
```text
%I A000000
%S A000000 1,2,3,1,3,4,2,5,9,1,5,7,1,3,4,1,3,4,1,3
%N A000000 Number of maximum-size subsets A of {1, ..., n} with no a, b, c in A such that a < min(b, c) and a divides b + c.
%C A000000 Related to Erdos Problem #13 (Erdos and Sarkozy; solved asymptotically by Bedert 2023). For 1 <= n <= 20, the maximum size of such a subset is ceil(n/3), and C_{13,2}(n) stabilizes on (1, 3, 4) for n = 13..20.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e13_34_52_73_kucuk_degerler.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Benjamin Bedert, <a href="https://arxiv.org/abs/2301.07065">On a problem of Erdos and Sarkozy about sequences with no term dividing the sum of two larger terms</a>, arXiv:2301.07065 [math.NT], 2023.
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/13">Erdos Problem #13</a>.
%e A000000 For n = 4, the unique maximum-size valid subset of size 2 is {3, 4}, so a(4) = 1.
%K A000000 nonn,more
%O A000000 1,2
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 2 (`Erdős #13`): `F_{13,2}(n)` — Toplam Geçerli Yasaklı-Üçlüsüz Altküme Sayısı
```text
%I A000000
%S A000000 2,3,4,6,9,11,18,26,35,47,73,89,139,188,228,324,491,591,876,1124
%N A000000 Number of subsets A of {1, ..., n} with no a, b, c in A such that a < min(b, c) and a divides b + c.
%C A000000 Includes the empty set. Related to Erdos Problem #13.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e13_34_52_73_kucuk_degerler.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Benjamin Bedert, <a href="https://arxiv.org/abs/2301.07065">On a problem of Erdos and Sarkozy about sequences with no term dividing the sum of two larger terms</a>, arXiv:2301.07065 [math.NT], 2023.
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/13">Erdos Problem #13</a>.
%K A000000 nonn,more
%O A000000 1,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 3 (`Erdős #34`): `T_{34}(n)` — Tüm `S_n` Permütasyonlarının Ardışık Alt-Aralık Toplam Kardinaliteleri Toplamı
```text
%I A000000
%S A000000 1,6,32,200,1444,11672,105316,1057246
%N A000000 Sum over all permutations p of {1, ..., n} of the number of distinct consecutive subsegment sums of p.
%C A000000 Related to Erdos Problem #34 (Hegyvari 1986; Konieczny 2015). Minimum and maximum per-permutation counts are A390187 and A389241.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e13_34_52_73_kucuk_degerler.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/34">Erdos Problem #34</a>.
%H A000000 Jakub Konieczny, <a href="https://arxiv.org/abs/1504.07156">On consecutive sums in permutations</a>, arXiv:1504.07156 [math.CO], 2015.
%Y A000000 Cf. A389241, A390187.
%K A000000 nonn,more
%O A000000 1,2
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 4 (`Erdős #34`): `C_{min,34}(n)` — Minimum Ardışık-Toplam Sayısını Gerçekleştiren Permütasyon Sayısı
```text
%I A000000
%S A000000 1,2,4,2,4,4,12,2
%N A000000 Number of permutations of {1, ..., n} achieving the minimum number A390187(n) of distinct consecutive subsegment sums.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e13_34_52_73_kucuk_degerler.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/34">Erdos Problem #34</a>.
%Y A000000 Cf. A389241, A390187.
%K A000000 nonn,more
%O A000000 1,2
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 5 (`Erdős #34`): `C_{max,34}(n)` — Maksimum Ardışık-Toplam Sayısını Gerçekleştiren Permütasyon Sayısı
```text
%I A000000
%S A000000 1,2,2,10,34,2,4,2
%N A000000 Number of permutations of {1, ..., n} achieving the maximum number A389241(n) of distinct consecutive subsegment sums.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e13_34_52_73_kucuk_degerler.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/34">Erdos Problem #34</a>.
%Y A000000 Cf. A389241, A390187.
%K A000000 nonn,more
%O A000000 1,2
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 6 (`Erdős #52`): `S_{mul>add}(n)` — `|A*A| > |A+A|` Sağlayan Boş Olmayan Altküme Sayısı
```text
%I A000000
%S A000000 0,0,1,3,9,25,67,154,344,766
%N A000000 Number of nonempty subsets A of {1, ..., n} satisfying |A*A| > |A+A|.
%C A000000 Related to the Erdos-Szemeredi sum-product problem (Erdos Problem #52).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e13_34_52_73_kucuk_degerler.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/52">Erdos Problem #52</a>.
%K A000000 nonn,more
%O A000000 1,4
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 7 (`Erdős #52`): `S_{eq}(n)` — `|A+A| = |A*A|` Sağlayan Boş Olmayan Altküme Sayısı
```text
%I A000000
%S A000000 1,3,6,11,21,37,59,96,154,233
%N A000000 Number of nonempty subsets A of {1, ..., n} satisfying |A+A| = |A*A|.
%C A000000 Related to Erdos Problem #52. Together with |A*A| > |A+A| and |A+A| > |A*A| (which equals 0,0,0,1,1,1,1,5,13,24 for n=1..10), partitions all 2^n - 1 nonempty subsets of {1, ..., n}.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e13_34_52_73_kucuk_degerler.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/52">Erdos Problem #52</a>.
%K A000000 nonn,more
%O A000000 1,2
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 8 (`Erdős #52`): `Sigma_{52}(n)` — `max(|A+A|, |A*A|)` Toplamı
```text
%I A000000
%S A000000 1,5,18,55,157,417,1089,2695,6512,15582
%N A000000 Sum of max(|A+A|, |A*A|) over all nonempty subsets A of {1, ..., n}.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e13_34_52_73_kucuk_degerler.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/52">Erdos Problem #52</a>.
%K A000000 nonn,more
%O A000000 1,2
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 9 (`Erdős #73`): `N_{73,1}(n)` — `k = 1` Reed Koşulunu Sağlayan Etiketli Grafik Sayısı
```text
%I A000000
%S A000000 1,2,8,63,958,24814
%N A000000 Number of labeled graphs G on n vertices such that every induced subgraph H of G has independence number alpha(H) >= (|V(H)| - 1)/2.
%C A000000 Related to Erdos Problem #73 (Reed, Mangoes and Blueberries, Combinatorica 1999) for parameter k = 1. The maximum number of edges among such n-vertex graphs for n = 1..6 is 0, 1, 3, 5, 8, 11 = floor((n+1)^2/4) - 1.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e13_34_52_73_kucuk_degerler.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/73">Erdos Problem #73</a>.
%K A000000 nonn,more,hard
%O A000000 1,2
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 10 (`Erdős #272`): `t_{272}(n)` — Her İki Elemanının Kesişimi Boş Olmayan Aritmetik Dizi Olan En Büyük Alt-Küme Ailesi
```text
%I A000000
%S A000000 1,2,4,7,12,17,23
%N A000000 Maximum size of a family F of subsets of {1, ..., n} such that for all distinct A, B in F, A intersect B is a nonempty arithmetic progression.
%C A000000 Related to Erdos Problem #272 (Simonovits and Sos proved t(n) = O(n^2)). Verified for n = 1..7 by exact maximum clique search; witnesses for n = 3..5 independently checked in Lean 4.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e272_443_563_kucuk_degerler.py">Verification script and Lean 4 finite checks</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/272">Erdos Problem #272</a>.
%K A000000 nonn,more,hard
%O A000000 1,2
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 11 (`Erdős #443`): `g_{443}(s)` — `|A(n) ∩ A(m)| >= s` Sağlayan En Küçük `m` (`A(m) = {k(m-k) : 1 <= k <= m/2}`)
```text
%I A000000
%S A000000 5,17,31,47,73,97,111,131,213,277
%N A000000 Least m such that there exists 1 <= n < m with |A(n) intersect A(m)| >= s, where A(m) = {k*(m-k) : 1 <= k <= floor(m/2)}.
%C A000000 Related to Erdos Problem #443 (Hegyvari 2025, Cambie). Associated pairs (m, n) for s = 1..10: (5,4), (17,13), (31,29), (47,37), (73,67), (97,83), (111,99), (131,121), (213,207), (277,263). First 5 witness intersections verified in Lean 4.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e272_443_563_kucuk_degerler.py">Verification script and Lean 4 finite checks</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/443">Erdos Problem #443</a>.
%K A000000 nonn,more
%O A000000 1,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 12 (`Erdős #443`): `M_{443}(m)` — Sabit `m` İçin `max_{1 <= n < m} |A(n) ∩ A(m)|`
```text
%I A000000
%S A000000 0,0,0,0,1,0,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,2,2,2,2,2,2,2,2
%N A000000 Maximum size of A(n) intersect A(m) over 1 <= n < m, where A(m) = {k*(m-k) : 1 <= k <= floor(m/2)}.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/betikler/e272_443_563_kucuk_degerler.py">Verification script and Lean 4 finite checks</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/443">Erdos Problem #443</a>.
%K A000000 nonn,more
%O A000000 1,17
%A A000000 Alp Albayrak, Nov 30 2026
```
