# OEIS Gönderim Durumu ve Onay Kuyruğu (30 Kasım 2026)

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
%S A000000 1,2,3,1,3,4,2,5,9,1,5,7,1,3,4,1
%N A000000 Number of maximum-size subsets A of {1, ..., n} with no a, b, c in A such that a < min(b, c) and a divides b + c.
%C A000000 Related to Erdos Problem #13 (Erdos and Sarkozy; solved asymptotically by Bedert 2023). For 1 <= n <= 16, the maximum size of such a subset is ceil(n/3).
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
%S A000000 2,3,4,6,9,11,18,26,35,47,73,89,139,188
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

---

## Erdős #600 — `r = 3` (`n = 3..12`), `r = 4` (`n = 3..12`), `r = 5` (`n = 3..15`) ve `r = 6` (`n = 3..15`) Yeni OEIS Adayları (30 Kasım 2026)

Yerel OEIS `2026-01` (392.167 dizi) üzerinde `hub_oeis_ara` ile yapılan taramada `e(n,3)`, `e(n,4)`, `e(n,5)`, `e(n,6)` ve bunların ekstremal `(r-1)`-locally-linear kenar sayıları `M(n,r) = e(n,r) - 1` için **0 eşleşme** bulunmuştur. Tüm değerler tümleyen çizge dualite teoremi (`t_G(uv) = (n - 2) - (deg_H(u) + deg_H(v) - t_H(uv))`), dal-sınır tam arama (`erdos_600_r3_r4_small_values.py`) ve Pure-Init Lean 4.36.0 (`formal/Erdos600_r3_r4_TopologicalPhaseSoundness.lean`, 30 teorem, `0 sorryAx`) ile doğrulanmıştır.

### Aday 10 (`Erdős #600`, `r = 3`): `e(n, 3)` (`n = 3..12`)
```text
%I A000000
%S A000000 4,7,9,13,16,19,22,27,31,37
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 3 triangles.
%C A000000 Erdos Problem #600 for r = 3. Equivalently, a(n) = M(n, 3) + 1 where M(n, 3) = 3, 6, 8, 12, 15, 18, 21, 26, 30, 36 is the maximum number of edges in an n-vertex graph in which every edge belongs to 1 or 2 triangles.
%C A000000 Exhibits surface triangulation phase transitions: for n = 6..9, M(n, 3) = 3*n - 6 (planar S^2 triangulations/bipyramids); at n = 10, M(10, 3) = 26 > 24 breaks the planar barrier via RP^2; at n = 11, M(11, 3) = 30 = 3*n - 3 (closed RP^2 triangulation); at n = 12, M(12, 3) = 36 = 3*n (6-regular toroidal T^2 triangulation).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028 (r = 2).
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 11 (`Erdős #600`, `r = 4`): `e(n, 4)` (`n = 3..12`)
```text
%I A000000
%S A000000 4,7,11,13,17,22,28,32,37,41
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 4 triangles.
%C A000000 Erdos Problem #600 for r = 4. Equivalently, a(n) = M(n, 4) + 1 where M(n, 4) = 3, 6, 10, 12, 16, 21, 27, 31, 36, 40. At n = 9, M(9, 4) = 27 attains the Turan K_{3,3,3} bound; at n = 11, M(11, 4) = 36 is achieved by the complement of K_3 disjoint union Q_3; at n = 12, M(12, 4) = 40 (the double-counting bound 44 fails because in any 8-vertex 4-regular graph H_8, every non-edge has t_H(uv) = 2 + t_{G_8}(uv) >= 2; note that e(n, 4) - e(n, 3) = 0, 0, 2, 0, 1, 3, 6, 5, 6, 4 is non-monotone at n = 6, 10, 12).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 12 (`Erdős #600`, `r = 5`): `e(n, 5)` (`n = 3..15`)
```text
%I A000000
%S A000000 4,7,11,16,19,25,29,34,41,49,54,61,67
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 5 triangles.
%C A000000 Erdos Problem #600 for r = 5. Equivalently, a(n) = M(n, 5) + 1 where M(n, 5) = 3, 6, 10, 15, 18, 24, 28, 33, 40, 48, 53, 60, 66. Extremal graphs for n = 7..15 are complements of 3K_2 + K_1 (n=7), 4K_2 = K_{2,2,2,2} (n=8), K_2 + C_7 (n=9), K_3 + K_3 + K_4 = K_{3,3,4} (n=10), K_3 + K_4 + K_4 = K_{3,4,4} (n=11), K_4 + K_4 + K_4 = K_{4,4,4} (n=12), and K_4 disjoint union a 5-regular 10-vertex complement (n=14, M=60) and 6-regular 11-vertex complement (n=15, M=66).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 13 (`Erdős #600`, `r = 6`): `e(n, 6)` (`n = 3..15`)
```text
%I A000000
%S A000000 4,7,11,16,22,25,31,37,43,49,57,66,76
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 6 triangles.
%C A000000 Erdos Problem #600 for r = 6. Equivalently, a(n) = M(n, 6) + 1 where M(n, 6) = 3, 6, 10, 15, 21, 24, 30, 36, 42, 48, 56, 65, 75. For n = 3..7, M(n, 6) = C(n, 2) (K_n). For n = 8..12, M(n, 6) = 6*(n - 4) = 24, 30, 36, 42, 48; notably e(12, 6) = e(12, 5) = 49 (an r-insensitivity plateau at n = 12 where K_{4,4,4} already achieves M(12, 5) = 48). For n = 13..15, extremal graphs are Turan 3-partite graphs K_{4,4,5} (M=56), K_{4,5,5} (M=65), and K_{5,5,5} (M=75).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```
