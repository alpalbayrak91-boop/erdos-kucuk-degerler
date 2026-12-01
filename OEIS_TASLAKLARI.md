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

## Erdős #600 — `r = 3` (`n = 3..12`), `r = 4` (`n = 3..13`), `r = 5` (`n = 3..15`), `r = 6` (`n = 3..15`), `r = 7` (`n = 3..16`), `r = 8` (`n = 3..20`) ve `r = 9` (`n = 3..18`) Yeni OEIS Adayları (30 Kasım 2026)

Yerel OEIS `2026-01` (392.167 dizi) üzerinde `hub_oeis_ara` ile yapılan taramada `e(n,3)`, `e(n,4)`, `e(n,5)`, `e(n,6)`, `e(n,7)`, `e(n,8)`, `e(n,9)` ve bunların ekstremal `(r-1)`-locally-linear kenar sayıları `M(n,r) = e(n,r) - 1` için **0 eşleşme** bulunmuştur. Tüm değerler tümleyen çizge dualite teoremi (`t_G(uv) = (n - 2) - (deg_H(u) + deg_H(v) - t_H(uv))`), kapalı komşuluk ayrık birleşim derece yasası (`|N_H(v_0) U N_H(b)| = d_0 + deg_{H[B]}(b)`), dal-sınır tam arama (`erdos_600_r3_r4_small_values.py`) ve Pure-Init Lean 4.36.0 (`formal/Erdos600_r3_r4_TopologicalPhaseSoundness.lean`, 45 teorem, `0 sorryAx`) ile doğrulanmıştır.

### Aday 10 (`Erdős #600`, `r = 3`): `e(n, 3)` (`n = 3..12`)
```text
%I A000000
%S A000000 4,7,9,13,16,19,22,27,31,37
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 3 triangles.
%C A000000 Erdos Problem #600 for r = 3. Equivalently, a(n) = M(n, 3) + 1 where M(n, 3) = 3, 6, 8, 12, 15, 18, 21, 26, 30, 36 is the maximum number of edges in an n-vertex graph in which every edge belongs to 1 or 2 triangles.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028 (r = 2).
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 11 (`Erdős #600`, `r = 4`): `e(n, 4)` (`n = 3..13`)
```text
%I A000000
%S A000000 4,7,11,13,17,22,28,32,37,41,46
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 4 triangles.
%C A000000 Erdos Problem #600 for r = 4. Equivalently, a(n) = M(n, 4) + 1 where M(n, 4) = 3, 6, 10, 12, 16, 21, 27, 31, 36, 40, 45. For n = 10..13, M(n, 4) = floor(9*(n - 3)/2) = 31, 36, 40, 45 is achieved by joining an independent set I_3 of size 3 to a triangle-free graph on n - 3 vertices with maximum degree at most 3 (specifically Q_3 at n = 11 and a 3-regular triangle-free 10-vertex graph at n = 13 where every edge of G lies in exactly 3 triangles).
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
%C A000000 Erdos Problem #600 for r = 5. Equivalently, a(n) = M(n, 5) + 1 where M(n, 5) = 3, 6, 10, 15, 18, 24, 28, 33, 40, 48, 53, 60, 66.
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
%C A000000 Erdos Problem #600 for r = 6. Equivalently, a(n) = M(n, 6) + 1 where M(n, 6) = 3, 6, 10, 15, 21, 24, 30, 36, 42, 48, 56, 65, 75.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 14 (`Erdős #600`, `r = 7`): `e(n, 7)` (`n = 3..16`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,33,41,46,55,61,67,76,86
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 7 triangles.
%C A000000 Erdos Problem #600 for r = 7. Equivalently, a(n) = M(n, 7) + 1 where M(n, 7) = 3, 6, 10, 15, 21, 28, 32, 40, 45, 54, 60, 66, 75, 85. For n = 3..8, M(n, 7) = C(n, 2) (K_n). Extremal complements H = bar(G) for n = 9..16 are K_1 + 4K_2 (n=9, M=32), 5K_2 = K_{2,2,2,2,2} (n=10, M=40), K_2 + 3K_3 = K_{2,3,3,3} (n=11, M=45), 4K_3 = K_{3,3,3,3} (n=12, M=54), K_3 disjoint union the Petersen graph (n=13, M=60, every edge in 6 triangles), K_3 disjoint union an 11-vertex 4-regular graph (n=14, M=66), 3K_5 = K_{5,5,5} (n=15, M=75, an r-insensitivity plateau e(15, 7) = e(15, 6) = 76), and 2K_5 + K_6 = K_{5,5,6} (n=16, M=85).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 15 (`Erdős #600`, `r = 8`): `e(n, 8)` (`n = 3..20`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,41,49,56,64,72,79,89,98,109,121,134
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 8 triangles.
%C A000000 Erdos Problem #600 for r = 8. Equivalently, a(n) = M(n, 8) + 1 where M(n, 8) = 3, 6, 10, 15, 21, 28, 36, 40, 48, 55, 63, 71, 78, 88, 97, 108, 120, 133 is the maximum number of edges in an n-vertex graph in which every edge belongs to between 1 and 7 triangles. For n = 3..9, M(n, 8) = C(n, 2) (K_n). Extremal complements H = bar(G) for n = 10..20 are 5K_2 = K_{2,2,2,2,2} (n=10, M=40, an r-insensitivity plateau e(10, 8) = e(10, 7) = 41), 4K_2 + K_3 (n=11, M=48), K_2 + K_3 + C_7 (n=12, M=55, where C_7 with 7 edges beats any clique union K_3 + K_4 with 9 edges), 3K_3 + K_4 (n=13, M=63), K_3 + H_{11}^{(17)} (n=14, M=71), K_3 + H_{12}^{(4-reg)} (n=15, M=78), K_4 + H_{12}^{(26)} or connected 16-vertex 4-regular H_{16}^{(32)} (n=16, M=88), K_4 + H_{13}^{(33)} (n=17, M=97), 3K_6 = K_{6,6,6} (n=18, M=108), 2K_6 + K_7 = K_{6,6,7} (n=19, M=120), and K_6 + 2K_7 = K_{6,7,7} (n=20, M=133).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 16 (`Erdős #600`, `r = 9`): `e(n, 9)` (`n = 3..18`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,51,61,67,76,85,97,104,113
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 9 triangles.
%C A000000 Erdos Problem #600 for r = 9. Equivalently, a(n) = M(n, 9) + 1 where M(n, 9) = 3, 6, 10, 15, 21, 28, 36, 45, 50, 60, 66, 75, 84, 96, 103, 112 is the maximum number of edges in an n-vertex graph in which every edge belongs to between 1 and 8 triangles. For n = 3..10, M(n, 9) = C(n, 2) (K_n). Extremal complements H = bar(G) for n = 11..18 are K_1 + 5K_2 (n=11, M=50), 6K_2 = K_{2,2,2,2,2,2} (n=12, M=60), K_2 + 2K_3 + C_5 (n=13, M=66), K_3 + H_{11}^{(13)} (n=14, M=75), K_3 + 3K_4 = K_{3,4,4,4} (n=15, M=84), 4K_4 = K_{4,4,4,4} (n=16, M=96), K_4 + H_{13}^{(27)} (n=17, M=103), and K_4 + H_{14}^{(35)} (n=18, M=112, a parity-switch phenomenon where d_0 = 3 with even b = 14 admits a 5-regular 14-vertex component of 35 edges beating d_0 = 4).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 17 (`Erdős #600`, `r = 10`): `e(n, 10)` (`n = 3..18`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,61,71,79,91,98,109,119
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 10 triangles.
%C A000000 Erdos Problem #600 for r = 10. Equivalently, a(n) = M(n, 10) + 1 where M(n, 10) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 60, 70, 78, 90, 97, 108, 118 is the maximum number of edges in an n-vertex graph in which every edge belongs to between 1 and 9 triangles. For n = 3..11, M(n, 10) = C(n, 2) (K_n). Extremal complements H = bar(G) for n = 12..18 are 6K_2 = K_{2,2,2,2,2,2} (n=12, M=60, an r-insensitivity plateau e(12, 10) = e(12, 9) = 61), 5K_2 + K_3 (n=13, M=70), K_2 + 4K_3 (n=14, M=78, realizing the universal s=3 law e(n, n-4) = C(n-1, 2) + 1), 5K_3 = K_{3,3,3,3,3} (n=15, M=90, realizing the Mod-3 s=4 law), K_3 disjoint union a 13-vertex 20-edge graph (n=16, M=97, strictly beating the symmetric Turan graph K_{4,4,4,4} of 96 edges), 3K_4 + K_5 (n=17, M=108), and K_4 disjoint union a 14-vertex 29-edge graph (n=18, M=118, beating every clique union on 18 vertices by at least 10 edges).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 01 2026
```

### Aday 18 (`Erdős #600`, `r = 11`): `e(n, 11)` (`n = 3..20`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,67,73,85,92,103,113,123,136,151
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 11 triangles.
%C A000000 Erdos Problem #600 for r = 11. Equivalently, a(n) = M(n, 11) + 1 where M(n, 11) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 72, 84, 91, 102, 112, 122, 135, 150 is the maximum number of edges in an n-vertex graph in which every edge belongs to between 1 and 10 triangles. For n = 3..12, M(n, 11) = C(n, 2) (K_n). Extremal complements H = bar(G) for n = 13..20 are K_1 + 6K_2 (n=13, M=72), 7K_2 = K_{2,2,2,2,2,2,2} (n=14, M=84), K_2 + K_3 + 2C_5 (n=15, M=91, realizing the universal s=3 law), 4K_3 + K_4 (n=16, M=102, realizing the Mod-3 s=4 law), K_3 + K_4 + Petersen_10 (n=17, M=112, realizing the universal s=5 law), 2K_4 + bar(G_{10,r=3}) (n=18, M=122, realizing the s=6 cross-diagonal reduction m_H(18,s=6) = 12 + m_H(10,s=6) = 31), K_4 + 3K_5 = K_{4,5,5,5} (n=19, M=135), and 4K_5 = K_{5,5,5,5} (n=20, M=150).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 01 2026
```


---

## ÖNCELİK #1 YENİ ADAY (`Erdős #272` Ana Dizisi `t(n)`, `n = 1..13` — 1 Aralık 2026)

`A400028` / `A400041` / `A400042` taslaklarından biri onaylanıp `3/3` kotası açıldığında **ilk gönderilecek yüksek etkili dizi**: hem `hub_oeis_ara` (`2026-01`) hem canlı `oeis.org` aramasında (`4, 7, 12, 17, 23, 30, 39, 48, 58, 69, 82`) **0 eşleşme** doğrulandı; Zhanfu Yang (`arXiv:2607.23004`, Temmuz 2026) `n <= 12` değerlerini kanıtlamış, **`a(13) = 82`** terimi ise AlpLab tarafından `537.495.893` düğümlü (`13.917,094 sn`) yansıma-indirgemeli dal-sınır aramasıyla koşulsuz olarak kanıtlanmıştır (`adaylar/s4_kasim2026_acik_problemler_paketi/erdos_272/`).

```text
%I A000000
%S A000000 1,2,4,7,12,17,23,30,39,48,58,69,82
%N A000000 Maximum size of a family of subsets of {1..n} whose pairwise intersections are nonempty arithmetic progressions.
%C A000000 Erdos Problem #272 (posed by Erdos and Graham, 1980). Conjectured by Szabo, and proved for starred families (families with nonempty total intersection) for all n >= 1 by Yang (2026), to equal binomial(n, 2) + 1 + floor((n - 1)/4).
%C A000000 Exact values a(1)..a(12) proved by Yang (2026); a(13) = 82 proved unconditionally by eliminating all non-starred families of size 82 via reflection-halved branch-and-bound over 537,495,893 nodes.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/tree/main/adaylar/s4_kasim2026_acik_problemler_paketi/erdos_272">C++20 verification code and Lean 4.36.0 proofs for Erdos Problem #272</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/272">Erdos Problem #272</a>.
%H A000000 Zhanfu Yang, <a href="https://arxiv.org/abs/2607.23004">Set families with nonempty arithmetic progression intersections</a>, arXiv:2607.23004 [math.CO], 2026.
%Y A000000 Cf. A000124 (maximum size of non-starred valid families for 3 <= n <= 11: 4, 7, 11, 16, 22, 29, 37, 46, 56).
%K A000000 nonn,more,hard
%O A000000 1,2
%A A000000 Alp Albayrak, Dec 01 2026
```
