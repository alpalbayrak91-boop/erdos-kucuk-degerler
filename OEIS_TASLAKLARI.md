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

## Erdős #600 — `r = 3` (`n = 3..12`), `r = 4` (`n = 3..13`), `r = 5` (`n = 3..15`), `r = 6` (`n = 3..15`), `r = 7` (`n = 3..16`) ve `r = 8` (`n = 3..17`) Yeni OEIS Adayları (30 Kasım 2026)

Yerel OEIS `2026-01` (392.167 dizi) üzerinde `hub_oeis_ara` ile yapılan taramada `e(n,3)`, `e(n,4)`, `e(n,5)`, `e(n,6)`, `e(n,7)`, `e(n,8)` ve bunların ekstremal `(r-1)`-locally-linear kenar sayıları `M(n,r) = e(n,r) - 1` için **0 eşleşme** bulunmuştur. Tüm değerler tümleyen çizge dualite teoremi (`t_G(uv) = (n - 2) - (deg_H(u) + deg_H(v) - t_H(uv))`), kapalı komşuluk ayrık birleşim derece yasası (`|N_H(v_0) U N_H(b)| = d_0 + deg_{H[B]}(b)`), dal-sınır tam arama (`erdos_600_r3_r4_small_values.py`) ve Pure-Init Lean 4.36.0 (`formal/Erdos600_r3_r4_TopologicalPhaseSoundness.lean`, 40 teorem, `0 sorryAx`) ile doğrulanmıştır.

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

### Aday 15 (`Erdős #600`, `r = 8`): `e(n, 8)` (`n = 3..17`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,41,49,56,64,72,79,89,98
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 8 triangles.
%C A000000 Erdos Problem #600 for r = 8. Equivalently, a(n) = M(n, 8) + 1 where M(n, 8) = 3, 6, 10, 15, 21, 28, 36, 40, 48, 55, 63, 71, 78, 88, 97 is the maximum number of edges in an n-vertex graph in which every edge belongs to between 1 and 7 triangles. For n = 3..9, M(n, 8) = C(n, 2) (K_n). Extremal complements H = bar(G) for n = 10..17 are 5K_2 = K_{2,2,2,2,2} (n=10, M=40, an r-insensitivity plateau e(10, 8) = e(10, 7) = 41), 4K_2 + K_3 (n=11, M=48), K_2 + K_3 + C_7 (n=12, M=55, where C_7 with 7 edges beats any clique union K_3 + K_4 with 9 edges), 3K_3 + K_4 (n=13, M=63), K_3 + H_{11}^{(17)} (n=14, M=71), K_3 + H_{12}^{(4-reg)} (n=15, M=78), K_4 + H_{12}^{(26)} or connected 16-vertex 4-regular H_{16}^{(32)} (n=16, M=88), and K_4 + H_{13}^{(33)} (n=17, M=97).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```
