# OEIS Gönderim Durumu ve Onay Kuyruğu (1 Aralık 2026)

OEIS Style Sheet kuralı uyarınca `LINKS` satırları **yazar soyadına göre alfabetik** (`Albayrak` -> `Bloom` -> `Wikipedia`) sıralanmış ve `CROSSREFS` karşılıklı bağlantıları eklenmiştir. Canlı durumlar `alplab_dis_basvuru_ve_oeis_bekcisi.py` tarafından otomatik izlenir.

---

## Canlı OEIS Taslak Durumu (1 Aralık 2026 — 1 `approved/published` + 2 `proposed`)

| Dizi | Erdős Problemi | Durum | Editör Yorumu & Yapılacak İşlem |
|---|---|---|---|
| **[A400028](https://oeis.org/A400028)** | **#600** (`r=2`, `T(n)`, `n=0..14`) | **`approved / published`** (30 Kasım 2026) | 30 Kasım 2026 tarihinde onaylanarak yayına girdi (`https://oeis.org/A400028`). **Yayında.** |
| **[A400041](https://oeis.org/draft/A400041)** | **#642** (Hamburger–Szegedy) | **`proposed`** (İncelemede) | Sean A. Irvine alfabetik `LINKS` + Stefano Spezia `CROSSREFS` düzeltmeleri tamamlanıp `proposed` kuyruğuna alındı. **Dokunma — yayına hazır.** |
| **[A400042](https://oeis.org/draft/A400042)** | **#983** (Erdős–Straus) | **`proposed`** (İncelemede) | Sean A. Irvine alfabetik `LINKS` + Stefano Spezia `CROSSREFS` düzeltmeleri tamamlanıp `proposed` kuyruğuna alındı. **Dokunma — yayına hazır.** |

---

## Erdős #600 — `r = 3` (`n = 3..12`) .. `r = 14` (`n = 3..24`) ve Köşegen `s = 6..9` Yeni OEIS Adayları (1 Aralık 2026)

Yerel OEIS `2026-01` (392.167 dizi) üzerinde `hub_oeis_ara` ile yapılan taramada `e(n,3)`..`e(n,14)` ve bunların ekstremal `(r-1)`-locally-linear kenar sayıları `M(n,r) = e(n,r) - 1` ile `s=6` (`e(n,n-7)`), `s=7` (`e(n,n-8)`), `s=8` (`e(n,n-9)`) ve `s=9` (`e(n,n-10)`) köşegen dizileri için **0 eşleşme** bulunmuştur. Tüm değerler tümleyen çizge dualite teoremi (`t_G(uv) = (n - 2) - (deg_H(u) + deg_H(v) - t_H(uv))`), kapalı komşuluk ayrık birleşim derece yasası (`|N_H(v_0) U N_H(b)| = d_0 + deg_{H[B]}(b)`), `s=3..9` evrensel köşegen kapalı form teoremleri, dal-sınır tam arama (`erdos_600_r3_r4_small_values.py`) ve Pure-Init Lean 4.36.0 (`formal/Erdos600_r3_r4_TopologicalPhaseSoundness.lean`, 70 teorem, `0 sorryAx`) ile doğrulanmıştır.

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

### Aday 13 (`Erdős #600`, `r = 6`): `e(n, 6)` (`n = 3..16`)
```text
%I A000000
%S A000000 4,7,11,16,22,25,31,37,43,49,57,66,76,82
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 6 triangles.
%C A000000 Erdos Problem #600 for r = 6. Equivalently, a(n) = M(n, 6) + 1 where M(n, 6) = 3, 6, 10, 15, 21, 24, 30, 36, 42, 48, 56, 65, 75, 81.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 14 (`Erdős #600`, `r = 7`): `e(n, 7)` (`n = 3..17`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,33,41,46,55,61,67,76,86,97
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 7 triangles.
%C A000000 Erdos Problem #600 for r = 7. Equivalently, a(n) = M(n, 7) + 1 where M(n, 7) = 3, 6, 10, 15, 21, 28, 32, 40, 45, 54, 60, 66, 75, 85, 96.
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
%S A000000 4,7,11,16,22,29,37,41,49,56,64,72,80,89,98,109,121,134
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 8 triangles.
%C A000000 Erdos Problem #600 for r = 8. Equivalently, a(n) = M(n, 8) + 1 where M(n, 8) = 3, 6, 10, 15, 21, 28, 36, 40, 48, 55, 63, 71, 79, 88, 97, 108, 120, 133 is the maximum number of edges in an n-vertex graph in which every edge belongs to between 1 and 7 triangles. At n = 15 (s = 6), M(15, 8) = 79 (m_H = 26) is achieved by H = K_4 + C_11^(20), where C_11^(20) is an 11-vertex 20-edge graph with degree sequence [3,3,3,3,3,3,4,4,4,5,5], strictly beating d_0 = 2 (K_3 + 12-vertex 4-regular, m_H = 27).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 01 2026
```

### Aday 16 (`Erdős #600`, `r = 9`): `e(n, 9)` (`n = 3..19`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,51,61,67,76,85,97,104,113,122
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 9 triangles.
%C A000000 Erdos Problem #600 for r = 9. Equivalently, a(n) = M(n, 9) + 1 where M(n, 9) = 3, 6, 10, 15, 21, 28, 36, 45, 50, 60, 66, 75, 84, 96, 103, 112, 121.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Nov 30 2026
```

### Aday 17 (`Erdős #600`, `r = 10`): `e(n, 10)` (`n = 3..20`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,61,71,79,91,98,109,119,129,141
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 10 triangles.
%C A000000 Erdos Problem #600 for r = 10. Equivalently, a(n) = M(n, 10) + 1 where M(n, 10) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 60, 70, 78, 90, 97, 108, 118, 128, 140.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 01 2026
```

### Aday 18 (`Erdős #600`, `r = 11`): `e(n, 11)` (`n = 3..21`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,67,73,85,92,103,113,123,136,151,159
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 11 triangles.
%C A000000 Erdos Problem #600 for r = 11. Equivalently, a(n) = M(n, 11) + 1 where M(n, 11) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 72, 84, 91, 102, 112, 122, 135, 150, 158.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 01 2026
```

### Aday 19 (`Erdős #600`, `r = 12`): `e(n, 12)` (`n = 3..22`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,67,79,85,97,106,118,128,140,153,166,178
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 12 triangles.
%C A000000 Erdos Problem #600 for r = 12. Equivalently, a(n) = M(n, 12) + 1 where M(n, 12) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 84, 96, 105, 117, 127, 139, 152, 165, 177.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 01 2026
```

### Aday 20 (`Erdős #600`, `r = 13`): `e(n, 13)` (`n = 3..23`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,67,79,92,99,113,121,136,145,161,171,182,199
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 13 triangles.
%C A000000 Erdos Problem #600 for r = 13. Equivalently, a(n) = M(n, 13) + 1 where M(n, 13) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 98, 112, 120, 135, 144, 160, 170, 181, 198.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 01 2026
```

### Aday 21 (`Erdős #600`, Köşegen `s = 8`): `e(n, n - 9)` (`n = 12..23`)
```text
%I A000000
%S A000000 37,46,61,76,86,98,113,129,151,166,182,202
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least n - 9 triangles.
%C A000000 Erdos Problem #600 along the diagonal r = n - 9 (complement neighborhood-union threshold s = 8). Satisfies the universal Mod-5 periodic closed form a(n) = C(n, 2) - 2*n - c(n mod 5) + 1 for all n >= 15 (n not in {17, 18}) where c(0..4) = [0, 3, 6, 6, 5]; at n = 23 (r = 14), H = K_5 + B_18^(42) (Octahedron-Core 3-Lobe block of 42 edges) achieves M(23, 14) = 201, a(23) = 202, beating 3K_6 + K_5 (198) by 3 edges.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 12,1
%A A000000 Alp Albayrak, Dec 01 2026
```

### Aday 22 (`Erdős #600`, `r = 14`): `e(n, 14)` (`n = 3..24`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,67,79,92,106,113,127,137,151,162,177,190,202,217
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 14 triangles.
%C A000000 Erdos Problem #600 for r = 14. Equivalently, a(n) = M(n, 14) + 1 where M(n, 14) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 112, 126, 136, 150, 161, 176, 189, 201, 216. For n = 3..15, M(n, 14) = C(n, 2) (K_n). For n = 16..24, extremal complements realize the universal s=1..9 diagonal laws: 8K_2 (n=16, M=112, plateau e(16,14)=e(16,13)=113), 7K_2 + K_3 (n=17, M=126), K_2 + 2K_3 + 2C_5 (n=18, M=136), 5K_3 + K_4 (n=19, M=150), K_3 + Petersen_10 + B_7^(11) (n=20, M=161), 4K_4 + K_5 (n=21, M=176), K_4 + B_18^(36) (n=22, M=189 > 181 Turan-4), K_5 + B_18^(42) (n=23, M=201 > 198 3K_6 + K_5), and K_5 + B_19^(50) or 4K_6 (n=24, M=216).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 01 2026
```

### Aday 23 (`Erdős #600`, Köşegen `s = 9`): `e(n, n - 10)` (`n = 13..24`)
```text
%I A000000
%S A000000 40,54,67,82,97,109,122,141,159,178,199,217
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least n - 10 triangles.
%C A000000 Erdos Problem #600 along the diagonal r = n - 10 (complement neighborhood-union threshold s = 9). Equivalently, a(n) = M(n, n - 10) + 1 where M(n, n - 10) = 39, 53, 66, 81, 96, 108, 121, 140, 158, 177, 198, 216. For all n >= 16 (n not in {18, 19}), the minimum complement edge count with d_0 = 4 (A = K_5, b = n - 5) satisfies the universal Mod-6 periodic closed form m_H(n, s=9) = (5*n - 5 + Q(n mod 6))/2 where Q(0..5) = [5, 8, 5, 4, 3, 0] (with small exceptions m_H = [39, 38, 39, 45, 50] at n in {13, 14, 15, 18, 19}). At n = 21 (r = 11), the 5-Vertex Clique-Partition Gap Lemma rules out t_B(u) = 5 on b = 16, forcing Q >= 4 and H = K_5 + B_16^(42) (M(21, 11) = 158, a(21) = 159, beating 3K_7 = 147 by 11 edges).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 13,1
%A A000000 Alp Albayrak, Dec 01 2026
```
