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

## Erdős #600 — `r = 3` (`n = 3..12`) .. `r = 15` (`n = 3..26`) ve Köşegen `s = 6..10` Yeni OEIS Adayları (2 Aralık 2026)

Yerel OEIS `2026-01` (392.167 dizi) üzerinde `hub_oeis_ara` ile yapılan taramada `e(n,3)`..`e(n,15)` ve bunların ekstremal `(r-1)`-locally-linear kenar sayıları `M(n,r) = e(n,r) - 1` ile `s=6` (`e(n,n-7)`), `s=7` (`e(n,n-8)`), `s=8` (`e(n,n-9)`), `s=9` (`e(n,n-10)`) ve `s=10` (`e(n,n-11)`) köşegen dizileri için **0 eşleşme** bulunmuştur. Tüm değerler tümleyen çizge dualite teoremi (`t_G(uv) = (n - 2) - (deg_H(u) + deg_H(v) - t_H(uv))`), kapalı komşuluk ayrık birleşim derece yasası (`|N_H(v_0) U N_H(b)| = d_0 + deg_{H[B]}(b)`), `s=3..10` evrensel köşegen kapalı form teoremleri, dal-sınır tam arama (`erdos_600_r3_r4_small_values.py`) ve Pure-Init Lean 4.36.0 (`formal/Erdos600_r3_r4_TopologicalPhaseSoundness.lean`, 75 teorem, `0 sorryAx`) ile doğrulanmıştır.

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

### Aday 20 (`Erdős #600`, `r = 13`): `e(n, 13)` (`n = 3..24`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,67,79,92,99,113,121,136,145,161,171,183,199,217
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 13 triangles.
%C A000000 Erdos Problem #600 for r = 13. Equivalently, a(n) = M(n, 13) + 1 where M(n, 13) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 98, 112, 120, 135, 144, 160, 170, 182, 198, 216. At n = 22 (s = 8), m*(22, 13) = 49 (M(22, 13) = 182, a(22) = 183) is achieved by H_22 = 4K_5 + K_2 joined to one hub per K_5 (and by a non-isomorphic V_4 = (3,3,3,3) core graph), proved minimal via V_4 clique-block isolation.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/oeis_carbon_21705_erdos600_r13_verifier.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 06 2026
```

### Aday 21 (`Erdős #600`, Köşegen `s = 8`): `e(n, n - 9)` (`n = 12..23`)
```text
%I A000000
%S A000000 37,46,61,76,86,98,113,129,151,166,183,202
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least n - 9 triangles.
%C A000000 Erdos Problem #600 along the diagonal r = n - 9 (complement neighborhood-union threshold s = 8). At n = 22 (r = 13), m*(22, 13) = 49 yields M(22, 13) = 182 and a(22) = 183 (beating 2K_5 + 2K_6 = 181 by 1 edge); at n = 23 (r = 14), H = K_5 + B_18^(42) (Octahedron-Core 3-Lobe block of 42 edges) achieves M(23, 14) = 201, a(23) = 202, beating 3K_6 + K_5 (198) by 3 edges.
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

### Aday 24 (`Erdős #600`, `r = 15`): `e(n, 15)` (`n = 3..26`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,67,79,92,106,121,129,145,154,169,181,195,210,224,237,254
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 15 triangles.
%C A000000 Erdos Problem #600 for r = 15. Equivalently, a(n) = M(n, 15) + 1 where M(n, 15) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 128, 144, 153, 168, 180, 194, 209, 223, 236, 253. For n = 3..16, M(n, 15) = C(n, 2) (K_n). For n = 17..26, extremal complements realize the universal s=1..10 diagonal laws: 8K_2 + K_1 (n=17, M=128), 9K_2 (n=18, M=144), K_2 + 4K_3 + C_5 (n=19, M=153), 4K_3 + B_8^(10) (n=20, M=168), K_3 + Pappus_18 (n=21, M=180), 3K_4 + C_10^(19) (n=22, M=194), K_4 + Robertson_19 (n=23, M=209), 2K_5 + C_14^(33) (n=24, M=223), K_5 + B_20^(54) (n=25, M=236 > 234 3K_6 + K_7), and 2K_6 + 2K_7 (n=26, M=253).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 02 2026
```

### Aday 25 (`Erdős #600`, Köşegen `s = 10`): `e(n, n - 11)` (`n = 14..26`)
```text
%I A000000
%S A000000 45,61,73,91,109,121,136,153,169,190,217,235,254
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least n - 11 triangles.
%C A000000 Erdos Problem #600 along the diagonal r = n - 11 (complement neighborhood-union threshold s = 10). Equivalently, a(n) = M(n, n - 11) + 1 where M(n, n - 11) = 44, 60, 72, 90, 108, 120, 135, 152, 168, 189, 216, 234, 253. For all n >= 18 (n not in {20, 21}), the minimum complement edge count with d_0 = 5 (base clique K_6) satisfies the universal Mod-6 periodic closed form m_H(n, s=10) = (5*n + Q_6(n mod 6))/2 where Q_6(0..5) = [0, 7, 14, 15, 16, 13], while at n in {17, 20, 21}, d_0 = 4 (K_5 + (K_6 box K_2) of 46 edges at n=17, K_5 + C_15^(45) of 55 edges at n=20, and K_5 + (K_4 box K_4) of 58 edges at n=21) strictly beats d_0 = 5.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 14,1
%A A000000 Alp Albayrak, Dec 02 2026
```

### Aday 26 (`Erdős #600`, `r = 16`): `e(n, 16)` (`n = 3..27`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,67,79,92,106,121,137,145,161,172,190,200,216,231,251,261,277
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 16 triangles.
%C A000000 Erdos Problem #600 for r = 16. Equivalently, a(n) = M(n, 16) + 1 where M(n, 16) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 144, 160, 171, 189, 199, 215, 230, 250, 260, 276. For n = 3..17, M(n, 16) = C(n, 2) (K_n). For n = 18..27, extremal complements realize the universal s=1..10 diagonal laws: 9K_2 (n=18, M=144, plateau e(18,16)=e(18,15)=145), 8K_2 + K_3 (n=19, M=160), K_2 + 6K_3 (n=20, M=171), 7K_3 (n=21, M=189), K_3 + B_12^(18) + B_7^(11) (n=22, M=199), 3K_4 + C_11^(20) (n=23, M=215), K_4 + B_20^(40) (n=24, M=230), 5K_5 (n=25, M=250), K_5 + K_6 + B_15^(40) (n=26, M=260), and 2K_6 + C_15^(45) (n=27, M=276).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 03 2026
```

### Aday 27 (`Erdős #600`, Köşegen `s = 11`): `e(n, n - 12)` (`n = 15..28`)
```text
%I A000000
%S A000000 46,65,81,97,116,134,148,162,183,205,226,249,274,295
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least n - 12 triangles.
%C A000000 Erdos Problem #600 along the diagonal r = n - 12 (complement neighborhood-union threshold s = 11). Equivalently, a(n) = M(n, n - 12) + 1 where M(n, n - 12) = 45, 64, 80, 96, 115, 133, 147, 161, 182, 204, 225, 248, 273, 294. For all n >= 19 (n not in {21, 22}), the minimum complement edge count with d_0 = 5 (base clique K_6, b = n - 6) satisfies the universal Mod-7 periodic closed form m_H(n, s=11) = 3*n - 3 + Q_7((n - 6) mod 7)/2 where Q_7(0..6) = [0, 6, 12, 10, 6, 6, 4] (with small exceptions m_H = [60, 56, 56, 57, 63, 70] at n in {15, 16, 17, 18, 21, 22}). At n = 23 (r = 11, b = 17) and n = 24 (r = 12, b = 18), H_23 = K_6 + B_17^(56) (m_H = 71, M = 182) and H_24 = K_6 + B_18^(57) (m_H = 72, M = 204) beat 3-partite Turan K_7 + 2K_8 (176) and 3K_8 (192) by 6 and 12 edges respectively via the 6-Vertex Clique-Partition Gap Lemma and Tripartite Clique Cross-Edge Cancellation Law.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 15,1
%A A000000 Alp Albayrak, Dec 03 2026
```

---

## KONU-10 — Ağaçlarda Tek Kirişli Jeodezik ve Mostar-Braess Paradoksu Yeni OEIS Adayları (3 Aralık 2026)

Yerel OEIS `2026-01` (392.167 dizi) üzerinde `hub_oeis_ara` ile yapılan taramada `n = 3..15` (`A000055` üzerindeki `13.185` etiketsiz ağaç ve `1.071.076` tek kirişli unicyclic uzantı) için Jeodezik-Braess (`g(T+e) > g(T)`, devir `K10-GEODETIC-BRAESS-OEIS-VERIFY-01`) ve Mostar-Braess (`Mo(T+e) > Mo(T)`) tam sayım dizilerinde **0 eşleşme** bulunmuştur.

### Aday 28 (`KONU-10`, Jeodezik-Braess Kiriş Sayısı `GB_C(n)`): `n = 3..15`
```text
%I A000000
%S A000000 0,0,1,3,13,37,114,291,829,2153,5899,15364,41236
%N A000000 Total number of non-edge chords e in all unlabeled trees T on n vertices such that adding e strictly increases the geodetic number, g(T + e) > g(T).
%C A000000 Geodetic-Braess chords on unlabeled trees of order n = 3..15 (A000055). By the Unicyclic Semicircle Leaf-Absorption Theorem, adding chord e = (u, v) at distance k = dist_T(u, v) >= 2 increases g(T) by 1 if and only if u and v are leaves of T and at least floor(k/2) + 1 consecutive internal vertices along the u-v path have degree 2 in T.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/k10_geodetic_braess_trees.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Frank Harary, Emmanuel Loukakis, and Constantine Tsouros, <a href="https://doi.org/10.1016/0895-7177(93)90259-2">The geodetic number of a graph</a>, Math. Comput. Modelling 17(11) (1993), 89-95.
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 3,4
%A A000000 Alp Albayrak, Dec 03 2026
```

### Aday 29 (`KONU-10`, Jeodezik-Braess Ağaç Sayısı `GB_T(n)`): `n = 3..15`
```text
%I A000000
%S A000000 0,0,1,2,6,14,34,79,185,442,1069,2637,6545
%N A000000 Number of unlabeled trees T on n vertices that admit at least one non-edge chord e such that g(T + e) > g(T), where g(G) is the geodetic number.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/k10_geodetic_braess_trees.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 3,4
%A A000000 Alp Albayrak, Dec 03 2026
```

### Aday 30 (`KONU-10`, Mostar-Braess Kiriş Sayısı `MB_C(n)`): `n = 3..15`
```text
%I A000000
%S A000000 0,0,0,6,16,48,203,560,1874,5118,16392,44903,141227
%N A000000 Total number of non-edge chords e in all unlabeled trees T on n vertices such that adding e strictly increases the Mostar index, Mo(T + e) > Mo(T).
%C A000000 By the Unicyclic Cycle-Mass Reduction Theorem, all bridges outside the unique cycle C_L formed by e = (u, v) preserve their exact Mostar contribution in T + e, so Mo(T + e) - Mo(T) depends only on the L hanging subtree masses along the u-v path. For n <= 5, MB_C(n) = 0; at n = 6, MB_C(6) = 6 (3 triangle chords with masses (3,1,2) and 3 four-cycle chords with masses (3,1,1,1)).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/k10_mostar_braess_trees.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Tomislav Doslic, Ivica Martinjak, Riste Skrekovski, Sanja Tipuric Spuzevic, and Ilija Vukicevic, <a href="https://doi.org/10.1007/s10910-018-0928-z">Mostar index</a>, J. Math. Chem. 56 (2018), 2995-3013.
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 3,4
%A A000000 Alp Albayrak, Dec 03 2026
```

### Aday 31 (`KONU-10`, Mostar-Braess Ağaç Sayısı `MB_T(n)`): `n = 3..15`
```text
%I A000000
%S A000000 0,0,0,2,5,14,39,96,228,541,1291,3146,7732
%N A000000 Number of unlabeled trees T on n vertices that admit at least one non-edge chord e such that Mo(T + e) > Mo(T), where Mo(G) is the Mostar index.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/k10_mostar_braess_trees.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 3,4
%A A000000 Alp Albayrak, Dec 03 2026
```

### Aday 32 (`KONU-10`, Üçgen Kirişli `L=3` Mostar-Braess Sayısı `MB_L3(n)`): `n = 3..15`
```text
%I A000000
%S A000000 0,0,0,3,8,21,53,160,438,1181,3126,8819,24427
%N A000000 Total number of distance-2 non-edge chords e = (u, v) in all unlabeled trees T on n vertices such that adding e strictly increases the Mostar index, Mo(T + e) > Mo(T).
%C A000000 By the Triangle-Chord Mostar-Braess Theorem, a distance-2 chord with hanging subtree masses (s_0, s_1, s_2) satisfies Mo(T + e) > Mo(T) if and only if s_1 < min(s_0, s_2) and 2*s_1 < max(s_0, s_2), with exact even gain 2*min(min(s_0, s_2) - s_1, max(s_0, s_2) - 2*s_1).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/k10_mostar_braess_trees.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 3,4
%A A000000 Alp Albayrak, Dec 03 2026
```

### Aday 33 (`KONU-10`, Mostar-Nötr Kiriş Sayısı `ME_C(n)`): `n = 3..15`
```text
%I A000000
%S A000000 0,2,4,13,23,116,178,740,1242,5052,9285,34815,67371
%N A000000 Total number of non-edge chords e in all unlabeled trees T on n vertices such that adding e leaves the Mostar index unchanged, Mo(T + e) = Mo(T).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/k10_mostar_braess_trees.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 3,4
%A A000000 Alp Albayrak, Dec 03 2026
```

### Aday 28 (`Erdős #600`, `r = 17`): `e(n, 17)` (`n = 3..28`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,67,79,92,106,121,137,154,163,181,191,208,221,241,253,271,285,301
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 17 triangles.
%C A000000 Erdos Problem #600 for r = 17. Equivalently, a(n) = M(n, 17) + 1 where M(n, 17) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 162, 180, 190, 207, 220, 240, 252, 270, 284, 300. For n = 3..18, M(n, 17) = C(n, 2) (K_n). For n = 19..28, extremal complements realize the universal s=1..10 diagonal laws: 9K_2 + K_1 (n=19, M=162), 10K_2 (n=20, M=180), K_2 + 4K_3 + C_7 (n=21, M=190), 6K_3 + K_4 (n=22, M=207), K_3 + 2*Petersen_10 (n=23, M=220), 6K_4 (n=24, M=240), K_4 + (7K_3 + C_7(1) + C_7(2) + C_7(3)) (n=25, M=252), 4K_5 + K_6 (n=26, M=270), K_5 + K_6 + B_16^(42) (n=27, M=284), and 2K_6 + (K_4 box K_4) (n=28, M=300).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 04 2026
```

### Aday 29 (`Erdős #600`, Köşegen `s = 12`): `e(n, n - 13)` (`n = 16..29`)
```text
%I A000000
%S A000000 49,71,91,105,127,148,162,177,199,217,238,263,295,316
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least n - 13 triangles.
%C A000000 Erdos Problem #600 along the even diagonal r = n - 13 (complement neighborhood-union threshold s = 12). Equivalently, a(n) = M(n, n - 13) + 1 where M(n, n - 13) = 48, 70, 90, 104, 126, 147, 161, 176, 198, 216, 237, 262, 294, 315. For all n >= 21 (n != 24), the minimum complement edge count with d_0 = 6 (base clique K_7, b = n - 7) satisfies the universal Mod-7 periodic closed form m_H(n, s=12) = 3*n + Q_7(n mod 7)/2 where Q_7(0..6) = [0, 8, 16, 26, 18, 20, 16], while at the three Rook/Prism crossover points n = 18 (H_18 = K_6 box K_3, m_H = 63, M = 90), n = 20 (H_20 = K_6 + (K_7 box K_2), m_H = 64, M = 126), and n = 24 (H_24 = K_6 + (K_6 box K_3), m_H = 78, M = 198 > 191 for K_7 + K_8 + K_9), d_0 = 5 strictly beats d_0 = 6 with zero slack against the closed-neighborhood partition bound.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 16,1
%A A000000 Alp Albayrak, Dec 04 2026
```

## Aday 12: Etiketsiz Agaclarda Yayin Baskinlik Sayisi (Broadcast Domination Number) ve Radyal Agaclar Sayimi (n = 1..17, 81,161 Agac)
- **OEIS_ADAY**: `1,1,2,3,5,10,20,41,90,201,467,1102,2664,6528,16262,40925 | Number of radial unlabeled trees on n vertices (gamma_b(T) = rad(T), Herke-Mynhardt 2009) for n = 2..17 | erdos-kucuk-degerler/tools/broadcast_domination_trees_census_n17.py`
- **OEIS_ADAY**: `1,1,3,6,16,34,84,199,495,1213,3058,7704 | Number of non-radial unlabeled trees on n vertices (gamma_b(T) < rad(T)) for n = 6..17 | erdos-kucuk-degerler/tools/broadcast_domination_trees_census_n17.py`
- **OEIS_ADAY**: `1,3,7,19,53,133,348,913,2384,6207,16278,42612 | Number of unlabeled trees on n vertices with strict broadcast domination advantage (gamma_b(T) < gamma(T)) for n = 6..17 | erdos-kucuk-degerler/tools/broadcast_domination_trees_census_n17.py`
- **OEIS_ADAY**: `1,1,1,3,5,11,23,54,120,295,704,1769,4435,11400,29410,77004,202578 | Sum of broadcast domination numbers gamma_b(T) over all unlabeled trees T on n vertices for n = 1..17 (with standard convention gamma_b(K_1) = 1) | erdos-kucuk-degerler/tools/broadcast_domination_trees_census_n17.py`
- **Yerel ve Canli OEIS Kontrolu**: `hub_oeis_ara` (392,167 dizi, Ocak 2026) ve canli `oeis.org` API (2026-12-04) taramasinda 4/4 dizi icin `eslesme = 0` (`"radial trees"` ve `"dominating broadcast"` 0 kayit; `"broadcast domination"` yalniz izgara (t,r) dizileri A236919/A236920).
- **Bagimsiz 3-Yontemli Dogrulama**: Yontem A (koklu agac arz/talep DP, n=1..17, 81,161 agac) = Yontem B (SciPy HiGHS MILP, n=1..12, 987/987 agac, 0 uyusmazlik) = Yontem C (kaba kuvvet dal-sinir, n=1..10, 201/201 agac) + Herke-Mynhardt (2009) split-set karakterizasyonu (n=2..10, 200/200 agac, 0 uyusmazlik).
- **Lean 4.36.0 Kaniti**: `erdos-kucuk-degerler/formal/BroadcastDominationTreesExtremal.lean` (7 evrensel teorem: `broadcast_le_radius`, `broadcast_le_domination`, `edge_addition_monotone`, `path_broadcast_lower_bound`, `path_broadcast_upper_bound`, `path_non_radial_iff`, `subdivided_star_arbitrarily_large_advantage`; saf Lean 4.36.0, 0 sorryAx, 0 uyari, exit=0).

### Aday 34 (`KONU-10`, Mostar-Braess-Bağışık Ağaç Sayısı `MB_Immune(n)`): `n = 3..15`
```text
%I A000000
%S A000000 1,2,3,4,6,9,8,10,7,10,10,13,9
%N A000000 Number of unlabeled trees T on n vertices such that no non-edge chord e strictly increases the Mostar index, i.e., Mo(T + e) <= Mo(T) for all e not in E(T).
%C A000000 Complement of MB_T(n) in A000055: a(n) = A000055(n) - MB_T(n) for n = 3..15. Unlike A000055(n) which grows exponentially, the number of Mostar-Braess-immune trees oscillates in a narrow band (between 7 and 13 for all 8 <= n <= 15) and is non-monotone (a(8)=9 > a(9)=8, a(10)=10 > a(11)=7, a(14)=13 > a(15)=9) because parity-balanced double-stars and small-diameter caterpillars exist predominantly at even n.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/k10_mostar_braess_trees.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 3,2
%A A000000 Alp Albayrak, Dec 04 2026
```

### Aday 35 (`KONU-10`, Mostar-Artan ve Szeged-Azalan Iraksak Kiriş Sayısı `MS_Div(n)`): `n = 3..15`
```text
%I A000000
%S A000000 0,0,0,3,8,24,61,189,532,1543,4237,12699,37481
%N A000000 Total number of non-edge chords e in all unlabeled trees T on n vertices such that adding e simultaneously increases the Mostar index, Mo(T + e) > Mo(T), and decreases the Szeged index, Sz(T + e) < Sz(T).
%C A000000 By the Triangle-Chord Szeged Universal Drop Theorem (Delta_Sz = -s_0*s_2 < 0) and the 4-Cycle Szeged Balance Identity (Delta_Sz = s_0*s_1 + 2*s_0*s_2 - s_0*s_3 + s_1*s_2 + 2*s_1*s_3 + s_2*s_3), 100% of odd-cycle Mostar-Braess chords satisfy Sz(T + e) < Sz(T), whereas no even-cycle Mostar-Braess chord satisfies Sz(T + e) < Sz(T) for any n <= 13 (so a(n) = MB_L3(n) + MB_Odd5(n) for 3 <= n <= 13, and a(n) = MB_L3(n) + MB_Odd5(n) + MS_Div_Even(n) with MS_Div_Even(14) = 129 and MS_Div_Even(15) = 1365).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/k10_mostar_braess_trees.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Ivan Gutman, <a href="https://www.researchgate.net/publication/257141227_A_formula_for_the_Wiener_number_of_trees_and_its_extension_to_graphs_containing_cycles">A formula for the Wiener number of trees and its extension to graphs containing cycles</a>, Graph Theory Notes N. Y. 27 (1994), 9-15.
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 3,4
%A A000000 Alp Albayrak, Dec 04 2026
```

### Aday 36 (`KONU-10`, Szeged-Azaltan Kiriş Sayısı `SZ_Down(n)`): `n = 3..15`
```text
%I A000000
%S A000000 1,5,13,39,95,245,612,1631,4134,10992,29395,78809,215999
%N A000000 Total number of non-edge chords e in all unlabeled trees T on n vertices such that adding e strictly decreases the Szeged index, Sz(T + e) < Sz(T).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/k10_mostar_braess_trees.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 3,2
%A A000000 Alp Albayrak, Dec 04 2026
```

### Aday 37 (`Erdős #272`, `BOSLUK 1` İki-Yıldız Çarpık Kesişim Maksimumu `max_{1 <= a < b <= N} |C*_{a,b}|`): `N = 4..30`
```text
%I A000000
%S A000000 0,1,1,2,2,2,2,3,3,4,4,5,6,6,6,8,8,8,8,8,8,10,10,10,10,10,10
%N A000000 Maximum size over all 1 <= a < b <= N of a family C*_{a,b} of subsets of {1..N} of cardinality at least 4 that contain {a, b}, are not arithmetic progressions, have every element w in A \ ({a,b} U G_{a,b}) spanned by an arithmetic progression of step d | gcd(b - a, |w - a|) inside A, and have every pairwise intersection a nonempty arithmetic progression.
%C A000000 By the Divisor-Pair Closure Theorem (formal/Erdos272TwoStarBosluk1GeneralDUniversalN.lean), for D = b - a the Type-I divisor-interval sets satisfy |C^{all}_{a,b}| <= 2*comp(D) + incomp(D), where comp(D) and incomp(D) count comparable and incomparable proper-divisor pairs of D. At D = 6 (first full realization at N = 19..24) the bound 2*2 + 1 = 5 plus two left/right outer extensions and one Type-II bridge reaches 8; at D = 12 (N = 25..30, comp(12) = 4, incomp(12) = 2) the bound 2*4 + 2 = 10 is tight.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/formal/Erdos272TwoStarBosluk1GeneralDUniversalN.lean">Lean 4.36.0 divisor-interval theorems and N=4..30 exact witnesses</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/272">Erdos Problem #272</a>.
%K A000000 nonn,more,hard
%O A000000 4,3
%A A000000 Alp Albayrak, Dec 04 2026
```

---

### Aday 38 — Gercek Koklu Bagimsizlik Polinomuna Sahip Etiketsiz Agaclar R(n) (IS-KESIF-01 / IS-KESIF-01-TREE-ULC-OEIS-CIFT-HAKEM, n = 1..18)

- **Tanim**: n dugumlu etiketsiz agaclar (A000055) arasinda bagimsizlik polinomu I(T; x) yalnizca gercek koklere sahip olan agaclarin sayisi R(n).
- **Terimler (n = 1..18)**: `1, 1, 1, 1, 2, 3, 4, 7, 14, 27, 45, 87, 173, 339, 691, 1397, 2828, 5845`
- **Tumleyeni (gercek koklu olmayanlar, n = 1..18)**: `0, 0, 0, 1, 1, 3, 7, 16, 33, 79, 190, 464, 1128, 2820, 7050, 17923, 45801, 118022`
- **OEIS Kontrolu**: Yerel OEIS kopyasi (392.167 dizi, Ocak 2026) ve canli oeis.org aramasinda 0 eslesme. OEIS gonderimi Carbon ve Neon bagimsiz hakem onayindan sonra acilacaktir.
- **Cift-Yontem Dogrulama**: (1) `tools/tree_indep_newton_vs_real_rooted_verifier.py` (Otter agirlik-merkezi + tamsayi Sturm zinciri, n=1..16) ve (2) `tools/tree_indep_ulc_n18_independent_referee.py` (Beyer-Hedetniemi seviye dizisi + Jordan cap merkezi/iki-merkezi + Hermite kuadratik formu Newton-Girard / Bareiss basat minorleri + n=1..7 Prufer taramasi, n=1..18, 205.004 agac) + `formal/TreeIndepNewtonVsRealRooted.lean` (Pure-Init Lean 4.36.0).

### Aday 39 — Newton Esitsizliklerini (Ultra-Log-Konkavlik) Saglayan Etiketsiz Agaclar N(n) (IS-KESIF-01 / IS-KESIF-01-TREE-ULC-OEIS-CIFT-HAKEM, n = 1..18)

- **Tanim**: n dugumlu etiketsiz agaclar (A000055) arasinda bagimsizlik polinomu I(T; x) = sum c_k x^k (derece d = alpha(T)) tum 1 <= k <= d - 1 icin k(d - k) c_k^2 >= (k + 1)(d - k + 1) c_{k-1} c_{k+1} Newton esitsizliklerini saglayan agaclarin sayisi N(n).
- **Terimler (n = 1..18)**: `1, 1, 1, 1, 2, 3, 7, 13, 31, 64, 153, 382, 949, 2350, 5872, 14709, 38061, 98499`
- **OEIS Kontrolu**: Yerel OEIS kopyasi ve canli oeis.org aramasinda 0 eslesme (Carbon + Neon bagimsiz onayi bekleniyor).
- **Cift-Yontem Dogrulama**: `tools/tree_indep_newton_vs_real_rooted_verifier.py`, `tools/tree_indep_ulc_n18_independent_referee.py` ve `formal/TreeIndepNewtonVsRealRooted.lean`.

### Aday 40 — Ultra-Log-Konkav Olup Gercek Koklu Olmayan Etiketsiz Agaclar U(n) = N(n) - R(n) (IS-KESIF-01 / IS-KESIF-01-TREE-ULC-OEIS-CIFT-HAKEM, n = 1..18)

- **Tanim**: n dugumlu etiketsiz agaclar arasinda bagimsizlik polinomu I(T; x) Newton esitsizliklerini (ultra-log-konkavlik) sagladigi halde karmasik kok iceren agaclarin sayisi U(n) = N(n) - R(n). Ilk sifirdan farkli deger n_min = 7 (U(7) = 3: S_1_1_4, DS_3_2, S_2_2_2; S_2_2_2 turev kubigi pozitif diskriminantli +19656 iken kuartik diskriminanti -643 < 0 olup dogrusal sirali degismeli halkalarda parcalanamamasi Lean 4 ile kanitlanmistir).
- **Terimler (n = 1..18)**: `0, 0, 0, 0, 0, 0, 3, 6, 17, 37, 108, 295, 776, 2011, 5181, 13312, 35233, 92654`
- **OEIS Kontrolu**: Yerel OEIS kopyasi ve canli oeis.org aramasinda 0 eslesme (Carbon + Neon bagimsiz onayi bekleniyor).
- **Cift-Yontem Dogrulama**: `tools/tree_indep_newton_vs_real_rooted_verifier.py`, `tools/tree_indep_ulc_n18_independent_referee.py` ve `formal/TreeIndepNewtonVsRealRooted.lean` (Lean 4.36.0).

### Aday 30 (`Erdős #600`, `r = 18`): `e(n, 18)` (`n = 3..29`)
```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,67,79,92,106,121,137,154,172,181,199,211,229,242,261,276,292,310,328
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 18 triangles.
%C A000000 Erdos Problem #600 for r = 18. Equivalently, a(n) = M(n, 18) + 1 where M(n, 18) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 180, 198, 210, 228, 241, 260, 275, 291, 309, 327. For n = 3..19, M(n, 18) = C(n, 2) (K_n). For n = 20..29, extremal complements realize the universal s=1..10 diagonal laws: 10K_2 (n=20, M=180, plateau e(20,18)=e(20,17)=181), 9K_2 + K_3 (n=21, M=198), K_2 + 5K_3 + C_5 (n=22, M=210), 5K_3 + B_8^(10) (n=23, M=228), K_3 + Heawood_14 + B_7^(11) (n=24, M=241), 5K_4 + K_5 (n=25, M=260), K_4 + B_22^(44) (n=26, M=275), 3K_5 + 2K_6 (n=27, M=291), K_5 + 2K_6 + B_11^(29) (n=28, M=309), and 2K_6 + C_17^(49) (n=29, M=327).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 05 2026
```

### Aday 31 (`Erdős #600`, Köşegen `s = 13`): `e(n, n - 14)` (`n = 19..30`)
```text
%I A000000
%S A000000 95,115,134,156,177,193,209,229,255,281,305,332
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least n - 14 triangles.
%C A000000 Erdos Problem #600 along the odd diagonal r = n - 14 (complement neighborhood-union threshold s = 13). Equivalently, a(n) = M(n, n - 14) + 1 where M(n, n - 14) = 94, 114, 133, 155, 176, 192, 208, 228, 254, 280, 304, 331. For all n >= 22, the minimum complement edge count with d_0 = 6 (base clique K_7, b = n - 7; with d_0 = 7 crossover at b mod 8 in {1, 2}) satisfies the universal Mod-8 periodic closed form m_H(n, s=13) = (7*n - 7 + Q_8((n - 7) mod 8))/2 where Q_8(0..7) = [0, 7, 16, 19, 12, 7, 8, 5]. At n = 26 (r = 12), n = 27 (r = 13), and n = 28 (r = 14), H_26 = K_7 + B_19^(76) (m_H = 97, M = 228), H_27 = K_7 + B_20^(76) (m_H = 97, M = 254), and H_28 = K_7 + B_21^(77) (m_H = 98, M = 280) beat 3-partite Turan bounds (225, 243, 261) by 3, 11, and 19 edges respectively.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/erdos_600_r3_r4_small_values.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028.
%K A000000 nonn,more,hard
%O A000000 19,1
%A A000000 Alp Albayrak, Dec 05 2026
```

---

## KONU-4 — Aralik Enine Matroidi Zarf Otomatlari IKILI_ONAYLI Adaylari ve n = 1..24 b-file Paketi (5 Aralik 2026)

Carbon (`hakem_id=177, 178`, `fsporkulubu9`) ve Neon (`hakem_id=114` `veira8897`, `hakem_id=113` `alchengtang7`) COI=0 ikili kor hakem onayiyla `IKILI_ONAYLI` ve `YAYINA_ACIK` durumuna gecen iki dizi, `OP-K4-SLACK-ENVELOPE-AUTOMATON-V1` ve `OP-K4-PASSENGER-FACTORED-ENVELOPE-V2` C11/OpenMP bit-paralel cozucusu (`tools/slack_envelope_ps_passenger_n24.c`, `formal/SlackEnvelopePassengerFactoringSoundness.lean`) ve tek gecisli cift 64-bit asal CRT (`MOD1 = 2^64 - 59`, `MOD2 = 2^64 - 83`) capraz dogrulamasi ile **`n = 1..24`** araligina uzatilmis ve standart OEIS b-file taslaklari uretilmistir (`adaylar/oeis_41517_cb191b_interval_matroid/`). Ek olarak uc-genisletme ikiligi `C(n) = Sum_{k=2..n} (n - k + 1)*S(k + 1)` uzerinden devre sayisi adayi `OEIS-62147-D4A719-1` da `n = 1..23` araligina tasinmistir (`b_OEIS_CIRCUITS_TN.txt`).

### `OEIS-41517-CB191B-1` (`IKILI_ONAYLI`, `YAYINA_ACIK`): Kesim-Baglantili Tabanlar `P(n)` (`n = 1..24`, b-file: `b_OEIS_41517_CB191B_1.txt`)
```text
%I A000000
%S A000000 1,2,13,134,1882,33453,719927,18201170,528814642,17360851711,
%T A000000 635481217644,25656827832808,1132401875694731,54232074219086103,
%U A000000 2800427694532533037,155078596872501836725,9166458947287685365446
%N A000000 Number of cut-connected (straddle-complete) bases in the transversal matroid of all nonempty subintervals [a, d] of {1..n}.
%C A000000 Let T_n be the transversal matroid of rank n on the ground set I_n of all n*(n+1)/2 nonempty subintervals [a, d] (1 <= a <= d <= n), where a size-n subset B subseteq I_n is a basis if and only if its intervals admit a system of distinct representatives covering {1..n} (equivalently, by Hall's marriage theorem and contiguous tightness reduction, |{J in B : J subseteq [u, v]}| <= v - u + 1 for every 1 <= u <= v <= n).
%C A000000 A basis B of T_n is cut-connected (straddle-complete) if for every cut k in {1, ..., n-1} there exists at least one interval [a, d] in B with a <= k < d.
%C A000000 By the Unstraddled-Cut Direct-Sum Split Theorem, an unstraddled cut k in a basis B forces B to split uniquely into a basis of T_k on {1..k} and a basis of T_{n-k} shifted to {k+1..n}. Therefore the sequence B(n) of total bases of T_n (1, 1, 3, 18, 171, 2262, 38575, 806760, ... for n >= 0) is the INVERT transform of a(n): 1 + Sum_{n>=1} B(n)*x^n = 1 / (1 - Sum_{n>=1} a(n)*x^n).
%C A000000 Under monotone right-endpoint arrival counts, the Catalan C_{r+1} Hall-slack profiles after sweeping {1..r} collapse losslessly to a 2^r-state Prefix-Minimum Slack-Envelope Automaton with popcount-telescoping outer encoding (e_1 = e_r + popcount(drops)), enabling exact computation and dual-prime CRT verification through n = 24: a(18) = 575962492650658907195114, a(19) = 38332122322636194367892878, a(20) = 2693505365536992366289208011, a(21) = 199259158106923794298297472113, a(22) = 15479239680017123939138624777382, a(23) = 1259810449038218433264795236614882, a(24) = 107194211891386872504301356377946144.
%H A000000 Alp Albayrak, <a href="/A000000/b000000.txt">Table of n, a(n) for n = 1..24</a>
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/slack_envelope_ps_passenger_n24.c">Bit-parallel C11/OpenMP 2^r slack-envelope solver and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 James Oxley, Matroid Theory, 2nd ed., Oxford University Press, 2011.
%F A000000 a(n) = B(n) - Sum_{k=1..n-1} a(k)*B(n-k), where B(0) = 1 and B(n) is the total number of bases of the interval transversal matroid T_n.
%e A000000 For n = 1, the unique basis {[1,1]} vacuously straddles all 0 cuts, so a(1) = 1.
%e A000000 For n = 2, the 3 bases of {[1,1], [1,2], [2,2]} are {[1,1],[2,2]}, {[1,1],[1,2]}, and {[1,2],[2,2]}. The last two contain [1,2] straddling cut k = 1, so a(2) = 2.
%e A000000 For n = 3, of the B(3) = 18 bases of T_3, 5 have an unstraddled cut (B(3) - a(1)*B(2) - a(2)*B(1) = 18 - 3 - 2 = 13), leaving a(3) = 13 cut-connected bases.
%o A000000 (Python) # See tools/carbon_OEIS_41517_CB191B_ps_verify.py in GitHub link for 2^r slack-envelope DP.
%o A000000 (C) /* See tools/slack_envelope_ps_passenger_n24.c in GitHub link for bit-parallel C11/OpenMP solver up to n = 24. */
%Y A000000 Cf. A000108, A045623.
%K A000000 nonn,hard
%O A000000 1,2
%A A000000 _Alp Albayrak_, Dec 05 2026
```

### `OEIS-41517-CB191B-2` (`IKILI_ONAYLI`, `YAYINA_ACIK`): Dulmage-Mendelsohn Indirgenemez Tabanlar `S(n)` (`n = 1..24`, b-file: `b_OEIS_41517_CB191B_2.txt`)
```text
%I A000000
%S A000000 1,0,1,9,117,1989,41748,1041384,30055673,984086775,36009042537,
%T A000000 1455245368738,64339687416513,3087773482108041,159807346479052647,
%U A000000 8869999981119615369,525479502957814148727,33089853648647050818558
%N A000000 Number of Dulmage-Mendelsohn irreducible (proper-tight-free) bases in the transversal matroid of all nonempty subintervals [a, d] of {1..n}.
%C A000000 Let T_n be the transversal matroid of rank n on all n*(n+1)/2 nonempty subintervals [a, d] (1 <= a <= d <= n) of {1..n}. A basis B of T_n is Dulmage-Mendelsohn irreducible (equivalently, its bipartite interval-point incidence graph is elementary / matching-covered with a single strong component in the alternating digraph of any system of distinct representatives) if and only if no nonempty proper subset W subset {1..n} is Hall-tight, i.e., |{J in B : J subseteq W}| < |W| for every nonempty proper subset W of {1..n}.
%C A000000 By the Contiguous-Component Tightness Reduction Theorem, a basis B of T_n has no nonempty proper tight subset W if and only if it has no nonempty proper tight contiguous subinterval [u, v] (1 <= u <= v <= n, (u, v) != (1, n)). In particular, for n >= 2 no singleton interval [x, x] can belong to B.
%C A000000 Under right-endpoint sweeping r = 1..n-1, keeping full-prefix slack s_1 = sigma_r(1) separate from the proper-suffix prefix-minimum envelope E_r(u) = min_{2<=x<=u} sigma_r(x) yields an exact Split-Origin Slack-Envelope Automaton of state count (r + 2)*2^(r - 3) = A045623(r). Factoring the suffix-inert coordinate s_1 in {1, ..., E_r(2) + 1} into a passenger vector reduces active DP hash keys by 6.83x at n = 24 (153216173 -> 22429032), yielding exact dual-prime CRT verified terms through n = 24: a(19) = 2206804119314153771360592, a(20) = 155370335459395726147725384, a(21) = 11515043134555645024487955366, a(22) = 896070706999801743246753358017, a(23) = 73045503368181306161344470159270, a(24) = 6224551368744031206739296374912712.
%C A000000 By Endpoint-Dilation Duality Phi([a, d]) = [a, d + 1], for every k >= 2 the number of spanning circuits (circuits of span [1, k] and size k + 1) of T_k equals a(k + 1), so the total number of circuits of T_n is C(n) = Sum_{k=2..n} (n - k + 1)*a(k + 1).
%H A000000 Alp Albayrak, <a href="/A000000/b000000.txt">Table of n, a(n) for n = 1..24</a>
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/slack_envelope_ps_passenger_n24.c">Bit-parallel C11/OpenMP passenger-factored A045623 solver and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 A. L. Dulmage and N. S. Mendelsohn, <a href="https://doi.org/10.4153/CJM-1958-052-0">Coverings of bipartite graphs</a>, Canadian J. Math. 10 (1958), 517-534.
%H A000000 James Oxley, Matroid Theory, 2nd ed., Oxford University Press, 2011.
%F A000000 For n >= 4, a(n) = C(n - 1) - 2*C(n - 2) + C(n - 3), where C(m) is the total number of circuits in the interval transversal matroid T_m (with C(1) = 0, C(2) = 1).
%e A000000 a(1) = 1: for n = 1, {[1,1]} has no nonempty proper subset W of {1}.
%e A000000 a(2) = 0: for n = 2, the ground set has only one non-singleton interval [1,2], so every 2-element basis contains [1,1] or [2,2], creating a proper tight singleton.
%e A000000 a(3) = 1: for n = 3, the 3 non-singleton intervals {[1,2], [2,3], [1,3]} form the unique proper-tight-free basis of T_3.
%e A000000 a(4) = 9: for n = 4, there are 6 non-singleton intervals {[1,2], [2,3], [3,4], [1,3], [2,4], [1,4]}; of the C(6, 4) = 15 size-4 subsets, 6 fail proper-tight-freeness (3 contain {[1,2],[2,3],[1,3]} making [1,3] tight, and 3 contain {[2,3],[3,4],[2,4]} making [2,4] tight), leaving 15 - 6 = 9 irreducible bases.
%o A000000 (Python) # See tools/carbon_OEIS_41517_CB191B_ps_verify.py in GitHub link for A045623 split-origin DP.
%o A000000 (C) /* See tools/slack_envelope_ps_passenger_n24.c in GitHub link for passenger-factored C11/OpenMP solver up to n = 24. */
%Y A000000 Cf. A000108, A045623.
%K A000000 nonn,hard
%O A000000 1,4
%A A000000 _Alp Albayrak_, Dec 05 2026
```


### Aday 41 (`ADAY`, `BEKLIYOR_CIFT_HAKEM`): Unlabeled Tree Huckel Energy-Braess Chords `EB_C(n)` (`n = 3..14`)
```text
%I A000000
%S A000000 0,1,0,4,2,17,20,90,166,529,1211,3523
%N A000000 Total number of non-edges e in all unlabeled trees T on n vertices (A000055) whose addition strictly decreases the Huckel graph energy: E(T + e) < E(T), where E(G) = Sum_i |lambda_i(A(G))|.
%C A000000 Exhaustive canonical-order census across all 5,445 unlabeled trees on n = 3..14 vertices (381,531 single-chord unicyclic extensions) shows 100% pure-C_4 exclusivity: every Energy-Braess chord forms a 4-cycle (L = 4), zero chords with L = 3 or L >= 5 decrease energy, and zero energy-neutral chords exist (min |E(T + e) - E(T)| >= 1.190e-04).
%C A000000 Sharp non-monotonic dip at n = 5: a(4) = 1 (P_4 -> C_4, E = 4.472136 -> 4.000000), a(5) = 0, and a(n) >= 1 for all n >= 6 via the universal Bridge-Star C_4 family T_k (n = k + 5, k >= 1), whose exact characteristic polynomials are phi(T_k; x) = x^(k-1)*(x^6 - (k+4)x^4 + (3k+3)x^2 - k) and phi(T_k + e; x) = x^(k+1)*(x^4 - (k+5)x^2 + (4k+2)).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/k10_huckel_energy_braess_trees.py">Python verifier and Pure-Init Lean 4.36.0 proof (formal/Konu10HuckelEnergyBraessSoundness.lean)</a>, GitHub (2026).
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 3,4
%A A000000 _Alp Albayrak_, Dec 10 2026
```

### Aday 42 (`ADAY`, `BEKLIYOR_CIFT_HAKEM`): Unlabeled Trees Admitting a Huckel Energy-Braess Chord `EB_T(n)` (`n = 3..14`)
```text
%I A000000
%S A000000 0,1,0,2,2,7,13,38,88,225,566,1470
%N A000000 Number of unlabeled trees T on n vertices (A000055) that admit at least one non-edge e whose addition strictly decreases the Huckel graph energy: E(T + e) < E(T).
%C A000000 Exhaustive scan on n = 3..14 (5,445 trees) gives 2,412 Energy-Braess trees in total, with exact non-monotonic dip a(4) = 1, a(5) = 0, and universal lower bound a(n) >= 1 for all n >= 6 proved algebraically and verified in Pure-Init Lean 4.36.0 via the Bridge-Star C_4 family T_k (n = k + 5, k >= 1).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/k10_huckel_energy_braess_trees.py">Python verifier and Pure-Init Lean 4.36.0 proof (formal/Konu10HuckelEnergyBraessSoundness.lean)</a>, GitHub (2026).
%Y A000000 Cf. A000055.
%K A000000 nonn,more
%O A000000 3,4
%A A000000 _Alp Albayrak_, Dec 10 2026
```
