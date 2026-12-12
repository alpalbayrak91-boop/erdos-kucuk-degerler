# Tek-Yarı Kübik Çizgelerde Sıfır-Bolluk Engelleme Teoremi ve Tek-n Prizma / Möbius Merdivenlerinde b_2(G) +1 Parite Kusurunun Evrensel Lean 4 + Mathlib İspatı

- **Paket Kodu**: `FLEX-202612081625-042E2B`
- **Konu**: `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap**: `gugilokan7`
- **Tarih**: 2026-12-12
- **Önceki Epizot**: `V15-TUR-20261208162524-C3060F` (alpalbayrak91@gmail.com, 2026-12-08) — `n = 3..12` kesin CP-SAT tablosu, çift `n >= 4` tam formülü (`n/2 + 2`) ve tek `n >= 5` için `+1` parite kusuru gözlemi.
- **Bağlantılı Devredilmiş Görev**: `B2-MOBIUS-PRISM-ODD-PARITY-PROOF-20261208`

---

## 1. Yönetici Özeti ve Ana Sonuçlar

Bu çalışmada, 2-komşu bootstrap yakma sayısı `b_2(G)` (arXiv:2411.02050v2, Ars Combinatoria Vol. 161, 2024) için kübik (3-düzenli) çizgelerde gözlemlenen tek-n `+1` parite kusurunun genel bir analitik mekanizması ortaya çıkarılmış ve tüm doğal sayılar üzerinde evrensel (sonlu `decide` kullanmayan) Lean 4.37.0-rc1 + Mathlib ispatı tamamlanmıştır.

### 1.1 Genel Kübik Alt Sınır ve Sıfır-Bolluk Engelleme Teoremi

1. **Genel Kübik Alt Sınır (`cubic_b2_lower_bound`)**: Her sonlu, boş olmayan 3-düzenli basit çizge `G` için her tam yakma dizisi `T` turda bitiyorsa:
   `4 * T >= |V(G)| + 6`, yani `b_2(G) >= ceil((|V(G)| + 6) / 4)`.
   - Çift `n = 2k` (`|V| = 4k`) için bu sınır doğrudan `b_2(G) >= k + 2` verir.
   - Tek `n = 2k + 1` (`|V| = 4k + 2`) için bu temel sınır yalnızca `4 * T >= 4k + 8`, yani `T >= k + 2` verir; `+1` kusuru açıklayamaz.

2. **Tek-Yarı Kübik Sıfır-Bolluk Engelleme Teoremi (`cubic_odd_half_lower_bound`)**: `G`, `|V(G)| = 4k + 2` düğümlü sonlu bir 3-düzenli basit çizge olsun. Eğer `G` ne bir **elmas** (`K_4 - e`, yani 2 ortak komşusu olan bitişik iki düğüm) ne de **`K_{2,3}`** (aynı 3-komşuluğa sahip iki farklı düğüm) alt çizgesini içeriyorsa:
   `b_2(G) >= k + 3`.

3. **Çevre (Girth) >= 5 Sonucu (`cubic_girth5_odd_half_lower_bound`)**: Üçgen (`K_3`) ve 4-çevrim (`C_4`) içermeyen her `4k + 2` düğümlü 3-düzenli çizgede (ör. Petersen çizgesi `GP(5,2)`, Heawood çizgesi vb.) `b_2(G) >= k + 3`.

4. **Tek Prizmalar (`prism_odd_b2_lower_bound`)**: Tüm `k >= 1` (`n = 2k + 1 >= 3`) için `GP(2k + 1, 1) = C_{2k+1} □ K_2` çizgesi 3-düzenli, elmas-serbest ve `K_{2,3}`-serbesttir; dolayısıyla:
   `b_2(GP(2k + 1, 1)) >= k + 3`.
   Önceki iki-cepheli fermuar üst sınırı `T = k + 3` (`n >= 4`, ayrıca `GP(3,1)` için `T = 4 = 1 + 3`) ile birleşince:
   **Tüm `n >= 3` için `b_2(GP(n, 1)) = ceil(n / 2) + 2` kesin olarak kapanır.**

5. **Tek Möbius Merdivenleri (`mobius_odd_b2_lower_bound`)**: Tüm `k >= 2` (`n = 2k + 1 >= 5`) için `M_{2(2k+1)}` çizgesi 3-düzenli, üçgen-serbest (dolayısıyla elmas-serbest) ve `K_{2,3}`-serbesttir; dolayısıyla:
   `b_2(M_{2(2k+1)}) >= k + 3`.
   İki-cepheli fermuar üst sınırı ile birleşince:
   **Tüm `n >= 4` için `b_2(M_{2n}) = ceil(n / 2) + 2` kesin olarak kapanır** (istisna: `M_6 = K_{3,3}`, burada `K_{2,3}` mevcuttur ve `b_2(M_6) = 3 = k + 2`).

6. **Çift Aile Alt Sınırları (`prism_even_b2_lower_bound`, `mobius_even_b2_lower_bound`)**: Tüm `k >= 2` için `b_2(GP(2k, 1)) >= k + 2` ve `b_2(M_{4k}) >= k + 2`.

---

## 2. Analitik İspatın Mekanizması

### 2.1 Potansiyel Fonksiyonu ve Monotonluk

Her `S ⊆ V` için yönlü iç kenar sayısı `dirEdges(S) = sum_{u in S} |N(u) ∩ S| = 2 |E(G[S])|` ve kübik yakma potansiyeli:
`Ψ(S) = 4 |S| - 2 |E(G[S])|`
tanımlanır. `G` 3-düzenli olduğundan `dirEdges(S) <= 3 |S|` ve dolayısıyla `Ψ(S) >= |S| >= 0` sağlanır.

- Yeni bir düğüm `v ∉ S` eklendiğinde `Ψ(S ∪ {v}) = Ψ(S) + 4 - 2 |N(v) ∩ S|`.
- Deterministic yayılım (`propStep`): `|N(v) ∩ B| >= 2` olan düğümler eklendiğinde `4 - 2 |N(v) ∩ B| <= 0` olduğundan `Ψ(propStep(B)) <= Ψ(B)`.
- Tohum ekleme: `B_{t+1} = insert (s_t) (propStep(B_t))` olduğundan `Ψ(B_{t+1}) <= Ψ(B_t) + 4`, tümevarımla `Ψ(B_t) <= 4 t`.

### 2.2 Tümleyen Özdeşliği ve Son Tur Kenar Sınırı

`U = V \ B` tümleyen kümesi için iki yönlü çapraz kenar eşitliği `e(B, U) = e(U, B)` ve 3-düzenlilik kullanılarak:
`|V| + 2 |U| = Ψ(B) + dirEdges(U)`
özdeşliği elde edilir (`complement_potential_eq`).

Eğer `B_{t+1} = V` ve `U = V \ B_t` boş değilse, son tohum `s_t` dışındaki her `w in U` düğümü `propStep(B_t)` ile yanmış olmalıdır; yani `|N(w) ∩ B_t| >= 2`, dolayısıyla `|N(w) ∩ U| <= 1`. Buradan:
- `|U| = 1` ise `dirEdges(U) = 0 <= 2|U| - 2`.
- `s_t ∉ U` ise `dirEdges(U) <= |U| <= 2|U| - 2` (`|U| >= 2`).
- `s_t in U` ise `dirEdges(U) <= deg_U(s_t) + (|U| - 1)` ve `deg_U(s_t) <= min(3, |U| - 1)`.
Her durumda `dirEdges(U) + 2 <= 2 |U|` sağlanır (`final_round_dirEdges_le`). Özdeşlikte yerine konulunca `|V| + 2 <= Ψ(B_t) <= 4 t`, ve `t <= T - 1` ile `|V| + 6 <= 4 T` çıkar.

### 2.3 Sıfır-Bolluk Zorlaması (`|V| = 4k + 2`, `T = k + 2`)

Varsayalım ki `T = k + 2` turda tam yanma mümkün olsun. Bu durumda `t = k + 1` için:
`4k + 2 + 2 |U| = Ψ(B_{k+1}) + dirEdges(U) <= 4(k + 1) + (2 |U| - 2) = 4k + 2 + 2 |U|`.
Dolayısıyla **her iki eşitsizlikte de sıfır bolluk (tam eşitlik)** zorunludur:
1. `Ψ(B_{k+1}) = 4(k + 1)` -> `s_k` tohumu `propStep(B_k)` dışında ve `N(s_k) ∩ B_{k+1} = ∅` olmalıdır (`zero_slack_seed_isolated`). Yani `s_k`'nın 3 komşusunun tamamı `U` içindedir: `|U| >= 3`.
2. `dirEdges(U) = 2 |U| - 2` -> `s_{k+1} in U` zorunludur ve `|U| <= 4` ile `deg_U(s_{k+1}) = |U| - 1` zorunludur.

Yalnızca iki durum kalır:
- **Durum A (`|U| = 3`)**: `N(s_k) = U` ve `s_{k+1} in U` düğümü `U \ {s_{k+1}} = {c, d}` ikilisine bitişiktir. Ayrıca `s_k` hem `s_{k+1}`'e hem `c, d`'ye bitişiktir. Bu, `{s_k, s_{k+1}, c, d}` üzerinde bir **elmas (`K_4 - e`)** oluşturur — çelişki!
- **Durum B (`|U| = 4`)**: `deg_U(s_{k+1}) = 3`, yani `N(s_{k+1}) = U \ {s_{k+1}} = {c, d, e}`. `s_k in B_{k+1}` olduğu için `s_k` ile `s_{k+1}` bitişik değildir; dolayısıyla `N(s_k) ⊆ U \ {s_{k+1}}` ve 3-düzenlilikten `N(s_k) = {c, d, e} = N(s_{k+1})`. Bu, `{s_k, s_{k+1}}` ve `{c, d, e}` üzerinde bir **`K_{2,3}`** oluşturur — çelişki!

---

## 3. Lean 4.37.0-rc1 + Mathlib Doğrulama Raporu

- **Dosya**: `bootstrap_burning/CubicOddParityDefectB2.lean` (51,935 bayt)
- **Derleme Job ID**: `k4_flex_042e2b_full_lean_v10`
- **Çıkış Kodu**: `0`, `stderr`: boş (sıfır hata, sıfır uyarı)
- **Sonlu `decide` kullanımı**: Yok; tüm teoremler evrensel olarak `∀ k : ℕ` (veya genel sonlu tip `V`) üzerinden ispatlanmıştır.

| Teorem | Kapsam | Aksiyomlar |
|---|---|---|
| `cubic_b2_lower_bound` | Tüm sonlu 3-düzenli çizgeler: `4*T >= |V| + 6` | `[propext, Classical.choice, Quot.sound]` |
| `cubic_odd_half_lower_bound` | `|V| = 4k+2`, elmas-serbest, `K_{2,3}`-serbest: `T >= k + 3` | `[propext, Classical.choice, Quot.sound]` |
| `cubic_girth5_odd_half_lower_bound` | `|V| = 4k+2`, girth >= 5: `T >= k + 3` | `[propext, Classical.choice, Quot.sound]` |
| `prism_odd_b2_lower_bound` | Tüm `k >= 1`, `GP(2k+1, 1)`: `T >= k + 3` | `[propext, Classical.choice, Quot.sound]` |
| `prism_even_b2_lower_bound` | Tüm `k >= 2`, `GP(2k, 1)`: `T >= k + 2` | `[propext, Classical.choice, Quot.sound]` |
| `mobius_odd_b2_lower_bound` | Tüm `k >= 2`, `M_{2(2k+1)}`: `T >= k + 3` | `[propext, Classical.choice, Quot.sound]` |
| `mobius_even_b2_lower_bound` | Tüm `k >= 2`, `M_{4k}`: `T >= k + 2` | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Bağımsız Python Doğrulama, Keskinlik Sayımı ve Statik vs. Dinamik Ayrımı

- **Betik**: `bootstrap_burning/cubic_odd_parity_defect_verify_20261212.py` (10,249 bayt)
- **Çalıştırma Job ID**: `k4_flex_042e2b_py_verify_v3` (`exit_code = 0`, boş `stderr`)
- **Özet SHA-256**: `81751bbe33210849e6a7fae96701c5af9b6204bf8db3f1dda7d0fad9761f8ced`

### 4.1 Hipotez Taraması (`n = 3..201`)
- `GP(n, 1)` için `n = 3..201`: tamamı 3-düzenli, elmas-serbest ve `K_{2,3}`-serbest (`prism_hypotheses_n3_to_201_all_pass = true`).
- `M_{2n}` için `n = 3` (`M_6 = K_{3,3}`): elmas-serbest ancak `K_{2,3}` içerir (`mobius_m6_has_k23 = true`).
- `M_{2n}` için `n = 4..201`: tamamı 3-düzenli, elmas-serbest ve `K_{2,3}`-serbest (`mobius_hypotheses_n4_to_201_all_pass = true`).

### 4.2 Kesin DFS `b_2(G)` ve Hipotez Keskinliği Tablosu

| Çizge | `|V|` (`k`) | Üçgen | Elmas | `K_{2,3}` | Kesin `b_2(G)` | Tanık Dizi | Yorum |
|---|---|---|---|---|---|---|---|
| `M_6 (K_{3,3})` | 6 (`k=1`) | Yok | Yok | **Var** | `3 = k+2` | `[0, 2, 4]` | `K_{2,3}` varken `+1` kusur düşer |
| `GP(3, 1)` | 6 (`k=1`) | Var | Yok | Yok | `4 = k+3` | `[0, 1, 3, 0]` | Üçgen var ama elmas yok -> teorem geçerli |
| `M_10` | 10 (`k=2`) | Yok | Yok | Yok | `5 = k+3` | `[0, 1, 4, 3, 7]` | Tek Möbius `+1` kusuru |
| `GP(5, 1)` | 10 (`k=2`) | Yok | Yok | Yok | `5 = k+3` | `[0, 1, 7, 3, 9]` | Tek prizma `+1` kusuru |
| `Petersen GP(5, 2)` | 10 (`k=2`) | Yok | Yok | Yok | `5 = k+3` | `[0, 2, 8, 4, 0]` | Girth 5 sonucuyla örtüşür |
| `Double-K23` | 10 (`k=2`) | Yok | Yok | **Var** | `4 = k+2` | `[0, 1, 5, 6]` | Bağlı, üçgensiz, elmassız ama `K_{2,3}`'lü karşı-örnek: `¬ HasK23` koşulu kesinlikle zorunlu |

### 4.3 Statik Bootstrap Perkolasyonu (`m_2(G)`) Negatif Kontrolü
Tek `n = 3, 5, 7, 9` için statik 2-komşu bootstrap perkolasyon sayısı `m_2(G)` hesaplandığında hem `GP(n, 1)` hem `M_{2n}` için `m_2(G) = k + 1` (`2, 3, 4, 5`) çıkmaktadır. Yani statik perkolasyon sayısı `+1` parite kusuru göstermez; kusur tamamen **dinamik (sıralı tohumlama) kaynaklıdır**.

### 4.4 İki-Cepheli Fermuar Üst Sınırı Doğrulaması (`n = 4..200`)
Kapalı form fermuar dizisi `T = ceil(n / 2) + 2` için hem `GP(n, 1)` hem `M_{2n}` ailelerinde `n = 4..200` aralığındaki 197 örneğin tamamında (197/197) tam yanma doğrulandı.

---

## 5. Kaynaklar ve OEIS Kontrolü
- *The 2-burning number of a graph*, arXiv:2411.02050v2 (13 Kasım 2024), Ars Combinatoria Vol. 161 (Aralık 2024): https://arxiv.org/pdf/2411.02050
- Wu & Li (2025), *The Generalized Burning Number of Gear Graph and Sun Graph*, JAMP 13, 157-165: https://www.scirp.net/journal/paperinformation?paperid=139969
- OEIS Kontrolü: `4, 4, 5, 5, 6, 6, 7, 7, 8, 8` dizisi `A004526` / `A008619` kaydırılmış dizisiyle örtüştüğünden yeni OEIS adayı değildir.
