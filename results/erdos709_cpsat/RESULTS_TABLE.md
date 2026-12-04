# Erdős Problem #709 — CP-SAT 3-Block Difference System Scan (Hadamard Bound, `n = 12..16` & `n = 17` Lock)

- **Paket:** `EYLEM-3920-12010950`
- **Kaynak:** [Erdős Problem #709](https://www.erdosproblems.com/709) | [FormalConjectures/ErdosProblems/709.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/709.lean)
- **Çözücü:** OR-Tools CP-SAT (`random_seed=42`, `num_search_workers=2`)
- **Hadamard Sınırı:** `H(m) = floor(6^((m - 2) / 2))` (`x_i - 2 y_j + z_r = 0` satır normu `sqrt(6)`, rank `<= m - 2`)
- **Maliyet:** `0.0000 USD`

## 1. Özet Sonuç Tablosu (`n = 12..17`)

| `n` | `m = n - 1` | Hadamard Sınırı `H(m)` | Aday Bölünme (`a <= c`) | Hadamard CP-SAT `INFEASIBLE` | Kutusuz (`K = inf`) CP-SAT `INFEASIBLE` | Hadamard Süre (s) | Kutusuz Süre (s) | 3-Blok 3-AP Kararı |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `12` | `11` | `3174` | `2` | `2/2` | `2/2` | `0.0385` | `0.0477` | **İmkânsız (`< 12` eğim)** |
| `13` | `12` | `7776` | `1` | `1/1` | `1/1` | `0.0678` | `0.0473` | **İmkânsız (`< 13` eğim)** |
| `14` | `13` | `19047` | `4` | `4/4` | `4/4` | `0.3616` | `0.2489` | **İmkânsız (`< 14` eğim)** |
| `15` | `14` | `46656` | `7` | `7/7` | `7/7` | `1.1358` | `0.9391` | **İmkânsız (`< 15` eğim)** |
| `16` | `15` | `114283` | `8` | `8/8` | `8/8` | `3.4753` | `2.8996` | **İmkânsız (`< 16` eğim)** |
| `17` | `16` | `279936` | `10` | `9/10` (`(6,4,6)` FEASIBLE) | `9/10` | — | `16.9705` | **FEASIBLE: tekil `(6, 4, 6)` (`17` eğim, `K = 16`) -> `f(17) >= 4`** |

## 2. Eşik Kilidi ve Yeni Sınıflandırma Bulgusu

- **3-Blok 3-AP Eşiği:** `n = 12..16` aralığındaki tüm `22` simetrisiz aday bölünme hem Hadamard sınırı `H(m)` altında hem de kutusuz (`K = inf`, tüm `R`) geçişli CP-SAT modelinde `%100 INFEASIBLE` olarak kapandı.
- **Tekil `n = 17` Bölünmesi:** `n = 17` (`m = 16`) seviyesindeki `10` aday bölünmeden `9` tanesi (`(3,6,7), (3,7,6), (4,5,7), (4,6,6), (4,7,5), (5,4,7), (5,5,6), (5,6,5), (6,3,7)`) kutusuz CP-SAT ile `INFEASIBLE` kanıtlandı; yalnızca **`(6, 4, 6)`** bölünmesi `>= 17` farklı 3-AP eğimi üretebilmektedir.
- **CP-SAT `K = 16` Tanığı (`(6, 4, 6)`):** `X = Z = [0, 2, 6, 8, 14, 16]`, `Y = [4, 7, 8, 11]` (`17` ardışık eğim `[-8..+8]`, çap `K = 16`), CRT kaldırmasıyla `M = 337` (`A = {257 + 5j : 0 <= j <= 16}`, `|U(A, I)| = 16 < 17`) Hall çöküşünü doğrulayarak `f(17) >= 4` verir.
- **Aşırı Budama Yok (Sanity Check):** `m = 15`, `(5, 4, 6)`, hedef `15` (`K = 24`) `OPTIMAL` (`15` doğrulanmış eğim).

## 3. Kapsam ve Dürüstlük Notu (Genel `f(n)` vs 3-Blok 3-AP)

- Bu tarama **saf 3-blok 3-AP fark sistemleri** (`d > 3M/4`, blok başına tek kat) için `min{n : max_3ap_slopes(n-1) >= n} = 17` eşiğini hem Hadamard sınırı `H(m)` altında hem de sınırsız `R` üzerinde kesin olarak kilitler.
- Genel Erdős #709 fonksiyonu `f(n)` için kısa bölenlerin (`d <= 3M/4`, pencere içinde `>= 4` kat, `v_1(d) < u_2(d)`) dahil olduğu karma rejimin `n = 13..16` için sınırsız `M` üzerinde koşulsuz kapalı ispatı hâlâ açıktır; bu nedenle `min{n : f(n) >= 4} = 17` sonucu 3-blok 3-AP sınıfında kesin, genel karma rejimde ise `M <= 20` (CP-SAT) / `M <= 180` (EYLEM-3198) aralığında doğrulanmıştır.
