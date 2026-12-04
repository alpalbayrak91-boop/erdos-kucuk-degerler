# Erdős #709 — CP-SAT Hadamard Sınırı 3-Blok Fark Sistemleri Taraması (`n = 12..16`, Eşik `n* = 17`)

- **Paket / Kaynak:** `EYLEM-3920-12010950` (eylem #3920)
- **Çözücü:** OR-Tools CP-SAT `9.14.6206` (Python `3.11.2`, seed `42`, `2` işçi)
- **Hadamard Koordinat Sınırı:** `H(m) = floor(6^((m - 2) / 2))` (`x_0 = z_0 = 0` öteleme normalizasyonu sonrası `m - 2` serbest değişken, satır `L2` normu `<= sqrt(6)`)
- **Kilitlenen 3-Blok Eşiği:** **`min{n : f_3block(n) >= 4} = 17`** (`n = 12..16` için 22/22 simetrisiz aday bölünme `INFEASIBLE`; `n = 17` `(6, 4, 6)` için `FEASIBLE`, `17` farklı eğim ve `M = 337` Erdős #709 tam sayı tanığı).
- **Referanslar:** [Erdős Problem #709](https://www.erdosproblems.com/709), [FormalConjectures 709.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/709.lean)

## 1. `n = 12..17` Özet Tablosu

| `n` | `m = n-1` | Hadamard `H(m)` | Toplam 3-Blok Bölünme | Aday Bölünme (`a<=c, min>m`) | CP-SAT Durumu | Toplam Süre (s) | Toplam Dal | Toplam Çatışma | 3-Blok `f(n)` |
|---:|---:|---:|---:|---:|---|---:|---:|---:|---|
| `12` | `11` | `3174` | `45` | `2` | TÜMÜ INFEASIBLE | `0.0712` | `3054` | `17` | `3` |
| `13` | `12` | `7776` | `55` | `1` | TÜMÜ INFEASIBLE | `0.0580` | `3021` | `25` | `3` |
| `14` | `13` | `19047` | `66` | `4` | TÜMÜ INFEASIBLE | `0.3842` | `18457` | `1209` | `3` |
| `15` | `14` | `46656` | `78` | `7` | TÜMÜ INFEASIBLE | `1.2594` | `56847` | `8458` | `3` |
| `16` | `15` | `114283` | `91` | `8` | TÜMÜ INFEASIBLE | `5.8430` | `235751` | `61781` | `3` |
| `17` | `16` | `279936` | `105` | `10` | FEASIBLE (`(6,4,6)`, 17 eğim) | `15.0435` | `298223` | `94137` | `>=4` |

## 2. Bölünme Bazlı CP-SAT Detay Tablosu (`n = 12..16` + `n = 17` Tanık)

| `n` | `m` | Bölünme `(a,b,c)` | Hedef `|D|` | `H(m)` | Durum | Süre (s) | Dal | Çatışma |
|---:|---:|---|---:|---:|---|---:|---:|---:|
| `12` | `11` | `(3,4,4)` | `12` | `3174` | `INFEASIBLE` | `0.0114` | `0` | `0` |
| `12` | `11` | `(4,3,4)` | `12` | `3174` | `INFEASIBLE` | `0.0595` | `3054` | `17` |
| `13` | `12` | `(4,4,4)` | `13` | `7776` | `INFEASIBLE` | `0.0579` | `3021` | `25` |
| `14` | `13` | `(3,5,5)` | `14` | `19047` | `INFEASIBLE` | `0.0155` | `0` | `0` |
| `14` | `13` | `(4,4,5)` | `14` | `19047` | `INFEASIBLE` | `0.1183` | `6514` | `418` |
| `14` | `13` | `(4,5,4)` | `14` | `19047` | `INFEASIBLE` | `0.0593` | `3192` | `61` |
| `14` | `13` | `(5,3,5)` | `14` | `19047` | `INFEASIBLE` | `0.1903` | `8751` | `730` |
| `15` | `14` | `(3,5,6)` | `15` | `46656` | `INFEASIBLE` | `0.0790` | `4231` | `53` |
| `15` | `14` | `(3,6,5)` | `15` | `46656` | `INFEASIBLE` | `0.0162` | `0` | `0` |
| `15` | `14` | `(4,4,6)` | `15` | `46656` | `INFEASIBLE` | `0.2319` | `9946` | `1799` |
| `15` | `14` | `(4,5,5)` | `15` | `46656` | `INFEASIBLE` | `0.1420` | `6726` | `651` |
| `15` | `14` | `(4,6,4)` | `15` | `46656` | `INFEASIBLE` | `0.0339` | `0` | `0` |
| `15` | `14` | `(5,3,6)` | `15` | `46656` | `INFEASIBLE` | `0.3800` | `14342` | `2420` |
| `15` | `14` | `(5,4,5)` | `15` | `46656` | `INFEASIBLE` | `0.3746` | `21602` | `3535` |
| `16` | `15` | `(3,6,6)` | `16` | `114283` | `INFEASIBLE` | `0.0808` | `4804` | `112` |
| `16` | `15` | `(4,4,7)` | `16` | `114283` | `INFEASIBLE` | `0.6767` | `29191` | `7661` |
| `16` | `15` | `(4,5,6)` | `16` | `114283` | `INFEASIBLE` | `0.4891` | `25175` | `5361` |
| `16` | `15` | `(4,6,5)` | `16` | `114283` | `INFEASIBLE` | `0.1812` | `8086` | `1394` |
| `16` | `15` | `(4,7,4)` | `16` | `114283` | `INFEASIBLE` | `0.0227` | `0` | `0` |
| `16` | `15` | `(5,4,6)` | `16` | `114283` | `INFEASIBLE` | `2.0547` | `82452` | `22508` |
| `16` | `15` | `(5,5,5)` | `16` | `114283` | `INFEASIBLE` | `0.8995` | `38098` | `11409` |
| `16` | `15` | `(6,3,6)` | `16` | `114283` | `INFEASIBLE` | `1.4359` | `47945` | `13336` |
| `17` | `16` | `(6,4,6)` | `17` | `279936` | `FEASIBLE` | `15.0435` | `298223` | `94137` |

## 3. `n = 17` (`m = 16`, `(6, 4, 6)`) CP-SAT Tanığı ve Erdős #709 Kaldırması

- **CP-SAT Minimal Açıklık Tanığı (`H(16) = 279936`, açıklık `16`):**
  - `X = [0, 2, 6, 8, 14, 16]` (`|X| = 6`)
  - `Y = [4, 7, 8, 11]` (`|Y| = 4`)
  - `Z = [0, 2, 6, 8, 14, 16]` (`|Z| = 6`)
  - Farklı 3-AP eğimleri (`17` adet): `[-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8]`
- **Somut Erdős #709 Tam Sayı Tanığı (`f(17) >= 4`):**
  - `A = [257, 262, 267, 272, 277, 282, 287, 292, 297, 302, 307, 312, 317, 322, 327, 332, 337]` (`n = 17`, `M = max(A) = 337`)
  - Pencere: `[start+1, start+1011]`, `start = 717579670743292075107236244933646157` (`3M = 1011`)
  - Penceredeki toplam farklı kat ofseti: **`16 < 17`** (Hall koşulu kırılır).

## 4. Kapsam ve Matematiksel Dürüstlük Notu

- Bu tarama **3-blok 3-AP fark sistemleri** (her bölenin `3M` penceresinde 3 bloktan 1'er kat seçtiği model) için `n = 12..16` aralığındaki tüm `22` simetrisiz aday bölünmeyi Hadamard sınırı altında (ve en zor `n = 16` `(5,4,6)`, `(5,5,5)` bölünmeleri için sınırsız `H = inf` kombinatoryal çapraz kontrolde) **`INFEASIBLE`** olarak kanıtlar ve `n = 17` için **`FEASIBLE`** tanığını üretir.
- Genel Erdős #709 probleminde `n = 1..12` için `f(n) = [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3]` ve `f(17) >= 4` koşulsuzdur; `n in {13, 14, 15, 16}` için kısa bölenlerin (`d <= 3M/4`, penceredeki kat sayısı `>= 4`) karma rejimi bu 3-blok taramasının dışındadır.
