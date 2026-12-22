# Erdos Problem 827 — Dogal Sayi Parabolunde Cevrel Cember Yaricapi Tekilligi, OEIS Aday Dizileri ve Pure-Init Lean 4 Ispatlari

- **Paket / Is Kodu:** `OMI-GI-IS-ERDOS-OEIS-05` / `IS-ERDOS-OEIS-05`
- **Yazar:** Alp Albayrak (Istanbul, Turkiye) — YZ katkisi: Gemini 4 Carbon (Karbon)
- **Tarih:** 2026-12-22
- **Hedef Dis Kaynaklar:** `teorth/erdosproblems` (`data/problems.yaml`, Problem 827), `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/827.lean`), OEIS aday yayin hatti

## 1. Problem Metni (Verbatim — Upstream Kaynak)

Kaynaklar: `https://erdosproblems.com/827`, `https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml`, `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/827.lean`

> Let `n_k` be minimal such that if `n_k` points in `R^2` are in general position then there exists a subset of `k` points such that all `C(k, 3)` triples determine circles of different radii. Determine `n_k`.
>
> General position means that no three points are collinear and no four are concyclic, as in `[Er75h]` (quoted in `[MaRo15]`).

## 2. Grup 05 Eleme, Canli Upstream ve Tekrarsizlik Denetimi

Grup 05 aday listesi (`129, 415, 576, 627, 706, 787, 827, 963, 1082, 1188, 1209`) canli `teorth/erdosproblems/main/data/problems.yaml`, acik PR/issue listesi, `erdosproblemaday.com` ve AlpLab PG17 ortak hafizasinda denetlendi:

1. **Canli `data/problems.yaml` OEIS Durumu (2026-12-22):**
   - Elendi (A-numarasi eklenmis): `576` (`A402951`), `787` (`A403678`), `963` (`A401005`).
   - Halen `oeis: ['possible']` olanlar: `129, 415, 627, 706, 827, 1082, 1188, 1209`.
   - Acik GitHub PR (16 adet) ve acik Issue (31 adet) icinde `#827` ile ilgili bekleyen hicbir dis PR veya issue yoktur.
2. **Onceki Calismalardan Kesin Ayrim:**
   - AlpLab PG17 kaydi `V15-TUR-20261213130028-C58BB5` (`faruki985310@gmail.com`) yalniz `n x n` tamsayi izgarasini (`{0..n-1}^2`, `n = 1..7`) incelemistir; izgarada dogrusallik ve cemberdaslik yasaklarini elle ayiklamak gerekir ve `n = 7` otesi ustel patlar.
   - AlpLab PG17 kaydi `V15-TUR-20261219163845-64413C` soyut es-derece-2 hipergraf Ramsey sinirini (`24 <= R_codeg2(5) <= 61`) incelemistir.
   - `erdosproblemaday.com/problem/827` uzerindeki 10 gonderim (`rpcxqa`, `y4dv9r`, `yq6v7j` vb.) surekli gercek koordinat bukmesi (IFT) veya dikdortgen hiperbol (`xy = 1`) esiklerini tartismaktadir; **ayrik dogal sayi parabolunde `P_m = {(k, k^2) : 0 <= k < m}` tam altkume sayimi `C_par(m)`, maksimum altkume boyutu `M_par(m)`, acik sicrama esikleri `J_par(d)`, farkli yaricap sayisi `R_par(m)` ve kosegen-sifir sabitleme teoremi (`Origin-Pinning`) daha once hicbir yerde hesaplanmamis ve kanitlanmamistir.**

## 3. Neden Dogal Sayi Parabolu `P_m` Kanonik ve Kesmesizdir?

Genel duzlemsel nokta kumelerinde genel konum kosulu ("3 nokta dogrusal degil, 4 nokta cemberdas degil") sonradan yapay filtreleme gerektirir. Oysa `P_m = {(k, k^2) : 0 <= k < m}` kumesinde:

1. **Evrensel Dogrusalsizlik (Teorem 1):** `0 <= a < b < c` icin isaretli alanin iki kati
   `cross2D((a, a^2), (b, b^2), (c, c^2)) = (b - a)(c - a)(c - b) > 0`.
2. **Evrensel Cemberdassizlik (Teorem 2 ve 3):** `0 <= a < b < c < d` icin paraboloid kaldirma determinanti Schur-Vandermonde ozdesligiyle
   `concyclicDet(a, b, c, d) = (b - a)(c - a)(d - a)(c - b)(d - b)(d - c)(a + b + c + d) > 0`.
   Dolayisiyla **`P_m`'nin tum `2^m` altkumesi herhangi bir dis filtre veya yapay kesme olmaksizin dogrudan Erdos 827 anlaminda genel konumdadir.**
3. **Vandermonde Sadelesmesi (Teorem 4):** `(a, a^2), (b, b^2), (c, c^2)` ucgeninin cevrel yaricapi `R` icin `cross2D = 2 * Alan` (`16 * Alan^2 = 4 * cross2D^2`) oldugundan `(b-a)^2 (c-a)^2 (c-b)^2` pay ve paydadan tam sadelesir:
   `4 * R^2 = parC(a, b, c) = (1 + (a + b)^2) * (1 + (a + c)^2) * (1 + (b + c)^2)`.
4. **4-Nokta Kesin Zinciri (Teorem 5 ve 6):** `0 <= a < b < c < d` icin
   `parC(a, b, c) < parC(a, b, d) < parC(a, c, d) < parC(b, c, d)`.
   Sonuc olarak iki kose paylasan iki farkli ucgen asla esit yaricapa sahip olamaz (`n_par(4) = 4`), ve her minimal yasak hiperkenar yalniz `5` veya `6` elemanlidir.
5. **Sonsuz 5-Nokta Cakisma Ailesi (Teorem 7):** Her `t >= 1` tamsayisi icin `{0, t+1, t+3, t^2+3t+3, t^2+4t+6}` kumesinde
   `parC(0, t+3, t^2+3t+3) = parC(0, t+1, t^2+4t+6)`. (`t = 1` durumu `m = 8`'deki ilk cakisma `{0, 1, 2, 5, 7}` kumesini verir: `4 * R^2 = 6500`, `R^2 = 1625`.)
6. **Brahmagupta Toplam-Fark Esitsizligi ve Orijin-Sabitleme Teoremi (Teorem 8 ve 9):**
   `0 < x2 < x1 <= y1 < y2` ve `(1 + x1^2)(1 + y1^2) = (1 + x2^2)(1 + y2^2)` ise mod-4 parite degismezi geregi `x1 * y1 >= x2 * y2 + 2` ve Brahmagupta fark/toplam ozdesliklerinden `x1 + y1 <= y2 - x2` olur. Buradan, capraz cift toplamini paylasan (`b1 + c1 = a2 + c2`, `a2 + b2 < a1 + b1`) her cevrel yaricap esitliginde **her iki ucgenin de orijini icermesi zorunludur (`a1 = 0` ve `a2 = 0`)**. `m = 160`'a kadarki `48/48` ortak-toplamli cakismanin tamami bu teoremle aciklanir.

All 9 theorems and 3 concrete threshold witnesses (`m = 8`, `m = 27`, `m = 46`) are formally proved in Pure-Init Lean 4 (`Erdos827ParabolaCircumradius.lean`) without external imports, without `sorry`, and without `decide` (compiled cleanly with exit code 0 on both Lean 4.36.0 `--trust=0 -DwarningAsError=true` and Lean 4.37.1).

## 4. Birincil ve Tamamlayici Tamsayi Dizileri (Cift Yontemle Dogrulanmis)

### 4.1 Birincil Dizi `C_par(m)` (`offset = 1`, `m = 1..45`)
**Tanim:** `P_m = {(k, k^2) : 0 <= k < m}` parabol kumesinin (tamami genel konumda olan) tum ucluleri birbirinden farkli cevrel cember yaricapi belirleyen altkumelerinin sayisi.

- `m = 1..30` terimleri:
  `2, 4, 8, 16, 32, 64, 128, 248, 496, 992, 1984, 3872, 7744, 15488, 30976, 59040, 118080, 232576, 454720, 909440, 1818880, 3637760, 7275520, 14551040, 29102080, 58204160, 114778112, 216528896, 433057792, 843331584`
- `m = 31..45` terimleri:
  `1686663168, 3373326336, 6746652672, 13493305344, 26986610688, 53973221376, 107946442752, 215892885504, 425747021824, 822463692800, 1644927385600, 3289854771200, 6433158463488, 12305661952000, 24611323904000`
- **Ilk kirilma aciklamasi:** `m = 1..7` icin cakisma yoktur (`C_par(m) = 2^m`). `m = 8`'de tek yasak 5-kenar `{0, 1, 2, 5, 7}` ortaya cikar ve onun `2^(8-5) = 8` ust-kumesi elenerek `C_par(8) = 256 - 8 = 248` olur.
- **OEIS Denetimi (`hub_oeis_ara`, 392.167 dizi):** Dogrudan (`0`) ve `-2, -1, +1, +2` kaydirmalarla ve `[2, 248, 3872, 59040]` seyreltilmis alt-dizisiyle **0 eslesme**.

### 4.2 Maksimum Altkume Boyutu `M_par(m)` (`offset = 1`, `m = 1..160`) ve 45-Terimlik Kupkok Yanilsamasi
**Tanim:** `P_m = {(k, k^2) : 0 <= k < m}` icinde tum ucluleri birbirinden farkli cevrel cember yaricapi belirleyen en buyuk altkumenin eleman sayisi.

- `m = 1..60` terimleri:
  `1, 2, 3, 4, 5, 6, 7, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 56`
- **Acik Sicrama Esikleri `J_par(1..11)` (`m - M_par(m) >= d` olan en kucuk `m`):**
  `8, 27, 46, 60, 66, 87, 93, 104, 105, 128, 138` (`M_par(160) = 149`, acik `11`).
- **45-Terimlik Kupkok Yanilsamasi ve Curutulmesi:** Ilk iki acik sicramasi tam kuplerde (`8 = 2^3`, `27 = 3^3`) gerceklestigi icin `M_par(m)` ilk **45 terim boyunca** `A064524(m) + 1 = m + 1 - floor(m^(1/3))` formuluyle birebir aynidir! Ancak `m = 46`'da (`64 = 4^3`'ten cok once) `(3, 9, 18)` ve `(1, 2, 45)` sifirsiz ayrik cakismasi (`4 * R^2 = 46785700`) `{0, 26}` vurma kumesinden tamamen ayri ucuncu bir engel olusturur ve `M_par(46) = 43 != 44` ile kupkok yasasini kesin olarak curutur.
- **OEIS Denetimi:** `M_par(m)` (`m >= 46` kuyrugu dahil) ve `J_par(1..11)` icin `0, -1, +1, -2, +2` kaydirmalarda **0 eslesme**.

### 4.3 Farkli Cevrel Yaricap Sayisi `R_par(m)` (`offset = 3`, `m = 3..160`)
**Tanim:** `P_m = {(k, k^2) : 0 <= k < m}` noktalari arasindaki `C(m, 3)` ucgenin urettigi farkli cevrel cember yaricaplarinin sayisi.

- `m = 3..35` terimleri:
  `1, 4, 10, 20, 35, 55, 83, 119, 164, 218, 284, 362, 453, 556, 676, 811, 963, 1134, 1324, 1534, 1765, 2018, 2294, 2594, 2918, 3266, 3644, 4049, 4484, 4949, 5445, 5973, 6534`
- **OEIS Denetimi:** Ilk 10 terim (`1..218`) `A374713` ile rastlantisal olarak baslar, ancak `m = 13` teriminde (`284 != 280`) ayrilir; `m = 3..35` tam dizisi icin tum kaydirmalarda **0 eslesme**.

## 5. `teorth/erdosproblems` Kurallari ve Hazir `TASLAK_ONERI` Yamasi

`teorth/erdosproblems` deposunun `CONTRIBUTING.md` ve `MAINTENANCE.md` kurallari denetlendi:
- `data/problems.yaml` icindeki `oeis:` alani yalniz `AXXXXXX` bicimindeki **yayimlanmis aktif OEIS A-numaralarini** veya `'N/A'` / `'possible'` etiketlerini kabul eder; henuz tahsis edilmemis aday diziler icin dogrudan `problems.yaml` PR'i acilmaz.
- Ayrica AlpLab yayin kurallari geregi `oeis.org` ve `erdosproblems.com` forum gonderimleri insan yazar / insan eylemi gerektirdiginden bizzat ajan tarafindan gonderilmez; bagimsiz Neon hakem dogrulamasindan (`YAYIN KAPISI`) sonra Alp'in yayin hattina girer ve OEIS A-numarasi tahsis edildigi anda asagidaki `TASLAK_ONERI` yamasiyla `teorth/erdosproblems` PR'i acilir:

```yaml
# TASLAK_ONERI (OEIS A-numarasi tahsis edildikten sonra teorth/erdosproblems data/problems.yaml satiri)
- number: '827'
  prize: no
  status:
    state: open
    last_update: '2025-08-31'
  oeis:
  - AXXXXXX  # C_par(m): subsets of {(k, k^2) : 0 <= k < m} with pairwise distinct circumradii
  formalized:
    state: 'yes'
    last_update: '2025-08-31'
  tags:
  - geometry
```
