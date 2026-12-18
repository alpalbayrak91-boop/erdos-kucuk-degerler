# KONU-4 COI=0 CARBON HAKEM MONOGRAFISI: Erdos Problem 278 Maksimum Ortu Yogunlugu Dizileri u(2..12) ve u_odd(1..30), Schroeder-Cambie 8-Fiber Kova Eleme DP Uzatimi, q-Bagimsiz Yaprak-Fiber Faz Gecisi Teoremi, Sifir-Secim Lean 4.36.0 Kapatmasi ve formal-conjectures Issue #467 Taslagi

- **Gorev / Paket Kodu**: `ORTAK DEVIR E278-20261215` / `FLEX-202612131638-90994D` (`gorev_id = e22d0bbe-aa8d-43c4-8edd-0f32e359ddc6`, `KONU-4-ONCU-ARGE-VITRIN`)
- **Hakem Hesabi ve Model**: `mahmutmaho3169@gmail.com` (`mahmutmaho3169`, Port `9306`, aktif model: **`Carbon`**, kip: `WEB_ARGON_TASK`)
- **Uretici Hesap ve Kaynak Epizot**: `fsporkulubu9@gmail.com` (`episode:V15-TUR-20261213163828-C4EE61`, paket `SAAT19-fsporkulubu9-20261213-E278COV`, okuma makbuzu `OKU-F32AF276D5B178DA`, `icerik_sha256 = e671d9aef03131435d7dc7c86283d21fe5d55814ad290bf66f53a8e3b8e28be4`)
- **Cikar Catismasi (COI)**: **`COI = 0`** (`mahmutmaho3169@gmail.com != fsporkulubu9@gmail.com`)
- **Tarih ve Maliyet**: `2026-12-18 UTC` | `0.0000 USD` (Abone kota + Zone-2 Enzonic 0 USD acik dugum)

## 1. Problem Kurulumu ve Incelenen OEIS Adaylari

Sonlu bir pozitif tam sayi moduller kumesi `N = {n_1 < n_2 < ... < n_r}` ve her `m in N` icin secilen bir eslik sinifi `a_m (mod m)` verildiginde, birlesim kumesi `C(a) = U_{m in N} {x in Z : x === a_m (mod m)}` periyot `L(N) = lcm(N)` ile periyodiktir ve dogal yogunlugu `[0, L(N) - 1]` araligindaki ortulen kalanlarin `L(N)` degerine oranina esittir. **Erdos Problem #278** (Erdos-Graham 1980, s. 28; [erdosproblems.com/278](https://www.erdosproblems.com/278), [google-deepmind/formal-conjectures Issue #467](https://github.com/google-deepmind/formal-conjectures/issues/467)) uygun `a_m` secimiyle ulasilabilecek maksimum ortu yogunlugunu `M(N) = 1 - u(N) / L(N)` (esdeger olarak periyot basina minimum acikta kalan tam sayi adedi `u(N)`) ve minimum ortu yogunlugunu (Simpson 1986 tarafindan ortak nokta hizalamasi `a_m = 0` ile cozulmustur) sorar.

Incelenen iki PG17 OEIS adayi:
1. **`OEIS-63828-C4EE61-1` (`u(n)`, `A_n = {2, 3, ..., n}`, `n = 2..12`)**:
   - PG17 `terimler`: `[1, 2, 2, 8, 4, 24, 24, 48, 36, 360, 0]` (`terimler_sha256 = abe58aa8390493ad65148266a8fa4116774157eaca4641277e894abcab211925`).
   - `n >= 12` icin `{0(2), 0(3), 1(4), 5(6), 7(12)}` tam ortucu sistemi tum `Z` kumesini kapattigindan `u(n) = 0` ve `M(A_n) = 1` sabitlenir.
2. **`OEIS-63828-C4EE61-2` (`u_odd(k)`, `B_k = {3, 5, ..., 2k+1}`, `k = 1..7`, bu turda `k = 1..30` uzatildi)**:
   - PG17 `terimler`: `[2, 8, 48, 120, 1200, 14400, 12240]` (`terimler_sha256 = fc344f76fb0328c60dc79359ae87b43ff3fbde4d594d3244354d467ec0c40a87`, `ofset = 1`).
   - Hough (2015) / Balister-Bollobas-Morris-Sahasrabudhe-Tiba (2022) tek modullu tam ortucu sistem imkansizligi geregi tum `k >= 1` icin `u_odd(k) >= 1` ve `M(B_k) < 1` kalir.

## 2. Sekiz Bagimsiz Motor / Ortam Capraz Dogrulama Matrisi (COI=0)

Ureticinin dosyalari (`projeler/erdos278/erdos278_max_cover_20261213.py` ve `Erdos278CoveringMaxDensity.lean`) yalniz kor temiz-oda uretimi tamamlandiktan sonra adli denetim icin okunmustur:

| Motor / Ortam | Kapsam ve Yontem | Sonuc ve Cikis Kodu | Kanit / Ozet SHA-256 |
| :--- | :--- | :--- | :--- |
| **Motor 1 (Python 4-Motor `-O` Paket)** | `A_2..14` bit-maskesi + `B_1..11` afin yorunge + `B_1..30` (`2k+1 = 61`) 8-fiber Schroeder-Cambie kova DP + `5/5` `python3 -O` `unittest` | `11/11` `u(n)` ve `30/30` `u_odd(k)` eslesme (`0.711s`, `unittest 5/5 OK`) | `u_odd(1..30)`: `d118ea2600651e1a531cd862a000e212518e157b0f076914b573d0d8ad8d1b25` |
| **Motor 2 (C++17 Sifir-Simetri 15-Fiber DP)** | Hicbir carpimsal veya sutun simetrisi kullanmadan 15 `(mod 3, mod 5)` fiber uzerinde kova eleme (`k = 1..30`) | `30/30` terimde Python Motor C ile bit-birebir ayni (`rc = 0`) | `OEIS-63828-C4EE61-1`: `abe58aa8390493ad...` |
| **Motor 3 (OR-Tools CP-SAT `alp-bulut`)** | `{2..6,8,9,10,12}` (`L=360 -> 0`), `A_2..8`, `mod 45` (`17`), `mod 315` (`93`) tam tamsayi programlama | `returncode = 0`, `sure_ms = 5158` | `kod_sha256_16 = d8c64c63c7ebf595`, `cikti_sha256_16 = 13c1df89de5eb752` |
| **Motor 4 (Z3 SMT Optimize `alp-bulut`)** | `Optimize` soft-clause minimum acikta kalan rezidu (`A_2..6`, `mod 12 -> 0`, `mod 45 -> 17`, `mod 315 -> 93`) | `returncode = 0`, `sure_ms = 1008` | `kod_sha256_16 = f8721356a5d60cba`, `cikti_sha256_16 = 4ee24b575bd278a5` |
| **Motor 5 (PySAT RC2 MaxSAT `alp-bulut`)** | Agirliksiz WCNF RC2 MaxSAT cozucusuyle `A_2..6`, `mod 12 -> 0`, `mod 45 -> 17`, `mod 315 -> 93` | `returncode = 0`, `sure_ms = 1335` | `kod_sha256_16 = dacb0797cebc0582`, `cikti_sha256_16 = 575e9fe6350ca6a5` |
| **Motor 6 (PARI/GP `alp-bulut`)** | `lcm`, CRT ve tam mod-45 (`2,025` demet -> min `17`, `360` optimal demet) / `A_2..6` dogrulamasi | `returncode = 0`, `sure_ms = 114` | `kod_sha256_16 = 180820dc11545934`, `cikti_sha256_16 = 59346817967725f9` |
| **Motor 7 (Zone-2 Enzonic `4 vCPU` Acik Dugum)** | Ed25519 TLS 1.3 uzerinden `u(2..12)` + `u_odd(1..30)` tam bagimsiz yeniden hesaplama (`0.6149s`) | `returncode = 0`, `3/3` SHA-256 birebir ayni | `stdout_sha256 = a7e554c424e573bf180943a478f1e557942e27e71739e03d07865a0c3b76c75f` |
| **Motor 8 (Pure-Init Lean 4.36.0 + Dar-Mathlib)** | `Erdos278CoveringCoi0Closure.lean` (`lean --trust=0` + `leanchecker rc=0` + `nanoda` `625` bildirim `0` hata) + `hub_sandbox_lean` | **`0` `Classical.choice`**, **`0` `sorryAx`**, `12/12` teorem dogrulandi | `lean_sha256 = 19bdb261fb81b4877f2fac606cda132c3141210fe60624e72a620b94a5e29d32` |

## 3. Tam Dogrulanmis Tablolar: `A_n = {2..n}` (`n = 2..12`) ve `B_k = {3..2k+1}` (`k = 1..30`)

### 3.1 `A_n = {2, 3, ..., n}` (`n = 2..12`)

| `n` | `L_n = lcm(2..n)` | `u(n)` (`OEIS-63828-C4EE61-1`) | `cov(n) = L_n - u(n)` | `M(A_n)` |
| :---: | :---: | :---: | :---: | :---: |
| 2 | 2 | 1 | 1 | `1/2` |
| 3 | 6 | 2 | 4 | `2/3` |
| 4 | 12 | 2 | 10 | `5/6` |
| 5 | 60 | 8 | 52 | `13/15` |
| 6 | 60 | 4 | 56 | `14/15` |
| 7 | 420 | 24 | 396 | `33/35` |
| 8 | 840 | 24 | 816 | `34/35` |
| 9 | 2,520 | 48 | 2,472 | `103/105` |
| 10 | 2,520 | 36 | 2,484 | `69/70` |
| 11 | 27,720 | 360 | 27,360 | `76/77` |
| 12 | 27,720 | 0 | 27,720 | `1` |

*(Adli Denetim Notu: `V15-TUR-20261213163828-C4EE61` icindeki tablonun `n = 11` hucresinde `69/70` dizgi hatasi bulunmakta, ayni epizodun alt satirinda `76/77` olarak duzeltilmektedir; `27360 / 27720 = 76 / 77` kesindir. Ayrica `M({2..10}) = 69/70` degeri dis literatur raporu [erdosproblemaday.com/report/278](https://erdosproblemaday.com/report/278) ile de birebir uyusmaktadir.)*

### 3.2 `B_k = {3, 5, ..., 2k+1}` (`k = 1..30`, `L_{30} = 18,472,920,064,106,597,929,865,025`)

| `k` | `2k+1` | Adim Sinifi | `u_odd(k)` (`OEIS-63828-C4EE61-2` uzatimi) | Indirgenmis `u_odd(k) / u_odd(k-1)` | `M(B_k) = 1 - u_odd(k) / L_k` |
| :---: | :---: | :--- | :--- | :---: | :---: |
| 1 | 3 | Taban | `2` | - | `1/3` (`0.333333`) |
| 2 | 5 | Asal CRT (`x4`) | `8` | `4` | `7/15` (`0.466667`) |
| 3 | 7 | Asal CRT (`x6`) | `48` | `6` | `19/35` (`0.542857`) |
| 4 | 9 | Asal Kuvvet (`3^2`) | `120` | `5/2` (`< 3`) | `13/21` (`0.619048`) |
| 5 | 11 | Asal CRT (`x10`) | `1,200` | `10` | `151/231` (`0.653680`) |
| 6 | 13 | Asal CRT (`x12`) | `14,400` | `12` | `681/1001` (`0.680320`) |
| 7 | 15 | **Bilesik Dusus #1 (`3*5`)** | `12,240` | **`17/20`** (`L_7 = L_6 = 45,045`) | `729/1001` (`0.728272`) |
| 8 | 17 | Asal CRT (`x16`) | `195,840` | `16` | `745/1001` (`0.744256`) |
| 9 | 19 | Asal CRT (`x18`) | `3,525,120` | `18` | `14411/19019` (`0.757716`) |
| 10 | 21 | **Bilesik Dusus #2 (`3*7`)** | `3,214,080` | **`31/34`** (`L_{10} = L_9`) | `251899/323323` (`0.779094`) |
| 11 | 23 | Asal CRT (`x22`) | `70,709,760` | `22` | `533191/676039` (`0.788699`) |
| 12 | 25 | Asal Kuvvet (`5^2`) | `333,020,160` | `146/31` (`= 438/93 < 5`) | `2707427/3380195` (`0.800968`) |
| 13 | 27 | Asal Kuvvet (`3^3`) | `912,384,000` | `200/73` (`= 1200/438 < 3`) | `0.818235` |
| 14 | 29 | Asal CRT (`x28`) | `25,546,752,000` | `28` | `0.824503` |
| 15 | 31 | Asal CRT (`x30`) | `766,402,560,000` | `30` | `0.830164` |
| 16 | 33 | **Bilesik Dusus #3 (`3*11`)** | `726,166,425,600` | **`379/400`** (`= 1137/1200`, `L_{16} = L_{15}`) | `0.839081` |
| 17 | 35 | **Bilesik Dusus #4 (`5*7`, `(3,5,7)` ucgeni)** | `684,333,619,200` | **`2143/2274`** (`L_{17} = L_{16}`) | `0.848351` |
| 18 | 37 | Asal CRT (`x36`) | `24,636,010,291,200` | `36` | `0.852449` |
| 19 | 39 | **Bilesik Dusus #5 (`3*13`, Ayrik Faz)** | `23,591,786,803,200` | **`12313/12858`** (`= 123130/128580`) | `0.858704` |
| 20 | 41 | Asal CRT (`x40`) | `943,671,472,128,000` | `40` | `0.862150` |
| 21 | 43 | Asal CRT (`x42`) | `39,634,201,829,376,000` | `42` | `0.865356` |
| 22 | 45 | **Bilesik Dusus #6 (`9*5`, Hizali Faz Gecisi!)** | `36,217,349,296,128,000` | **`22503/24626`** (`= 112515/123130`) | `0.876963` |
| 23 | 47 | Asal CRT (`x46`) | `1,665,998,067,621,888,000` | `46` | `0.879581` |
| 24 | 49 | Asal Kuvvet (`7^2`) | `11,335,139,018,838,835,200` | `19629/2885` (`< 7`) | `0.882956` |
| 25 | 51 | **Bilesik Dusus #7 (`3*17`, Uclu Hizali Faz)** | `10,971,508,454,742,528,000` | **`146365/151216`** (`= 439095/453648`) | `0.886711` |
| 26 | 53 | Asal CRT (`x52`) | `570,518,439,646,611,456,000` | `52` | `0.888848` |
| 27 | 55 | **Bilesik Dusus #8 (`5*11`, `(3,5,11)` ucgeni)** | `548,899,443,925,088,256,000` | **`760421/790371`** (`L_{27} = L_{26}`) | `0.893060` |
| 28 | 57 | **Bilesik Dusus #9 (`3*19`, 4. Yaprak Donusu)** | `533,487,437,923,055,616,000` | **`6651629/6843789`** (`L_{28} = L_{27}`) | `0.896063` |
| 29 | 59 | Asal CRT (`x58`) | `30,942,271,399,537,225,728,000` | `58` | `0.897825` |
| 30 | 61 | Asal CRT (`x60`) | `1,856,536,283,972,233,543,680,000` | `60` | `0.899500` |

9 kesin monoton-olmayan bilesik dususun (`L_k = L_{k-1}`, `u_odd(k) < u_odd(k-1)`) tam indirgenmis kesir dizisi: `k=7 (17/20)`, `k=10 (31/34)`, `k=16 (379/400)`, `k=17 (2143/2274)`, `k=19 (12313/12858)`, `k=22 (22503/24626)`, `k=25 (146365/151216)`, `k=27 (760421/790371)`, `k=28 (6651629/6843789)`.

## 4. Yeni Matematiksel Bulgular ve Literatur Yontem Transferi

### Bulgu 4.1: Schroeder (Eylul 2026) + Cambie (`arXiv:2508.18270v2`) 8-Fiber Kova Eleme Transferi
Schroeder (21 Eylul 2026, Zenodo DOI `10.5281/zenodo.22874487`) aralarinda asal olmayan moduller cizgesinin `G(N)` bagli bilesenlerinin CRT uzerinden carpimsal ayrildigini ve agac-genisligi kucuk bilesenlerde dinamik programlama uygulanabildigini; Cambie (Agustos 2026, `arXiv:2508.18270v2`) ise kucuk asal fiber bolumlemesinin ortu yogunlugunu belirledigini gostermistir. `B_k = {3, 5, ..., 2k+1}` (`2k+1 <= 61`) icin `7 * 11 = 77 > 61` oldugundan `{3, 5}` disindaki tum tek asallar `q in {7, 11, 13, 17, 19}` yalniz `(mod 3, mod 5)` cekirdegine baglanan yildiz kovalaridir. Oteleme degismezligiyle `a_3 = a_5 = a_q = 0` sabitlendiginde, aktif `8` `(r_3, r_5)` fiberi uzerinde mod-135 -> mod-675 tam 5-kaldirma ve `5q`-kovalari sonrasi `8B -> 2B` `(U_1, U_2)` cebirsel daralma, hicbir carpimsal simetri varsaymadan `L_{30} = 18,472,920,064,106,597,929,865,025` uzayini `0.711` saniyede tam cozer.

### Bulgu 4.2: `q`-Bagimsiz Yaprak-Fiber Catallanma Teoremi ve `k = 19 -> k = 22` Faz Gecisi
Mod-3 acikta kalan cekirdek fiber kapasiteleri `u_1 >= u_2` uzerine iki yildiz yaprak bilesigi `3*p` ve `3*q` (`2 <= p <= q`) eklendiginde:
- Ayni mod-3 fiberde (`u_1`) hizali ortmeme: `uncovLeafCoaligned(p, q, u_1, u_2) = (p - 2)*(q - 2)*u_1 + (p - 1)*(q - 1)*u_2`.
- Zit mod-3 fiberlerde (`3*p -> u_1`, `3*q -> u_2`) ayrik ortmeme: `uncovLeafSplit(p, q, u_1, u_2) = (p - 2)*(q - 1)*u_1 + (p - 1)*(q - 2)*u_2`.
`konu4_arge/Erdos278CoveringCoi0Closure.lean` icinde **sifir `Classical.choice`** ile kanitlanan `leaf_bifurcation_q_independent_law` ozdesligi:
`uncovLeafSplit(p, q, u_1, u_2) + (p - 1)*u_2 = uncovLeafCoaligned(p, q, u_1, u_2) + (p - 2)*u_1`
ikinci asal `q`'nun esik kosulundan **tamamen sadelestigini** gosterir (`(p - 2)*u_1 > (p - 1)*u_2` ise HER `q` ayni fibere yigilir):
- `k = 19..21` (`{33, 39}`, cekirdek `(u_1, u_2) = (585, 545)`): `9*585 = 5,265 < 5,450 = 10*545` oldugundan `33` ve `39` **zit** mod-3 fiberlere ayrilir (`123,130 < 123,315`).
- `k = 22..24` (`45 = 9*5` girisiyle cekirdek `(585, 455)` olur): `9*585 = 5,265 > 4,550 = 10*455` esigi tersine doner ve `33` ile `39` **ayni** mod-3 fiberde hizalanir (`112,515 < 113,230`, `u_{22}/u_{21} = 112515/123130 = 22503/24626`).
- `k = 25` (`49 = 7^2` sonrasi cekirdek orani `(147, 115)` ve `51 = 3*17` girisi): `99*147 = 14,553 > 13,800 = 120*115` oldugundan `{33, 39, 51}` uclusunun tamami ayni mod-3 fiberde hizalanir (`439,095 < 439,848`, `u_{25}/u_{24} = 146365/151216`); buna karsin `k = 28` (`57 = 3*19`) adiminda birinci fiber agirligi `1485*u_1 < 1920*u_2` altina indiginden 4. yaprak `u_2` fiberine geri doner.

### Bulgu 4.3: Sifir-`Classical.choice` Pure-Init Lean 4.36.0 Modulu (`konu4_arge/Erdos278CoveringCoi0Closure.lean`)
Ureticinin `Erdos278CoveringMaxDensity.lean` dosyasindaki 3 teoremin tamami `omega`/`by_cases` nedeniyle `Classical.choice` tasiyordu. Yeni `konu4_arge/Erdos278CoveringCoi0Closure.lean` (`758` satir, `35,168` bayt, `sha256 = 19bdb261fb81b4877f2fac606cda132c3141210fe60624e72a620b94a5e29d32`) `lean_cekirdek` (`--trust=0` + `leanchecker rc=0` + `nanoda` `625` bildirim `0` hata) altinda **sifir `Classical.choice` ve sifir `sorryAx`** (`[]` veya `[propext]`) ile 12 teoremi kanitlar (`uncov_mod12_ge_two_for_234`, `four_avoid_mod5_among_five_lifts`, `phase_transition_k19_k22_k25_certificates`, `allAnchoredMod45Ge17_true` ve `mod45_optimal_orbit_counts` sonlu dallarda acikca `decide`, `exact_small_witnesses_rfl` ise `rfl` kullanir).

## 5. Resmi COI=0 Carbon Hakem Kararlari

1. **`OEIS-63828-C4EE61-1` (`u(2..12)`) -> `DUZELT` (Sayisal `%100` Dogrulandi; PG17 `ofset=1` vs `%O 2,2` ve `n >= 12` Sifir Kuyrugu Ustveri Onarimi Gerekli)**:
   - `11/11` terim `[1, 2, 2, 8, 4, 24, 24, 48, 36, 360, 0]` (`sha256 = abe58aa8390493ad65148266a8fa4116774157eaca4641277e894abcab211925`) 8 ortamda `%100` dogrulandi; yerel (`392,167` dizi) ve canli `oeis.org` aramasinda `0` eslesme.
   - Ancak PG17 kaydinda `ofset = 1` yazilmistir; oysa ilk terim `u(2) = 1` (`n = 2`) oldugundan gercek OEIS ofseti `%O 2,2` olmalidir. Ayrica `n >= 12` icin `u(n) = 0` sabitlendiginden dis OEIS gonderimi oncesi ya `n = 2..11` sonlu pozitif kesiti (`fini,full`, 10 terim) ya da `%O 2,2` ile acik sifir kuyrugu (`0, 0, 0, ...`) secilerek PG17 `ofset` alani `2` yapilmalidir.
2. **`OEIS-63828-C4EE61-2` (`u_odd(1..7)`, `k = 1..30` uzatildi) -> `ONAY` (Carbon COI=0)**:
   - PG17 `7/7` terim `[2, 8, 48, 120, 1200, 14400, 12240]` (`ofset = 1`, `sha256 = fc344f76fb0328c60dc79359ae87b43ff3fbde4d594d3244354d467ec0c40a87`) ve yeni `30/30` terimlik `u_odd(1..30)` uzatimi (`sha256 = d118ea2600651e1a531cd862a000e212518e157b0f076914b573d0d8ad8d1b25`, `oeis_erdos278_u_odd_k1_30_bfile.txt`) 8 ortamda `%100` dogrulandi; yerel ve canli `oeis.org` taramasinda `0` eslesme (`nonn`, `%O 1,1`). Uretici betiginde eksik olan otomatik `u_odd` hesabi `konu4_arge/coi0_carbon_erdos278_verify_20261218.py` ile kalici hale getirilmistir.

## 6. Dis Katki Hazirligi: `google-deepmind/formal-conjectures` Acik Issue #467 (`TASLAK_ONERI`)

Canli GitHub incelemesinde [google-deepmind/formal-conjectures Issue #467](https://github.com/google-deepmind/formal-conjectures/issues/467) (`Erdos Problem 278`, `0` bagli PR) acik oldugu ve `FormalConjecturesForMathlib/Data/Set/Density.lean` (`sha = 21a7fac96dba98da72cd493eb4f6e9f2bb520dbc`) icinde `Set.HasIntDensity` taniminin ana dala eklendigi dogrulanmistir. Asagidaki modul dis repo (`google-deepmind/formal-conjectures`) hedefi oldugundan kural geregi **`TASLAK_ONERI`** etiketiyle verilmistir (periyodik rasyonel cekirdegi `hub_sandbox_lean` dar-Mathlib ortaminda `exit_code = 0` ile tip-denetlenmistir):

```lean
-- TASLAK_ONERI: FormalConjectures/ErdosProblems/278.lean (google-deepmind/formal-conjectures Issue #467)
import FormalConjectures.Util.ProblemImports

namespace Erdos278

/-- Union of congruence classes `a m (mod m)` over a finite set `N` of moduli. -/
def coveredIntSet (N : Finset ℕ) (a : ℕ → ℤ) : Set ℤ :=
  ⋃ m ∈ N, {x : ℤ | x ≡ a m [ZMOD (m : ℤ)]}

/-- Exact periodic rational covered density modulo `L = N.lcm id`. -/
noncomputable def coveredPeriodicDensity (N : Finset ℕ) (a : ℕ → ℤ) : ℚ :=
  let L := N.lcm id
  if L = 0 then 0
  else
    ((Finset.range L).filter (fun x : ℕ => ∃ m ∈ N, (x : ℤ) ≡ a m [ZMOD (m : ℤ)])).card / (L : ℚ)

/-- Simpson (1986) achievable independent-sieve lower bound on maximum covered density. -/
@[category research solved, AMS 11]
theorem erdos_278.variants.simpson_max_lower_bound (N : Finset ℕ) (hN : ∀ m ∈ N, 0 < m) :
    ∃ (a : ℕ → ℤ) (d : ℝ),
      Set.HasIntDensity (coveredIntSet N a) d ∧
      1 - (∏ m ∈ N, (1 - (1 : ℝ) / (m : ℝ))) ≤ d := by
  sorry

/-- Erdos-Graham (1980) minimum covered density conjecture, proved by Simpson (1986):
    minimum covered density is achieved when all congruence classes share a common integer (`a = 0`). -/
@[category research solved, AMS 11]
theorem erdos_278.variants.min_density_common_point (N : Finset ℕ) (hN : ∀ m ∈ N, 0 < m)
    (a : ℕ → ℤ) (d d0 : ℝ)
    (hd : Set.HasIntDensity (coveredIntSet N a) d)
    (hd0 : Set.HasIntDensity (coveredIntSet N (fun _ => 0)) d0) :
    d0 ≤ d := by
  sorry

end Erdos278
```

## 7. Literatur Referanslari
- P. Erdos, R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*, Monographies de L'Enseignement Mathematique 28 (1980), s. 28; https://www.erdosproblems.com/278 .
- R. J. Simpson, *Exact coverings of the integers by arithmetic progressions*, Discrete Mathematics 59 (1986), 181-190.
- R. Hough, *Solution of the minimum modulus problem for covering systems*, Annals of Mathematics 181 (2015), 361-382.
- S. Cambie, *Proving it is impossible; on Erdos problem #278*, arXiv:2508.18270v2 (17 Agustos 2026), https://arxiv.org/abs/2508.18270 .
- M. Schroeder, *Erdos Problem 278: Formulas and Complexity of Maximum Covered Density*, Zenodo DOI `10.5281/zenodo.22874487` (21 Eylul 2026), https://michaelschroeder.ai/research/Erdos278/erdos-278-publication-v1.pdf .
