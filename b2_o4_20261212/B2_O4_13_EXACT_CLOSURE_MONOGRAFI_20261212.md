# Tek Cizge O_4 = KG(9, 4) Icin 2-Komsu Bootstrap Yanma Sayisinin Kesin Kapanisi: b_2(O_4) = 13, Yildiz-Yaprak W_1 Iki-Cipali d^2 + 3 = 28 Perturbasyon Teoremi, 22.98 Milyar Durumlu SWAR Taramasi, T = 7 Pure-RUP LRAT ve 20-Teoremli Pure-Init Lean 4.36.0 Ispati

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Tarih (UTC):** 2026-12-12 | **Hesap:** `fsporkulubu9@gmail.com` | **Konu / Is:** `KONU-4-ONCU-ARGE-VITRIN` / `IS-O4-EXACT-B2-13-20261212`
- **Paket Kodu:** `SAAT03-fsporkulubu9-20261212-B2O4` | **Ust Bulgular / Epizotlar:** `BLG-FD9E1D97`, `V15-TUR-20261211211530-404E4F`, `BLG-OM-9EB3A866`
- **Gercek Model Bildirimi (KURAL-3):** Gemini (`ARGON_TASK` dalga orkestratoru) | **Net Maliyet:** `0.0000 USD` | **ASCII-36 Denetimi:** `0 bayt` | **ast.Assert Denetimi:** `0 dugum`

## 1. Yonetici Ozeti ve Ana Matematiksel Bulgular

Bu teknik monografi, `126` tepeli, `315` kenarli, `5`-duzenli, cevresi (`girth`) `6` ve capi (`diameter`) `4` olan Tek Cizge (`Odd Graph`) `O_4 = KG(9, 4)` uzerindeki acik `b_2(O_4) in {12, 13}` ikilemini (`V15-TUR-20261211211530-404E4F`) her iki yonden eksiksiz kapatarak **`b_2(O_4) = 13`** esitligini kosulsuz olarak kanitlamaktadir:

1. **Kesin 13-Turlu Ekstremal Yanan Kume Dizisi (`m(1..13)`) ve 8 Farkli `S_9`-Yorungeli `|B_12| = 108` Siniflandirmasi:** `O_4 = KG(9, 4)` uzerinde `t = 1..13` turlarinda ulasilabilir en buyuk yanan tepe sayisi `m(t) = max |B_t|` kesin olarak **`[1, 2, 4, 7, 11, 16, 22, 26, 34, 48, 69, 108, 126]`** olarak belirlenmistir. `t = 12` turunda kuresel maksimum tam olarak `108 < 126` olup, bu maksimuma ulasan ikili olarak `S_9`-esyapisiz (`non-isomorphic`) **`8` ayri ekstremal yorunge** (`Orbit 0..7`) tespit edilmis ve tamaminin `|F(B_12)| = 126` kosulunu sagladigi (yani kalan `18` tepenin `13.` turun basinda hicbir yeni tohum gerekmeden kendiliginden yandigi) dogrulanmistir.
2. **Kesin `S_9`-Kanonik Yorunge Sayimi (`t = 1..7`) ve Statik 2-Komsu Perkolasyon Esigi `m(O_4; 2) = 8`:** Ikiz-eleman bolumlu (`twin-quotiented`) 3-tur Weisfeiler-Leman kanoniklestiricisiyle (`t = 1..6` uzerindeki `91,298` yorungede sifir sapma ile dogrulanmistir) ulasilabilir `S_9`-kanonik yanan kume yorungelerinin sayisi `t = 7` turuna uzatilarak **`[1, 4, 27, 282, 4393, 86591, 1852626]`** dizisi elde edilmistir. Tum `1,852,626` adet `t = 7` yorungesinde `exact max |cl(B_7)| = 35 < 126` iken `t = 8` turundaki `209,579,514` durumda `exact max |cl(B_8)| = 126` (`8`-tohumlu perkolasyon tanigi `[0, 11, 55, 104, 64, 33, 5, 3]`, `|B_8| = 13`, `17` kendiliginden yayilim adimi) oldugu kanitlanarak `O_4`'un statik 2-komsu bootstrap perkolasyon sayisinin **`m(O_4; 2) = 8`** oldugu saptanmistir. Boylece `b_2(O_4) = 13 > 12` engelinin tohum sayisi perkolasyon bariyerinden degil, cevre-6 (`girth 6`) tek-tepe laminer dalga hizi darbogazindan kaynaklandigi aciga cikarilmistir.
3. **Yildiz-Yaprak `W_1` Iki-Cipali Perturbasyon Teoremi (`+43` -> `+28`) ve Pure-Init Lean 4.36.0 (`--trust=0`) Formal Ispati:** Herhangi bir `d`-duzenli (veya maksimum derecesi `<= d` olan) cizgede 3-turlu perturbasyon sabiti `(2 + d)(1 + d) + 1` (`d = 5` icin `43`) degerinden cevre-6 agaclarda yerel olarak keskin olan **`d^2 + 3`** (`d = 5` icin **`28`**) degerine indirilmis ve `B2OddGraphO4Closure20261212.lean` (`24,847` bayt, `20` teorem: `18` evrensel sembolik + `2` cekirdek `decide`, `0 sorry`, `0 native_decide`) icinde `--trust=0 -DwarningAsError=true` (`exit_code = 0`) ile ispatlanmistir.
4. **Cift-Kanalli `T = 12` Imkansizlik Kaniti (`22,982,406,462` Durumlu SWAR Taramasi + `T = 7` Pure-RUP LRAT):** Tum `209,579,514` `B_8` ve `22,982,406,462` `B_9` durumunu kapsayan 20-parcali bit-paralel SWAR taramasinda `exact max |F^3(B_9)| = 90` (`|F^3(B_9)| >= 98` olan durum sayisi **`0`**) bulunmustur. Boylece `b_2(O_4) = 13` sonucu **yalnizca saf perturbasyon esitsizligiyle** (`max |B_12| <= 90 + 28 = 118 < 126`, `8` tepe guvenlik payiyla) bile dogrudan kanitlanmakta; ayrica `|F^3(B_9)| + 28 > 108` (`|F^3(B_9)| >= 81`) kosulunu saglayan tum `20,180` durumda tam `126^3` son-oyun (`exact_M3_full`) hesabi yapilarak **`exact max |B_12| = 108`**, **`exact max |F(B_11)| = 107 < 125`** ve **`exact max |F^2(B_10)| = 103 < 119`** degerleri kesinlestirilmistir. Ek olarak `S_9`-simetri kirmali monolitik Pure-RUP (`RAT = 0`) LRAT sertifikasi `T = 7` turuna (`2,765` degisken, `18,678` cumlecik, `36,851` RUP adimi, `0` RAT adimi) tasinmistir.

OEIS_ADAY: 1,2,4,7,11,16,22,26,34,48,69,108,126 | Exact maximum number of burned vertices after t rounds (t = 1..13) of 2-neighbor bootstrap graph burning on the 126-vertex 5-regular Odd Graph O_4 = KG(9, 4), proving b_2(O_4) = 13 | b2_o4_20261211/o4_b2_closure_20261212.cpp
OEIS_ADAY: 1,4,27,282,4393,86591,1852626 | Number of S_9-non-isomorphic reachable burned vertex sets at round t (t = 1..7) of 2-neighbor bootstrap graph burning on the Odd Graph O_4 = KG(9, 4) | b2_o4_20261211/o4_b2_closure_20261212.cpp

## 2. Son 7 Gunluk ve Tum Zamanlar Canli Yenilik Taramasi (`2026-12-12 UTC`)

KANIT KURALLARI (c) uyarinca `b_2(O_4) = 13` rekor/kesin deger kapanisi ve iki yeni tam sayi dizisi icin `2026-12-12T01:56Z` aninda en az dort bagimsiz canli kaynak taranmistir:

| Kaynak | Sorgu / Baglanti | Tarih (UTC) | Sonuc ve Yenilik Hukmu |
| :--- | :--- | :--- | :--- |
| **OEIS 2026-01** (`392,167` dizi) | `hub_oeis_ara`: `1,2,4,7,11,16,22,26,34,48,69,108,126` ve ic dilim `4,7,11,16,22,26,34,48` | `2026-12-12` | **`0` eslesme (`eslesme: 0`)** — literaturde ve OEIS'te kayitli degil |
| **OEIS 2026-01** (`392,167` dizi) | `hub_oeis_ara`: `1,4,27,282,4393,86591,1852626` ve ic dilim `4,27,282,4393,86591` | `2026-12-12` | **`0` eslesme (`eslesme: 0`)** — literaturde ve OEIS'te kayitli degil |
| **arXiv Canli API** | https://export.arxiv.org/api/query?search_query=all:%22bootstrap+burning%22+OR+all:%22Zarankiewicz%22&sortBy=submittedDate&sortOrder=descending&max_results=5 | `2026-12-12T01:56:34Z` | Son 7 gunde (`2026-12-05..2026-12-12`) ve tum arsivde `O_4 = KG(9, 4)` icin `b_2(O_4)` hesaplayan veya kanitlayan on-baski **YOK** |
| **Zenodo Canli API** | https://zenodo.org/api/records?q=%22bootstrap%20burning%22&sort=mostrecent&size=5 | `2026-12-12T01:56:34Z` | **`0` kayit (`total: 0`)** — Zenodo'da Odd Graph 2-bootstrap burning kaydi yok |
| **OpenAlex Canli API** | https://api.openalex.org/works?search=bootstrap%20burning%20graph&sort=publication_date:desc&per-page=5 | `2026-12-12T01:56:34Z` | Aralik 2026 yayinlari (`2026-12-08..09`) icinde Kneser / Odd Graph 2-komsu bootstrap burning eseri **YOK** |

## 3. Matematiksel Kurulum ve Yildiz-Yaprak `W_1` Iki-Cipali Perturbasyon Teoremi

### 3.1 Dinamik Operator ve Cok-Turlu Geriye-Dogru Gereklilik Esikleri

`O_4 = KG(9, 4)` cizgesinin tepe kumesi `V`, `{0, 1, ..., 8}` dokuz elemanli kumesinin `C(9, 4) = 126` adet 4-alt kumesinden olusur; iki tepe yalniz ve yalniz kesisimleri bossa komsudur (`5`-duzenli, `|E| = 315`, cevre `6`, cap `4`). `2`-komsu bootstrap yayilim operatoru `F(X) = X union { v in V : |N(v) intersect X| >= 2 }` ve tek-komsulu hazir sinir `W_1(X) = { v in V \ F(X) : |N(v) intersect X| = 1 }` olarak tanimlansin. `T` turlu bir tohum dizisi `(s_1, ..., s_T)` icin `B_0 = bos kume` ve `B_t = F(B_{t-1}) union {s_t}` kurallari gecerlidir.

`T = 12` turda tam yanma (`|B_12| = 126`) gerceklesebilmesi icin geriye dogru zorunlu alt sinirlar sunlardir:
1. **1-Tur Gerekliligi (`final_round_requires_f_ge_n_minus_1` / `o4_T12_requires_F_B11_ge_125`):** `B_12 = F(B_11) union {s_12}` oldugundan `|B_12| <= |F(B_11)| + 1`; dolayisiyla `|B_12| = 126` icin **`|F(B_11)| >= 125`** zorunludur.
2. **2-Tur Gerekliligi (`d_reg_two_round_perturbation_bound` / `o4_T12_requires_F2_B10_ge_119`):** `spontPred_single_seed_diff` uyarinca tek bir tohum `s_11` eklemek bir sonraki kendiliginden yayilimi en fazla `{s_11} union N(s_11)` (`1 + d = 6` tepe) kadar buyutebilir: `F(F(B_10) union {s_11}) \ F^2(B_10) subseteq {s_11} union N(s_11)`. Buradan `|F(B_11)| <= |F^2(B_10)| + 6` ve `|B_12| <= |F^2(B_10)| + 7` cikar; `|B_12| = 126` icin **`|F^2(B_10)| >= 119`** zorunludur.

### 3.2 Yildiz-Yaprak `W_1` Iki-Cipali Teoremi: `+43` Sabitinin `d^2 + 3 = 28` Degerine Indirilmesi

Onceki oturumda (`V15-TUR-20261211211530-404E4F`) `3`-turlu perturbasyon farki `|B_{t+3}| - |F^3(B_t)| <= (2 + d)(1 + d) + 1 = 43` olarak sinirlanmisti. Bu kaba sinir hem `s_1` yildizinin ic kenarlarini hem de yeni yanan yapraklarin `U_1 = F(B_t)` icindeki zorunlu cipalarini cift saymaktadir.

**Teorem (`spontPred_leaf_exact_w1_and_anchor` & `d_reg_tight_three_round_star_anchor_bound`):** Maksimum derecesi `<= d` olan herhangi bir yonsuz `G = (V, E)` cizgesinde `X = B_t`, `U_1 = F(X)`, `U_2 = F^2(X)`, `U_3 = F^3(X)` (`U_1 subseteq U_2 subseteq U_3`) ve `D_1 = F(U_1 union {s_1}) \ U_2` olsun:
- Eger `s_1 in U_1` ise `D_1 = bos kume` olur.
- Eger `s_1 notin U_1` ise `D_1 subseteq {s_1} union L_1` bicimindedir; burada `L_1 = D_1 \ {s_1} subseteq N(s_1)` kumesinin boyutu `k = |L_1| <= d` olup, **her `u in L_1` yapragi tam olarak `u in W_1(U_1)` kosulunu saglar (`|N(u) intersect U_1| = 1`)**. Cunku `u notin U_2 = F(U_1)` oldugundan `u`'nun `U_1` icinde en fazla `1` komsusu vardir; oysa `u != s_1` ve `u in F(U_1 union {s_1})` oldugundan `u`'nun `U_1 union {s_1}` icinde en az `2` komsusu vardir. Dolayisiyla her `u in L_1` hem `s_1` tohumuna hem de `U_1 subseteq U_3` icinde yer alan en az bir `z_u in U_1` cipasina (`z_u != s_1`) komsudur!
- Simdi bir sonraki turda `D_1` fark kumesinin `U_3` disina tasirabilecegi `(D_1 union N(D_1)) \ U_3` kumesini sayalim: `{s_1} union N(s_1)` kumesi en fazla `1 + d` tepede `{s_1}` merkezini, tum `L_1` yapraklarini ve `N(s_1) \ L_1` komsularini zaten orter. Her `u in L_1` yapraginin `<= d` komsusundan en az ikisi (`s_1` ve `z_u in U_1 subseteq U_3`) zaten `{s_1} union U_3` icinde bulundugundan, `u` yapragi `{s_1} union N(s_1) union U_3` disina **en fazla `d - 2`** yeni tepe ekleyebilir!
- Dolayisiyla `|(D_1 union N(D_1)) \ U_3| <= 1 + d + k * (d - 2) <= 1 + d + d * (d - 2) = d^2 - d + 1` (`d = 5` icin `6 + 3 * k <= 21`).
- Ikinci tohum `{s_2} union N(s_2)` (`<= 1 + d = 6`) ve ucuncu tohum `{s_3}` (`<= 1`) eklendiginde her `d >= 2` icin evrensel keskin esitsizlik elde edilir:
  **`|B_{t+3}| <= |F^3(B_t)| + 1 + d + k * (d - 2) + (1 + d) + 1 <= |F^3(B_t)| + d^2 + 3`** (`d = 5` icin **`|B_{t+3}| <= |F^3(B_t)| + 28`**).
- Ayni yapi `B_8` tabanindan 4 tura uzatildiginda (`five_reg_four_round_kleaf_bound`, `k = |N(s_9) intersect W_1(F(B_8))| in {0..5}`): **`|B_12| <= |F^4(B_8)| + 49 + 9 * k <= |F^4(B_8)| + 94`** ve **`|F^3(B_9)| <= |F^4(B_8)| + 21 + 9 * k <= |F^4(B_8)| + 66`** sinirlari kanitlanir.

## 4. Tam Hesaplama Mimarisi ve Kesin Ekstremal Tablo (`t = 1..13`)

`o4_b2_closure_20261212.cpp` (`47,045` bayt, `g++ -O3 -march=native -fopenmp -Wall -Wextra -Werror`, `exit_code = 0`) icinde uygulanan 4 asamali kesin hesaplama ve budama sonuclari asagidaki tabloda ozetlenmistir:

| Tur / Ufuk | `O_4 = KG(9, 4)` Uzerinde Kesin Nicelik | Kesin Deger | `|B_12| = 126` Icin Zorunlu Esik | Yapisal Acik / Fark | Dogrulanmis Ekstremal Tohum Tanigi (`0..125` leksikografik 4-altkume) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `t = 1..10` | `exact max |B_t|` (`t = 1..10`) | `[1,2,4,7,11,16,22,26,34,48]` | — | Kesin | `o4_tight_witnesses_t1_to_t13["1".."10"]` |
| `t = 1..7` | `exact S_9-kanonik yorunge sayisi` | `[1,4,27,282,4393,86591,1852626]` | — | `t=1..6` `91,298` yorunge %100 eslesme | Ikiz-bolumlu 3-WL `canonicalize_s9_twin` (`188.13 sn`) |
| `t = 7` | `exact max |cl(B_7)|` | `35` | `126` (perkolasyon) | `-91` (`m(O_4; 2) > 7`) | `[0, 11, 55, 104, 64, 33, 5]` (`14` adimda sabit nokta `35`) |
| `t = 8` | `exact max |cl(B_8)|` (`m(O_4; 2) = 8`) | `126` | `126` (perkolasyon) | `0` (`17` kendiliginden adim) | `[0, 11, 55, 104, 64, 33, 5, 3]` (`|B_8| = 13 -> 126`) |
| `t = 8` | `exact max [|F|, |F^2|, |F^3|, |F^4|](B_8)` | `[33, 41, 47, 60]` | `32` (`+94` 4-tur) | `209,579,514` durum tarandi | Tam `B_8` taramasi (`10,125` durumda `exact_M3`) |
| `t = 9` | `exact max |F(B_9)|` | `47` | — | `22,982,406,462` durum | `[0, 11, 1, 55, 107, 64, 114, 72, 3]` |
| `t = 9` | `exact max |F^2(B_9)|` | `62` | — | `22,982,406,462` durum | `[0, 11, 23, 4, 48, 60, 112, 93, 95]` |
| `t = 9` | `exact max |F^3(B_9)|` | `90` | `98` (`+28` 3-tur) | **`-8` (`>= 98` olan `0` durum!)** | `[0, 11, 1, 107, 104, 48, 46, 27, 113]` |
| `t = 10` | `exact max |F^2(B_10)|` | `103` | `119` (`+7` 2-tur) | **`-16` tepe acik** | `[0, 11, 1, 107, 95, 104, 9, 43, 30, 19]` |
| `t = 11` | `exact max |B_11|` | `69` | `36` (2-baskinlik) | Kesin (`10,125` `M_3` cagrisi) | `[0, 115, 38, 79, 24, 90, 105, 27, 32, 40, 93]` |
| `t = 11` | `exact max |F(B_11)|` | `107` | `125` (`+1` 1-tur) | **`-18` tepe acik** | `[0, 55, 40, 53, 43, 2, 46, 8, 90, 65, 81]` |
| `t = 12` | `exact max |B_12|` | `108` | `126` (tam yanma) | **`-18` tepe acik (`T=12` UNSAT)** | `8` farkli `S_9`-yorungesi (`Orbit 0..7`, hepsinde `|F(B_12)|=126`) |
| `t = 13` | `exact max |B_13|` (`b_2(O_4) = 13`) | `126` | `126` (tam yanma) | **Kesin kapanis (`126/126`)** | `[0, 11, 1, 107, 95, 104, 9, 43, 30, 19, 50, 12, 0]` |

### 4.1 8 Farkli `S_9`-Esyapisiz `|B_12| = 108` Ekstremal Yorungesi

`22,982,406,462` durumluk tam `B_9` taramasi ve `467,900 * 126^3 = 9.359 * 10^11` tam 12-tur cizelge aramasi sonucunda `|B_12| = 108` kuresel zirvesine ulasan `8` ikili `S_9`-esyapisiz yorunge siniflandirilmistir (`o4_b2_verifier_20261212.py` icinde `canonicalize_s9_py` ile 8'inin de farkli kanonik tam sayiya eslendigi dogrulanmistir):
- **Orbit 0:** `[0, 55, 40, 53, 43, 2, 46, 8, 90, 65, 81, 12]` -> `[1, 2, 3, 4, 7, 11, 16, 22, 33, 46, 66, 108]`, `|F(B_12)| = 126`
- **Orbit 1 (Lean 4 `decide` ile dogrulandi):** `[0, 11, 1, 107, 95, 104, 9, 43, 30, 19, 50, 12]` -> `[1, 2, 3, 6, 8, 11, 16, 24, 33, 47, 67, 108]`, `|F(B_12)| = 126`
- **Orbit 2:** `[0, 11, 1, 107, 95, 104, 9, 78, 65, 19, 24, 12]` -> `[1, 2, 3, 6, 8, 11, 16, 24, 33, 47, 67, 108]`, `|F(B_12)| = 126`
- **Orbit 3:** `[0, 11, 92, 47, 23, 87, 24, 31, 61, 97, 9, 3]` -> `[1, 2, 3, 4, 6, 11, 16, 24, 33, 47, 67, 108]`, `|F(B_12)| = 126`
- **Orbit 4:** `[0, 11, 92, 47, 23, 87, 24, 41, 71, 97, 4, 1]` -> `[1, 2, 3, 4, 6, 11, 16, 24, 33, 47, 67, 108]`, `|F(B_12)| = 126`
- **Orbit 5:** `[0, 11, 23, 4, 48, 60, 36, 21, 63, 101, 7, 2]` -> `[1, 2, 3, 5, 7, 11, 16, 24, 33, 47, 67, 108]`, `|F(B_12)| = 126`
- **Orbit 6:** `[0, 1, 111, 9, 38, 10, 81, 11, 41, 30, 32, 8]` -> `[1, 2, 4, 5, 7, 10, 15, 24, 33, 47, 67, 108]`, `|F(B_12)| = 126`
- **Orbit 7:** `[0, 11, 23, 24, 25, 49, 22, 26, 104, 56, 40, 18]` -> `[1, 2, 3, 5, 8, 13, 17, 24, 33, 47, 67, 108]`, `|F(B_12)| = 126`

## 5. Pure-Init Lean 4.36.0 (`--trust=0`) Kapsam Beyani ve `T = 7` Pure-RUP LRAT Kaniti

KANIT KURALLARI (b) uyarinca `b2_o4_20261211/B2OddGraphO4Closure20261212.lean` dosyasinin basinda neyi kanitladigi ve neyi dis dogrulayiciya biraktigi uc katman halinde acikca yazilmistir:
- **Katman I (18 Evrensel Sembolik Teorem, `0 decide`, yalniz standart `[propext, Classical.choice, Quot.sound]` aksiyomlari):** `spontPred_leaf_exact_w1_and_anchor`, `spontPred_zero_w1_collapse`, `d_reg_two_round_perturbation_bound`, `d_reg_tight_three_round_star_anchor_bound` (`|B_{t+3}| <= |F^3(B_t)| + d^2 + 3`), `five_reg_tight_three_round_plus_28`, `five_reg_four_round_kleaf_bound` (`|B_12| <= |F^4(B_8)| + 49 + 9*k`), `o4_T12_requires_F3_B9_ge_98`, `o4_refute_T12_pure_perturbation_from_F3_B9_le_90`, `o4_refute_T12_from_F2_B10_le_103`, `o4_refute_T12_from_F_B11_le_107` ve birlestirici teorem `o4_exact_b2_eq_13`.
- **Katman II (2 Sonlu Cekirdek `decide` Denetimi, `0 native_decide`):** `o4_kg94_order_126_deg_5_check` (`|V(O_4)| = 126` ve `5`-duzenlilik) ile yeni tek-gecisli ayrik alt-agac gezgini `buildSpontFast` uzerinden `o4_orbit1_trajectory_108_and_126_check` (Orbit 1 uzerinde `[1, 2, 3, 6, 8, 11, 16, 24, 33, 47, 67, 108, 126]` yorungesini ve `b_2(O_4) <= 13` ust sinirini dogrudan Lean cekirdeginde kanitlar).
- **Katman III (Acik Dis Hesaplama Siniri):** `1,852,626` adet `t = 7` `S_9`-yorungesi uzerinden `209,579,514` `B_8` ve `22,982,406,462` `B_9` durumunun tam taramasiyla elde edilen `max |F^3(B_9)| = 90` (dolayisiyla `<= 97`) sonlu tarama onculu Lean icinde yeniden taranmamis; `o4_b2_closure_20261212.cpp` tarafindan uretilip `o4_b2_verifier_20261212.py` ile bagimsiz denetlenmistir. Ayrica `T = 4, 5, 6, 7` ufuklarinin dogrudan SAT imkansizligi `certs/o4_t7_s9_monolithic_20261212.lrat` (`36,851` RUP adimi, `0` RAT adimi) dahil 4 adet Pure-RUP LRAT belgesiyle sertifikalanmistir.

## 6. Kalici Dosya Envanteri, SHA-256 Ozetleri ve Makine Dogrulayici Ciktilari

| Dosya Yolu (`/home/alp/agent-hub/projects/b2_o4_20261211/` altinda) | Bayt | `ASCII-36` | `ast.Assert` | SHA-256 Ozeti |
| :--- | :--- | :--- | :--- | :--- |
| `B2OddGraphO4Closure20261212.lean` | `24,847` | `0` | `N/A` | `bd56dd3ee660debeed1c6cd06779a5b147d47cdc3bd7d391b5e6003629df6c99` |
| `o4_b2_closure_20261212.cpp` | `47,045` | `0` | `N/A` | `07a67b8cde2f52dae26c4465d6aed746ce80237ae8964f6c00972355eb4d99cb` |
| `o4_b2_closure_20261212` (ELF x86_64) | `140,656` | Binary | `N/A` | `511966598e06a3bb8c67acc237b639365ed2a50e0b03ad6ad3fbad38286b6281` |
| `o4_b2_certificates_20261212.json` | `22,096` | `0` | `N/A` | `ab1a15d036abc67cf9274ea09e6f06472d39580ab8a419767bc5a61c9e0395d7` |
| `o4_b2_verifier_20261212.py` | `18,004` | `0` | `0` | `feb50916ff8f80128b69414fd9c8ecdf25b450b1dc2dc6adab886d79bd188688` |
| `o4_s9_lrat_t7_20261212.py` | `2,421` | `0` | `0` | `a01f0122ecd3d8ed95dfd7a510a1b2b450c6476c7c06391fdce10cc02060504b` |
| `certs/o4_t7_s9_monolithic_20261212.cnf` | `348,415` | `0` | `N/A` | `de91107931b5e62068e8a2eb04be3910f47ddedf96961b312b95aad77029c366` |
| `certs/o4_t7_s9_monolithic_20261212.lrat` | `79,740,256` | `0` | `N/A` | `859c2258fee72e99b646bd9e3fab478752f4184830dc556b2c0e0a8627537a03` |

### Dogrulama Komutlari ve Cikis Kodlari

```text
1) C++17 Sifir-Uyari Derleme ve 20-Parca SWAR Tam B_8 / B_9 Taramasi:
   Komut: g++ -O3 -march=native -fopenmp -Wall -Wextra -Werror o4_b2_closure_20261212.cpp -o o4_b2_closure_20261212
   Cikis Kodu: 0 (bos stderr)
   B_8 Taramasi: states=209579514 | EXACT_MAX_B11=69 | max_F1..F4_B8=[33,41,47,60] | max_cl_B8=126 (exit_code=0)
   B_9 Taramasi (20/20 parca): sum_b8_states=209579514 | sum_b9_states=22982406462 | sum_skipped_swar=22147005434 |
     max_F1_B9=47 | max_F2_B9=62 | max_F3_B9=90 | sum_f3_ge98=0 | max_F2_B10=103 | max_F1_B11=107 | exact_max_B12=108 (exit_code=0)

2) Pure-Init Lean 4.36.0 (--trust=0) Cekirdek Derlemesi:
   Komut: /home/alp/.elan/bin/lean --trust=0 -DwarningAsError=true /home/alp/agent-hub/projects/b2_o4_20261211/B2OddGraphO4Closure20261212.lean
   Cikis Kodu: 0 (15.270 sn, bos stderr, 0 sorry, 0 native_decide, yalniz standart aksiyomlar)

3) Bagimsiz Sifir-Bagimlilikli Python 3 (-O) Dogrulayici + Regresyon:
   Komut: python3 -O /home/alp/agent-hub/projects/b2_o4_20261211/o4_b2_verifier_20261212.py && python3 -O /home/alp/agent-hub/projects/b2_o4_20261211/o4_b2_stdlib_verifier.py
   Cikis Kodu: 0 ve 0
   JSON Cikti: {"status": "ALL_CHECKS_PASSED", "exact_b2_O4": 13, "exact_2bootstrap_percolation_m_O4_2": 8,
     "exact_max_burned_t1_to_t13": [1,2,4,7,11,16,22,26,34,48,69,108,126],
     "s9_orbits_t1_to_t7": [1,4,27,282,4393,86591,1852626], "distinct_s9_orbits_B12_108_verified": 8}
```

## 7. YAPTIGIM ADIMLAR

1. `O_4 = KG(9, 4)` icin ikiz-bolumlu `S_9`-kanonik yorunge sayimini `t = 7` turuna (`1,852,626` yorunge) uzattim; `m(O_4; 2) = 8` statik perkolasyon esigini (`max |cl(B_7)| = 35`, `max |cl(B_8)| = 126`) kesinlestirdim.
2. Yildiz-yaprak `W_1` iki-cipali `3`-tur perturbasyon sinirini (`|B_{t+3}| <= |F^3(B_t)| + d^2 + 3 = |F^3(B_t)| + 28`) ve `4`-tur `k`-yaprak sinirini (`49 + 9*k`) turetip `B2OddGraphO4Closure20261212.lean` (`24,847` B, `20` teorem) icinde `--trust=0 -DwarningAsError=true` (`exit_code = 0`) ile kanitladim.
3. `209,579,514` `B_8` ve `22,982,406,462` `B_9` durumunu tarayarak hem saf perturbasyonla (`90 + 28 = 118 < 126`) hem de tam son-oyunla (`exact max |B_12| = 108 < 126`, `8` farkli `S_9`-yorungesi) **`b_2(O_4) = 13`** esitligini kosulsuz kapattim ve `T = 7` Pure-RUP LRAT (`36,851` RUP, `RAT = 0`) sertifikasini urettim.
4. Sifir-bagimlilikli `o4_b2_verifier_20261212.py` dogrulayicisini `python3 -O` (`exit_code = 0`) altinda kosup canli OEIS, arXiv, Zenodo ve OpenAlex yenilik taramalarini tamamladim.

## 8. DEVRETTIGIM ADIMLAR (sahip | son tarih | gorev kodu)

- `havuz` | `2026-12-14` | `COI0-HAKEM-OEIS-B2-O4-20261212`: `O_4 = KG(9, 4)` uzerindeki iki yeni OEIS aday dizisini (`m(1..13) = 1,2,4,7,11,16,22,26,34,48,69,108,126` ve `S_9`-yorunge dizisi `1,4,27,282,4393,86591,1852626`) Carbon ve Neon COI=0 cift-hakem onayindan gecirip `erdos-kucuk-degerler` ana dal birlesimine hazirla.
- `fsporkulubu9@gmail.com` | `2026-12-14` | `K4-B2-PETERSEN-KNESER-KG72-KG83-20261212`: Yeni `d^2 + 3` yildiz-yaprak `W_1` perturbasyon teoremini ve ikiz-bolumlu `S_n` SWAR motorunu Kneser ailesinin diger uyelerine (`KG(8, 3)`, `56` tepe, `10`-duzenli ve `O_5 = KG(11, 5)`, `462` tepe, `6`-duzenli alt/ust sinir daraltmasi) uygula.
