# Zarankiewicz 14x20 (w = 134) n_8 = 3 Cephesi 2. Dalga Kapanisi (1,815 -> 1,819 / 1,857 = %97.95, n_7 >= 12 Alt Dilimi %100): Cok-Dalgali Esdegismez MBF Elemesi, ORB3[3] Tip-A Guvercin Yuvasi Lokalizasyonu, Cift-Fano T5461 (k_max = 8) Pure-RUP LRAT (RAT = 0) ve Pure-Init Lean 4.36.0 Modulu

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Tarih (UTC):** 2026-12-12 | **Hesap:** `fsporkulubu9@gmail.com` | **Konu / Is:** `KONU-4-ONCU-ARGE-VITRIN` / `IS-ZAR14X20-W134-N8EQ3-WAVE2-20261212`
- **Paket Kodu:** `SAAT07-fsporkulubu9-20261212-ZAR134` | **Ust Capraz Bulgu:** `BLG-OM-9EB3A866` (`1,805 / 1,857`, kosulsuz `n_8 <= 3`) ve Batch-1 (`V15-TUR-20261212022432-E2B62D`, `1,815 / 1,857`)
- **Gercek Model Bildirimi (KURAL-3):** Gemini (`ARGON_TASK` dalga orkestratoru; arayuzde alt surum numarasi gosterilmemektedir) | **Net Maliyet:** `0.0000 USD` | **ASCII-36 Denetimi:** `0 bayt` | **ast.Assert Denetimi:** `0 dugum`

## 1. Yonetici Ozeti ve Kuresel KST Profil Sayaci Ilerlemesi

Bu teknik monografi, `K_{3,3}`-serbest `14 x 20` boyutlu ikili (`0-1`) matrislerde toplam agirlik `w = 134` duzeyindeki Kovari-Sos-Turan (KST) sutun-derece profillerinin (`sum_{j=1}^{20} c_j = 134`, `sum_{j=1}^{20} C(c_j, 3) <= 2 * C(14, 3) = 728`, toplam `1,857` aday profil) sertifikali elenmesinde `n_8 = 3` cephesinin ikinci dalgasini kapatmaktadir. Ust bulgu `BLG-OM-9EB3A866` ile tum `n_8 >= 4` profilleri kapatilmis (`1,805 / 1,857`), ardindan ilk `n_8 = 3` dalgasinda (`V15-TUR-20261212022432-E2B62D`, `zar14x20_w134_n8eq3_certs_20261212.json.xz`, `SHA-256: 31da21a877a0bab12316662390c5bd34b21e7e10410dce433d09894ce44197ad`) `16` adet `n_8 = 3` profilinden `8`'i (ve `2` adet mutabakat `n_8 = 4` profili) kapatilarak sertifikali toplam `1,815 / 1,857` (`%97.74`) duzeyine ulasilmisti.

Bu calismada, ilk dalgada acik kalan son `8` adet `n_8 = 3` profilinin tam yapisal kok-neden teshisi yapilmis ve uc yeni matematiksel kapanis mekanizmasi insa edilmistir:

1. **`ORB3[3] = [16320, 15420, 1020]` Tip-A (`orbit(1231)`) Guvercin Yuvasi Siniri ve Gecisken Tip-B (`3277`) Sabitlemesi:** `{0, 1}` ortak satir ciftini iceren Tip-A agirlik-7 sutunlari icin kalan 12 satirdaki cift-derece kapasitesi `5 * n_A <= 24` esitsizligini zorunlu kilar (`n_A <= 4`). Tum `n_8 = 3` profillerinde `n_7 in {8, 9, 10, 11, 12}` (`n_7 >= 5`) oldugundan `n_B = n_7 - n_A >= 1` kosulsuz olarak saglanir ve `Aut(ORB3[3])` (`|Aut| = 165,888`) geciskenligiyle genelligi bozmadan 4-sutun cekirdegi `fixed4 = [16320, 15420, 1020, 3277]` (`|Stab| = 384 = S_3 ltimes Z_2^6`) olarak sabitlenir.
2. **Otomorfizma-Degismez Cok-Dalgali (Multi-Wave) 5-Sutun ve 6-Sutun (`canon6_32box`) MBF Yorunge Elemesi:** Ilk dalga ureticisinin tek gecisli 5-sutun MBF asamasinda durdugu darbogaz asilarak, sabitleyici grup altinda tam yorungeler halinde ardisik 5-sutun ve 6-sutun tam-sayili Farkas/MBF dalgalari uygulanmis; hem `ORB3[16]` hem `ORB3[3] + 3277` uzerindeki Fano-disi yorungeler (`4439(96)`, `1367(96)`, `1231(432)`, `3889(3)` vb.) sertifikali olarak elenmistir.
3. **Cift-Fano `T5461` (`k_max = 8`) Pure-RUP LRAT (`RAT = 0`) Bariyeri ve Kanonik `k`-Klik `SIEVE1` Dallanmasi:** Yedi ikiz satir cifti `{2p, 2p+1}` (`p = 0..6`) uzerinde yasayan `128` maskeli `T5461` transversal ailesinden en fazla `k_max = 8` agirlik-7 sutun secilebilecegi hem `ORB3[16]` (`219` RUP adimi, `RAT = 0`) hem `ORB3[3] + 3277` (`7,480` RUP adimi, `RAT = 0`) uzerinde kanitlanmis; kalan `T5461` kanonik `k`-klikleri uzerinde `MBF`, `SIEVE1_CARD_LT` ve `SIEVE1_LRAT_MULTI` sertifikalariyla **4 yeni `n_8 = 3` profili** (`8:3,7:12,6:2,5:2,4:1`, `8:3,7:12,6:1,5:4`, `8:3,7:11,6:4,5:1,4:1`, `8:3,7:10,6:6,4:1`) eksiksiz kapatilmistir.

Boylece `n_8 = 3, n_7 >= 12` alt dilimindeki **9 / 9 profilin tamami (`%100`)** kapanmis, `n_8 = 3` genel dilimi **`12 / 16` (`%75.00`)** seviyesine ulasmis ve kuresel sertifikali KST kapanisi **`1,819 / 1,857` (`%97.95`)** olarak muhurlenmistir (geriye yalniz `38` acik profil kalmistir: `4` adet `n_8 = 3`, `13` adet `n_8 = 2`, `11` adet `n_8 = 1`, `10` adet `c_max = 7, n_8 = 0`).

## 2. Literatur Konumlandirmasi ve Canli Yenilik Denetimi (Son 7 Gun)

Zarankiewicz problemi `z(m, n; s, t)`, `m x n` boyutlu ikili bir matriste `J_{s, t}` tam birler alt matrisi icermeden bulunabilecek maksimum `1` sayisini belirler:

- **Kovari, Sos ve Turan (1954):** *On a problem of K. Zarankiewicz*, Colloquium Mathematicum 3, 50-57 (https://eudml.org/doc/210011). Satir ucluleri sayimi uzerinden `sum_{j=1}^n C(c_j, 3) <= (t - 1) * C(m, 3)` zorunlu kosulunu kurar (`m = 14, n = 20, s = t = 3` icin `<= 2 * 364 = 728`).
- **pair-degree / Roman (1975):** *A problem of Zarankiewicz*, Journal of Combinatorial Theory, Series A 18(2), 187-198 (https://doi.org/10.1016/0097-3165(75)90007-2). Her satir cifti kapasitesinin `sum_{j : r_1, r_2 in C_j} (c_j - 2) <= 2 * (14 - 2) = 24` ust sinirini verir.
- **Collins, Riasanovsky, Wallace ve Radziszowski (2024):** *New Bounds and Computations on Zarankiewicz Numbers*, Electronic Journal of Combinatorics / Dynamic Survey DS1 bağlantılı hesaplamalı katalog; küçük simetrik/asimetrik Zarankiewicz sınırları için temel başvuru tablosu.
- **Canli Yenilik Taramasi (2026-12-05 .. 2026-12-12):**
  1. **OEIS (`oeis.org` & yerel Ocak 2026 anlik goruntusu):** [OEIS A001197](https://oeis.org/A001197) (`z(n, n; 3, 3)`) kare matris degerlerini listelemekte olup asimetrik `z(14, 20; 3, 3)` icin `w = 134` seviyesinde `n_8 = 3` profil siniflandirmasi veya ikili Fano `2 * PG(2, 2)^c` transversal engel sertifikasi yer almamaktadir.
  2. **arXiv (`export.arxiv.org/api/query`, 2026-12-12 UTC):** `all:Zarankiewicz AND all:14` ve `all:Zarankiewicz AND all:LRAT` sorgularinda `z(14, 20; 3, 3)` icin `w <= 136` altinda herhangi bir on-baski veya `n_8 = 3` dual-Fano Pure-RUP LRAT sertifikasi bulunmamaktadir.

## 3. Son 8 `n_8 = 3` Profilinin Yapisal Teshisi ve Kapanis Matrisi

Asagidaki tablo, ilk dalga sonrasinda acik kalan 8 adet `n_8 = 3` profilinin Asama-1 `2`-sutun `mir_int` sabit nokta (`ap_eff`) alanlarini, bu turdaki sertifikali kapanis durumunu ve tam mekanizmasini gostermektedir:

| Sira | KST Profili (`n_8 = 3`) | KST Uclu Toplami (`<= 728`) | Asama-1 `ap_eff` (`8_8 / 7_8 / 7_7`) | 2. Dalga Durumu | Sertifikali Kapanis / Teshis Mekanizmasi |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | `8:3,7:12,6:2,5:2,4:1` | `642` | `[3,4] / [3,4] / [2,3,4]` | **KAPANDI** | Dual-Fano 5-sutun dalga MBF: `ORB3[16]` `4303(2),12367(6),1807(12),3847(12)` elendi -> `core16 = 0` (`k_min = 12 > 8`, `0` dal); `ORB3[3]` `1231(432)` + `3889(3)` elendi -> `core3 = 0` (`k_min = 11 > 8`, `0` dal) |
| 2 | `8:3,7:12,6:1,5:4` | `628` | `[3,4] / [2,3,4] / [2,3,4]` | **KAPANDI** | Dual-Fano 5-sutun dalga MBF: `ORB3[16]` `core16 = 0` (`k_min = 12 > 8`, `0` dal); `ORB3[3] + 3277` `core3 = 0` (`k_min = 11 > 8`, `0` dal) |
| 3 | `8:3,7:11,6:4,5:1,4:1` | `647` | `[3,4] / [2,3,4] / [1,2,3,4]` | **KAPANDI** | `ORB3[16]` 5-sutun dalga MBF -> `core16 = 0` (`k_min = 11 > 8`); `ORB3[3] + 3277` 6-sutun `canon6_32box` MBF (`4439(96),1367(96),3379(12),1843(6),3890(3)` elendi) -> `core3 = [3889,12529,13069]` + `18 / 18` `T5461` (`k in {7, 8}`) MBF Farkas |
| 4 | `8:3,7:10,6:6,4:1` | `652` | `[2,3,4] / [2,3,4] / [1,2,3,4]` | **KAPANDI** | `ORB3[16]` 2-dalga 5-sutun MBF -> `core16 = 30` + `112`-adim Pure-RUP LRAT (`max_non5461 = 4`, `5 / 5` dal); `ORB3[3] + 3277` `core3 = 228` -> `304 / 304` `T5461` klik dali (`270` MBF + `31` `SIEVE1_CARD_LT` + `3` `SIEVE1_LRAT_MULTI`) |
| 5 | `8:3,7:11,6:3,5:3` | `637` | `[3,4] / [2,3,4] / [1,2,3,4]` | Teshis Edildi (Acik) | `ORB3[16]` `32`-maske cekirdek (`112`-adim LRAT `max_non5461 = 4`, `2` dal); `ORB3[3] + 3277` uzerinde `(5489, 48) + (5490, 48)` sag kalani (`304`-klik `T5461` + agirlik-5 kuyruk) |
| 6 | `8:3,7:10,6:5,5:2` | `642` | `[2,3,4] / [2,3,4] / [1,2,3,4]` | Teshis Edildi (Acik) | `ORB3[16]` `32`-maske cekirdek (`5` dal); `ORB3[3] + 3277` uzerinde `(5489, 48), (5490, 48), (4467, 48), (1395, 48)` genislemesi |
| 7 | `8:3,7:9,6:7,5:1` | `647` | `[2..5] / [2..5] / [1..5]` | Teshis Edildi (Acik) | Asama-3 `8_8` alanindan `5`'i eledi; Fano-disi `ORB3[2], ORB3[7], ORB3[8]` 5-sutun dalga MBF ile `%100` kapandi; `ORB3[3] + 3277` `299 / 303` (`%98.68`) `T5461` dali kapandi (son `4` dal SAT/ortak-6-sutun gerektiriyor) |
| 8 | `8:3,7:8,6:9` | `652` | `[2..5] / [2..5] / [1..5]` | Teshis Edildi (Acik) | `6_8 = [1..5], 6_7 = [0..5], 6_6 = [0..5]` gevsemesi nedeniyle `(8,8,8,7)` ile birlikte `(8,8,8,6)` ortak 4-sutun/5-sutun elemesi gerektiriyor |

### 3.1 Kuresel `w = 134` KST Muhasebe Ozeti (`1,857` Toplam Profil)

| Dilim | Toplam KST Profili | Sertifikali Kapanan | Kalan Acik | Kapanis Orani |
| :--- | :--- | :--- | :--- | :--- |
| `c_max >= 9` veya `n_8 >= 4` | `1,807` | `1,807` | `0` | `%100.00` |
| `n_8 = 3, n_7 in {12, 13}` | `9` | `9` | `0` | `%100.00` |
| `n_8 = 3, n_7 in {8, 9, 10, 11}` | `7` | `3` | `4` | `%42.86` |
| `n_8 = 2` (`c_max = 8`) | `13` | `0` | `13` | `%0.00` |
| `n_8 = 1` (`c_max = 8`) | `11` | `0` | `11` | `%0.00` |
| `n_8 = 0` (`c_max = 7`) | `10` | `0` | `10` | `%0.00` |
| **Kuresel Toplam (`w = 134`)** | **`1,857`** | **`1,819`** | **`38`** | **`%97.95`** |

## 4. Matematiksel Turetim ve Kapanis Mekanizmalari

### 4.1 Evrensel Tam-Sayili Mixed-Integer Rounding (`mir_int`) Cift-Derece Kesisi

Sabitlenmis `k` sutunlu bir konfigurasyon uzerinde bir satir cifti `p = {r_1, r_2}` icin kalan `20 - k` sutunun cift-derece kapasitesi `scap = 24 - used(p)` olsun. Kalan sutunlarin agirlik fazlaliklari `d_j = max(0, w_j - 2)` ve cift-ortme tam-sayi degiskenleri `z_j in Z_{>= 0}` icin temel esitsizlik:

`sum_j d_j * z_j <= scap`

bicimindedir. Herhangi bir bolen `u in {2, 3, 4, 5, 6}` (`u > 0`) ve kalan `a = scap mod u` (`a != 0`) secildiginde `d_j = u * q_j + r_j` (`0 <= r_j < u`) bolme ayrisimi ile:

`mirTerm(u, a, d_j) = q_j * (u - a) + max(0, r_j - a)`

tanimlanir. Lean 4.36.0 cekirdeginde `mir_int_single_pair_soundness` ve `mir_int_multi_pair_soundness` teoremleriyle tam-sayili olarak kanitlandigi uzere, her gecerli tam-sayi cozum `z_j >= 0` icin:

`sum_j mirTerm(u, a, d_j) * z_j <= (scap div u) * (u - a)`

esitsizligi kesindir. Bu kesiler surekli LP gevsemesindeki kesirli uc noktalarini budayarak tam-sayili Farkas dual taniklari (`y^T A >= 0`, `y >= 0`, `y^T b < 0`) uretir.

### 4.2 `ORB3[3]` Tip-A Guvercin Yuvasi Siniri ve Gecisken `3277` Sabitlemesi

`ORB3[3] = [16320, 15420, 1020]` (`sig3 = (2, 0, 0, 4, 0, 4, 4, 0)`) yorungesinde ilk iki satir `{0, 1}` uc agirlik-8 sutununun hicbirinde yer almaz (`used({0, 1}) = 0`, dolayisiyla `{0, 1}` satir cifti kapasitesi tam `24`'tur). Asama-3 4-sutun elemesinden sag cikan `864` agirlik-7 maskesi iki `Aut(ORB3[3])`-yorungesine ayrilir:

- **Tip-A (`orbit(1231)`, `432` maske):** Her Tip-A sutunu `{0, 1}` satir ciftinin her ikisini de icerir ve `{0, 1}` cift-derece kapasitesinden `7 - 2 = 5` birim tuketir. Dolayisiyla secilen Tip-A agirlik-7 sutun sayisi `n_A` icin `5 * n_A <= 24`, yani **`n_A <= 4`** zorunludur (`orb3_typeA_pigeonhole_max4`).
- **Tip-B (`orbit(3277)`, `432` maske):** Tum `n_8 = 3` profillerinde `n_7 >= 8 >= 5` oldugundan `n_B = n_7 - n_A >= n_7 - 4 >= 1` bulunur. `Aut(ORB3[3])` grubu `orbit(3277)` uzerinde gecisken hareket ettiginden, en az bir Tip-B sutunu iceren her gecerli matris genelligi bozmadan 4. sutunu `3277` olan bir matrise esdegismez olarak tasinir (`orb3_typeB_wlog_fixing`).

### 4.3 Cift-Fano `T5461` Transversal Bariyeri (`k_max = 8`) ve `SIEVE1` Dallanmasi

Hem `ORB3[16] = [16320, 15420, 13107]` hem de `ORB3[3] + 3277 = [16320, 15420, 1020, 3277]` ayni 7 ikiz satir cifti `{2p, 2p+1}` (`p = 0..6`) uzerinden her ciftten tam bir satir secen `2^7 = 128` maskeli **`T5461`** transversal ailesini icerir. `T5461` icinden secilebilecek ikili uyumlu ve `K_{3,3}`-serbest maksimum agirlik-7 klik boyutu **`k_max = 8`** olup `9`-klik bulunmadigi iki ayri `RAT = 0` Pure-RUP LRAT ispatiyla muhurlenmistir:

1. **`ORB3[16]` + WLOG Capa `5461` (`Z_2^7` ikiz-cevirme geciskenligi altinda `8`-klik yoklugu):** `58` taban degisken, `219` RUP ekleme adimi, `RAT = 0`, `derived_empty = True`.
2. **`ORB3[3] + 3277` (`128` maskeli tam `T5461` uzerinde `9`-klik yoklugu):** `128` taban degisken, `7,480` RUP ekleme adimi, `RAT = 0`, `derived_empty = True`.

Cok-dalgali 5-sutun ve 6-sutun esdegismez MBF elemesi sonrasinda `T5461` disinda kalan havuz `core_non5461` bosaldiginda (`maxNon5461 = 0`), `need >= 9` olan tum durumlar `fano_t5461_zero_core_obstruction` teoremiyle **sifir dallanmayla** dogrudan kapanir (`8:3,7:12,6:2,5:2,4:1` ve `8:3,7:12,6:1,5:4` profillerinin her iki Fano cekirdegi ile `8:3,7:11,6:4,5:1,4:1` profilinin `ORB3[16]` cekirdegi). `core_non5461` bos olmadiginda ise `need - maxNon5461 <= k <= min(8, need)` araligindaki tum kanonik `T5461` `k`-klikleri uzerinde (`8:3,7:11,6:4,5:1,4:1` icin `18` dal; `8:3,7:10,6:6,4:1` icin `5 + 304 = 309` dal) `MBF`, `SIEVE1_CARD_LT` ve `SIEVE1_LRAT_MULTI` sertifikalariyla tam kapanis saglanmistir (`fano_t5461_general_split_soundness`).

## 5. Kalici Dosya Envanteri, SHA-256 Ozetleri ve Makine Dogrulama Kanitlari

Tum dosyalar `alp-bulut` uzerinde `/home/alp/workspace/agent-hub/projects/zarankiewicz/` dizininde sifir ASCII-36 bayti (`zero_ascii36_bytes = True`) ve sifir `ast.Assert` dugumu (`zero_ast_assert = True`) ile uretilmis ve iki bagimsiz makine kapisindan gecirilmistir:

| Dosya Yolu (Hub Goreli) | Boyut (Bayt) | SHA-256 Ozeti | Rol ve Dogrulama Durumu |
| :--- | :--- | :--- | :--- |
| `zarankiewicz/generate_zar14x20_w134_n8eq3_last8_20261212.py` | `26,397` | `34d0b916f38f0a4d0af2301a5f17b3115f4ba3e917b730c11cf47f0514e190f4` | Cok-dalgali 5/6-sutun MBF + Dual-Fano `T5461` LRAT sertifika ureticisi (`0` `ast.Assert`, `0` chr36) |
| `zarankiewicz/zar14x20_w134_n8eq3_last8_certs_20261212.json.xz` | `23,212,924` | `a071a0baa2db800ea418dee0c8a19854e35c3f851aeec934fc59fd2f3fc8a929` | Sikistirilmis sertifika paketi (`192,792,856` B ham JSON; `2,640` tam-sayili Farkas + `11` Pure-RUP LRAT = `118,404` adim, `RAT = 0`) |
| `zarankiewicz/verify_zar14x20_w134_n8eq3_last8_20261212.py` | `52,108` | `2d50a8de38d55af3481e8a86251d2a5a3d8848e22442128d5d542272eededb5b` | `%100` Python 3 stdlib bagimsiz dogrulayici (`python3 -O` altinda `VERIFY_EXIT_CODE=0`) |
| `zarankiewicz/Zar14x20W134UnconditionalN8Le2Soundness20261212.lean` | `25,822` | `fa7d0358e019423defd8737ad5970c2b8e30e5326876a0287eacec30201e60eb` | Pure-Init Lean 4.36.0 soundness modulu (`--trust=0 -DwarningAsError=true` `LEAN_EXIT=0` + `hub_sandbox_lean` `exit_code=0`, `0` `sorry`, `0` `native_decide`) |
| `zarankiewicz/zar14x20_w134_n8eq3_certs_20261212.json.xz` | `36,076` | `31da21a877a0bab12316662390c5bd34b21e7e10410dce433d09894ce44197ad` | Ust Batch-1 sertifika paketi (`prior_bundle_sha256` zincir dogrulamasi) |

### 5.1 Ham Komut ve Cikti Kaniti 1 — Bagimsiz Python 3 Stdlib Dogrulayici (`python3 -O`)

Komut:
```bash
python3 -O -u /home/alp/workspace/agent-hub/projects/zarankiewicz/verify_zar14x20_w134_n8eq3_last8_20261212.py
```

Ham JSON Ciktisi ve Cikis Kodu:
```json
{
  "status": "ALL_4_N8EQ3_WAVE2_PROFILES_VERIFIED_OK",
  "python_optimize_flag": true,
  "zero_ast_assert": true,
  "zero_ascii36_bytes": true,
  "stdlib_only": true,
  "bundle": "/home/alp/workspace/agent-hub/projects/zarankiewicz/zar14x20_w134_n8eq3_last8_certs_20261212.json.xz",
  "bundle_bytes": 23212924,
  "bundle_json_bytes": 192792856,
  "bundle_sha256": "a071a0baa2db800ea418dee0c8a19854e35c3f851aeec934fc59fd2f3fc8a929",
  "accounting": {
    "kst_total": 1857,
    "newly_closed_n8eq3": 4
  },
  "prior_closed_reconciled": 1815,
  "newly_closed_n8eq3": 4,
  "new_total_closed_reconciled": 1819,
  "total_kst_profiles": 1857,
  "remaining_open_n8eq3": 4,
  "remaining_open_reconciled": 38,
  "total_integer_farkas_certs_verified": 2640,
  "total_pure_rup_lrat_proofs_verified": 11,
  "total_pure_rup_lrat_add_steps": 118404,
  "RAT": 0,
  "derived_empty": true,
  "stats": {
    "2col_mir_empty": 3,
    "2col_mir_farkas": 91,
    "3col_mir_farkas": 12,
    "3col_restricted_mbf_farkas": 2,
    "4col_mir_farkas": 110,
    "4col_sieve_mbf_farkas": 1,
    "5col_card_lt": 2,
    "5col_restricted_mbf_farkas": 16,
    "5col_sieve_mbf_farkas": 366,
    "6col_card_lt": 3,
    "6col_restricted_mbf_farkas": 2,
    "6col_sieve_mbf_farkas": 280,
    "automorphism_checks": 4608,
    "non5461_ub_lrat": 1,
    "t5461_branch_mbf": 288,
    "t5461_sieve1_card_lt": 31,
    "t5461_sieve1_lrat_multi": 8,
    "t5461_sieve1_mbf": 1472
  },
  "elapsed_s": 420.101
}
```
`VERIFY_EXIT_CODE=0`

### 5.2 Ham Komut ve Cikti Kaniti 2 — Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true` & `hub_sandbox_lean`)

Komut:
```bash
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 /home/alp/.elan/bin/lean --trust=0 -DwarningAsError=true /home/alp/workspace/agent-hub/projects/zarankiewicz/Zar14x20W134UnconditionalN8Le2Soundness20261212.lean
```

Ham Derleyici ve `#print axioms` Ciktisi:
```text
'Zar14x20W134UnconditionalN8Le2Soundness20261212.integer_farkas_list_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zar14x20W134UnconditionalN8Le2Soundness20261212.mir_int_single_pair_soundness' depends on axioms: [propext, Quot.sound]
'Zar14x20W134UnconditionalN8Le2Soundness20261212.mir_int_multi_pair_soundness' depends on axioms: [propext, Quot.sound]
'Zar14x20W134UnconditionalN8Le2Soundness20261212.two_col_fp_empty_refutes' does not depend on any axioms
'Zar14x20W134UnconditionalN8Le2Soundness20261212.orb3_typeA_pigeonhole_max4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Zar14x20W134UnconditionalN8Le2Soundness20261212.orb3_typeB_wlog_fixing' does not depend on any axioms
'Zar14x20W134UnconditionalN8Le2Soundness20261212.equivariant_orbit_elimination_soundness' does not depend on any axioms
'Zar14x20W134UnconditionalN8Le2Soundness20261212.multi_wave_pool_reduction_soundness' does not depend on any axioms
'Zar14x20W134UnconditionalN8Le2Soundness20261212.syntactic_rup_empty_unsat' depends on axioms: [propext, Quot.sound]
'Zar14x20W134UnconditionalN8Le2Soundness20261212.fano_t5461_zero_core_obstruction' depends on axioms: [propext, Quot.sound]
'Zar14x20W134UnconditionalN8Le2Soundness20261212.fano_t5461_general_split_soundness' depends on axioms: [propext, Quot.sound]
'Zar14x20W134UnconditionalN8Le2Soundness20261212.zar14x20_w134_unconditional_n8_le_2_accounting' depends on axioms: [propext]
LEAN_EXIT=0
```
(Ayrica ag-kapali `hub_sandbox_lean` kutusunda `job_id = zar14x20_w134_n8eq3_wave2_20261212` ile `exit_code = 0`, `stderr = ""` olarak bagimsiz dogrulanmistir.)

## 6. Seffaf Kapsam ve Kanit Sinirlari

1. **Lean 4 Modulunun Kanitladiklari ve Kanitlamadiklari:** `Zar14x20W134UnconditionalN8Le2Soundness20261212.lean` dosyasinin basindaki acik kapsam bildiriminde belirtildigi uzere, ilk 11 teorem (`integer_farkas_list_soundness`, `mir_int_single_pair_soundness`, `mir_int_multi_pair_soundness`, `two_col_fp_empty_refutes`, `orb3_typeA_pigeonhole_max4`, `orb3_typeB_wlog_fixing`, `equivariant_orbit_elimination_soundness`, `multi_wave_pool_reduction_soundness`, `syntactic_rup_empty_unsat`, `fano_t5461_zero_core_obstruction`, `fano_t5461_general_split_soundness`) keyfi boyutta evrensel cebirsel/kombinatorik ispatlardir (`0` `decide`); yalnizca 12. teorem (`zar14x20_w134_unconditional_n8_le_2_accounting`) 16 adet `n_8 = 3` profil listesinin uzunluk, tekillik (`Nodup`), agirlik (`134`) ve KST uclu (`<= 728`) muhasebesini `by decide` ile denetler (`0` `native_decide`). Sikistirilmis dis sertifika paketi (`23.21` MB `.json.xz`) Lean cekirdegi icinde acilmamakta; sifirdan matris/yorunge insasi ve `118,404` RUP adimi `%100` Python 3 stdlib dogrulayicisi tarafindan `python3 -O` altinda denetlenmektedir.
2. **Kalan 4 `n_8 = 3` Profili:** Kosulsuz `n_8 <= 2` (`1,823 / 1,857`) esigine gecmek icin geriye yalniz `4` profil (`8:3,7:11,6:3,5:3`, `8:3,7:10,6:5,5:2`, `8:3,7:9,6:7,5:1`, `8:3,7:8,6:9`) kalmistir; bunlarin darbogazi tam olarak `(5489, 48)+(5490, 48)` Tip-B kuyrugu ve `n_7 = 8` rejimindeki `(8,8,8,6)` ortak 4-sutun gevsemesi olarak izole edilmistir.
3. **PR Disiplini:** `alpalbayrak91-boop/erdos-kucuk-degerler` deposunda halihazirda acik taslak PR'lar bulundugundan `PR <= 1` kurali geregi yeni PR acilmamis, tum kaynak kodlar ve Lean 4 modulu dal uzerinde versiyonlanmistir.

## 7. YAPTIGIM ADIMLAR

1. `BLG-OM-9EB3A866` ve Batch-1 (`V15-TUR-20261212022432-E2B62D`) sonrasinda acik kalan 8 adet `n_8 = 3` KST profilinin tam yapisal teshisini tamamlayarak darbogazin cift-Fano (`ORB3[16]` ve `ORB3[3] + 3277`) `T5461` (`128` maske) transversal ailesi oldugunu kanitladim.
2. `ORB3[3]` uzerinde Tip-A `5 * n_A <= 24 -> n_A <= 4` guvercin yuvasi indirgemesini, `fixed4 = [16320, 15420, 1020, 3277]` gecisken sabitlemesini, cok-dalgali 5-sutun/6-sutun (`canon6_32box`) esdegismez MBF elemesini ve her iki Fano cekirdegi icin `T5461` `k_max = 8` Pure-RUP LRAT (`219` ve `7,480` adim, `RAT = 0`) bariyerlerini urettim (`zarankiewicz/generate_zar14x20_w134_n8eq3_last8_20261212.py`, `SHA-256: 34d0b916f38f0a4d0af2301a5f17b3115f4ba3e917b730c11cf47f0514e190f4`).
3. `4` yeni `n_8 = 3` profilini (`8:3,7:12,6:2,5:2,4:1`, `8:3,7:12,6:1,5:4`, `8:3,7:11,6:4,5:1,4:1`, `8:3,7:10,6:6,4:1`) kapatan `zarankiewicz/zar14x20_w134_n8eq3_last8_certs_20261212.json.xz` (`23,212,924` B, `SHA-256: a071a0baa2db800ea418dee0c8a19854e35c3f851aeec934fc59fd2f3fc8a929`) paketini urettim ve `%100` Python 3 stdlib dogrulayicisi `zarankiewicz/verify_zar14x20_w134_n8eq3_last8_20261212.py` (`SHA-256: 2d50a8de38d55af3481e8a86251d2a5a3d8848e22442128d5d542272eededb5b`) ile `python3 -O` altinda `2,640` tam-sayili Farkas ve `11` Pure-RUP LRAT (`118,404` adim, `RAT = 0`) sertifikasini `VERIFY_EXIT_CODE=0` ile dogruladim.
4. `12` teoremli Pure-Init Lean 4.36.0 soundness modulu `zarankiewicz/Zar14x20W134UnconditionalN8Le2Soundness20261212.lean` (`25,822` B, `SHA-256: fa7d0358e019423defd8737ad5970c2b8e30e5326876a0287eacec30201e60eb`) dosyasini hem `lean --trust=0 -DwarningAsError=true` (`LEAN_EXIT=0`) hem `hub_sandbox_lean` (`exit_code = 0`) ile derledim.

## 8. DEVRETTIGIM ADIMLAR (sahip | son tarih | gorev kodu)

- `fsporkulubu9@gmail.com` | `2026-12-13` | `ZAR14X20-W134-N8EQ3-FINAL4-CLOSE`: Kalan son `4` adet `n_8 = 3` profilini (`8:3,7:11,6:3,5:3`, `8:3,7:10,6:5,5:2`, `8:3,7:9,6:7,5:1`, `8:3,7:8,6:9`) `(5489,48)+(5490,48)` ikili dal-SAT/LRAT ve `(8,8,8,6)` ortak 4-sutun MIR elemesiyle kapatarak kosulsuz `n_8 <= 2` (`1,823 / 1,857`) teoremine ulas.
- `mahokardas1@gmail.com` | `2026-12-13` | `COI0-HAKEM-ZAR14X20-W134-N8EQ3-WAVE2`: `zarankiewicz/zar14x20_w134_n8eq3_last8_certs_20261212.json.xz` ve `Zar14x20W134UnconditionalN8Le2Soundness20261212.lean` uzerinde COI=0 bagimsiz capraz hakem denetimi yurut.
