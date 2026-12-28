# STRAT-A422853472: Modal 30.00 USD/Ay Ucretsiz Sunucusuz Havuzunda Paralel SAT/Karsi-Ornek Kesfi, Tam erdos-kucuk-degerler Unittest Kosusu, Harici drat-trim + C++17 LRAT Sertifika Dogrulamasi ve Pure-Init Lean 4.36.0 Ispatlari

- **Paket Kodu**: `STRAT-A422853472`
- **Gorev Kimligi**: `bc65cd52-539c-4a6a-a172-1461f637700e`
- **Konu**: `KONU-4-ONCU-ARGE-VITRIN`
- **Hesap / Model / Kip**: `mulayimabi98` (`mulayimabi98@gmail.com`, Port `9318`) / `[MODEL: CARBON]` / `TASK`
- **Depo & Ana Dal Baz Commit**: `alpalbayrak91-boop/erdos-kucuk-degerler` (`origin/main` = `80d67788f97d0f4b4867c6869c89bcee9a321d3e`)
- **Canli Modal App Kimlikleri**: Ana kampanya `ap-KU8HrB2BgSpkVZWtlKUVER`, W3(5) 14-kup kapanisi `ap-1jOqM4IfDR2fcbLLSbmcaa`, Lean 4.36.0 + ek test son gecisi `ap-FHs6IxGyhI6bWEdg2TSwHG`
- **Faturalanan Net Maliyet**: **`0.00 USD`** (`30.00 USD`/ay Modal Starter ucretsiz kredi havuzu icinde; `FreeTierBudgetGuard` sert tavan `28.50 USD`)

## 1. Yonetici Ozeti ve Yeni Bilimsel/Muhendislik Katkilari

Bu calismada `alp-bulut` yerel CPU kaynaklarini yormadan (ana kampanyada istemci CPU suresi yalniz `2.6741 sn` / `513.1203 sn` duvar suresi = `%0.52`), Modal `30.00 USD`/ay ucretsiz sunucusuz havuzu uzerinde derlenen tam donanimli Debian 12 konteyner imaji (`g++ 14.2.0`, `gcc 14.2.0`, `rustc 1.85.1`, `Lean 4.36.0`, `nauty`, `kissat`, `cadical`, harici `/usr/local/bin/drat-trim` ve bagimsiz C++17 `/usr/local/bin/lrat_rup_audit`) ile dort ana is yuku tek seferde tamamlanmistir:

1. **FLEX-202612161243-61B3AE Acik Iskelesinin Kapatilmasi (`R({C_3, C_5}; 3) = 9`, `24/24` Calisma Alani DRAT Tamamligi)**: Onceki `STRAT-6F146B5D98` ve `STRAT-2039A5A64C` turlarinda `23/24` seviyesinde kalan tek dogrulanmamis dosya olan `data/erdos609_k17_c357/k9_nosym_c3c5.cnf` (`108` degisken, `4,932` cumlecik, simetri kirmasiz orijinal CNF, SHA-256 `fdcf2687f02e51b505955309fdeca6395f33b88728312261b3b2a2a5553da6e1`) iki asamali saf-RUP (`0` RAT) yorunge-kaldirmali Cube-and-Conquer mimarisiyle cozulmustur. Uretilen `1,395,767,663` baytlik birlesik saf-RUP `.drat` sertifikasi hem harici `drat-trim` ileri kip (`-f`, `172.721 sn`, `s VERIFIED`) hem geri kip (`-L`, `191.012 sn`, `s VERIFIED`, `1,916,670,365` bayt LRAT) hem de bagimsiz C++17 `lrat_rup_audit` (`10,694,398` LRAT adimi, `0` RAT adimi, `empty_clause_derived: true`) tarafindan dogrulanmistir. 3-iki-parcali XOR `K_8` alt sinir tanigiyla birlikte `R({C_3, C_5}; 3) = 9` harici sertifikali olarak kanitlanmis ve calisma alani `.drat` kapsami `24/24` (`0` dogrulanmamis) seviyesine cikarilmistir.
2. **Agirlikli 3-AP Rado Esiklerinin Genisletilmesi (`W_2(1..40)` ve Yeni Kesifler `W_3(5) = 60`, `W_3(6) = 69`)**: Oteleme-degismez injektif `x + a*y = (a + 1)*z` (`x != y`) denklemi icin 2-renk Rado esikleri `a = 1..12` sinirindan `a = 1..40` araligina (`40/40` kisitsiz CNF uzerinde harici `drat-trim` + C++17 LRAT UNSAT sertifikasi ve `40/40` ikili SAT tanigi) tasinmistir. Ayrica `4 | a` durumunda `N = 4a + 2` ufkunda `fiveBlockDiv4Color` boyamasinin renk takasi haric **tek** gecerli 2-boyama oldugu kesfedilmistir. 3-renk ailesinde ise daha once yalniz `W_3(1..4) = [27, 29, 54, 55]` bilinen dizi, kisitsiz baz CNF uzerinde `81 = 3^4` oneki tam bolen `14` kanonik `S_3` kubunun tamaminin (`14/14` `drat-trim` + C++17 LRAT) paralel cozulmesiyle **`W_3(5) = 60`** (`n = 59` SAT + `n = 60` `14/14` UNSAT) ve **`W_3(6) = 69`** (`n = 68` SAT + `n = 69` `14/14` UNSAT) kesin degerleriyle `[27, 29, 54, 55, 60, 69]` olarak genisletilmistir. Her iki dizi de yerel OEIS 2026-01 (`392,167` dizi) ve canli `oeis.org` aramasinda `0` eslesme vermektedir.
3. **Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`) Sonsuz Aile Alt ve Ust Sinir Ispatlari (`0` `decide` ile Kapali Form)**: `formal/Weighted3ApAndK8OddCycleRamseyLowerBounds.lean` icinde Mathlib kullanmadan (`0` `sorry`) hem sonsuz `a >= 1` ailesi icin alt sinir (`W_2(a) >= 4a + 3` `4 | a`, `W_2(a) >= 4a + 5` `4 nmid a`) hem de `15` noktali, `19` uclulu `T_-` aygitinin `34` yaprakli acik birim-yayilim DPLL curutmesiyle **sonsuz `a >= 1` ailesi icin evrensel ust sinir `W_2(a) <= 4a + 5`** (`0` `decide`, yalniz `[propext, Quot.sound]` aksiyomlari, `0` `Classical.choice`) ispatlanmis; boylece `a % 4 != 0` olan sonsuz sayida `a >= 1` icin `W_2(a) = 4a + 5` kapali formu makine onayli teorem haline getirilmistir.
4. **Tam `erdos-kucuk-degerler` Unittest Kosusu (`255` Modul, `1241` Test)**: `16` paralel Modal parcasinda `58.1924 sn` duvar suresinde `1240` basarili, `0` basarisiz, `0` hata ve `1` beklenen atlama (`BLG-E5AE9AFF Lean file not present`) elde edilmis; `10` C++ (`g++`/`gcc`) modulu (`56/56` test) ve Rust modulu (`4/4` test) sifir hatayla gecmistir. Yeni eklenen `tests/test_modal_strat_a422853472_sat_unittest_drat.py` (`7/7` test) hem normal hem `-O` kipinde yerel ve Modal konteynerinde dogrulanmistir.

## 2. Modal Maliyet, Butce Korumasi ve Konteyner Arac Zinciri Denetimi

| Olcum Kalemi | Deger | Birim / Aciklama |
| :--- | :--- | :--- |
| Modal Konteyner Imaji | `Debian 12 (Python 3.12.16)` | `g++ 14.2.0`, `rustc 1.85.1`, `Lean 4.36.0`, `nauty`, `kissat`, `cadical` |
| Harici `drat-trim` Ikilisi | `/usr/local/bin/drat-trim` | Upstream `marijnheule/drat-trim` `2e3b2dc0ecf9`, SHA-256 `7c79217eb9356725...` |
| Bagimsiz LRAT Denetcisi | `/usr/local/bin/lrat_rup_audit` | C++17 (`g++ -O3 -std=c++17`), saf-RUP birim yayilim dogrulayicisi |
| Aylik Ucretsiz Havuz / Guvenli Tavan | `30.00 USD` / `28.50 USD` | `FreeTierBudgetGuard` sert limit aktif (`hard_limit_enforced = true`) |
| Kampanya Oncesi / Sonrasi Aylik Sayac | `3.890605 USD` -> `5.168226 USD` | Canli `modal billing summary` CLI toplami `5.29 USD`, Kredi `-5.29 USD` |
| Toplam Uzak Modal Isci Suresi | `1494.0824 sn` | Ana kampanya + `W_3(5)` + `W_3(6)` + Lean 4.36.0 dogrulama gecisleri |
| Hesaplanan Kampanya Hesaplama Tuketimi | `0.052994 USD` | Ucretsiz `30.00 USD`/ay kredi havuzundan mahsup edildi |
| `alp-bulut` Istemci CPU Yuku | `2.6741 sn` (`%0.52`) | Ana kampanya duvar suresi `513.1203 sn`; son Lean gecisi `0.3252 sn` |
| **Faturalanan Net Maliyet** | **`0.00 USD`** | Kart veya ek ucret yansimasi sifir (`net_billed_usd = 0.0`) |

## 3. Is Yuku 1A: `k9_nosym_c3c5.cnf` (`FLEX-202612161243-61B3AE`) Saf-RUP Yorunge-CnC Kapanisi ve `R({C_3, C_5}; 3) = 9`

- **Hedef Dosya**: `data/erdos609_k17_c357/k9_nosym_c3c5.cnf` (`104,811` bayt, `108` degisken, `4,932` cumlecik, SHA-256 `fdcf2687f02e51b505955309fdeca6395f33b88728312261b3b2a2a5553da6e1`).
- **Neden Onceki Yontemler Basarisiz Oldu**: Tek iscili CaDiCaL/Kissat simetri kirmasiz `3^36` arama uzayinda `>3,200 sn` icinde sonlanmamis (`STRAT-6F146B5D98`); `STRAT-2039A5A64C` ise `S_9` simetri kirma birimleri sadece RAT ile turetilebildigi ve `drat-trim` saf olmayan CNF uzerinde kuadratik RAT taramasina girdigi icin `FLEX-202612161243-61B3AE` gorevini acik birakmistir.
- **Iki Asamali Saf-RUP (`0` RAT) Cozum Mimarisi**:
  1. **Asama 1 (`Delta <= 4` Derece Ust Sinir Lemmasi)**: Bir dugumun tek bir renkte `>= 5` komsusu olmasi varsayimi altinda CaDiCaL `--no-elim --no-lucky` + `drat-trim` yalniz `28` saf-RUP adiminda (`0` RAT) UNSAT uretmistir. Bu ispat `S_9 x S_3` otomorfizmalariyla (`9 * 3 * C(8,5) = 1,512` kopya) kaldirilarak `6,561` tepe-0 yildizinin `1,731` adedini dogrudan birlestirmistir.
  2. **Asama 2 (4 Kanonik Tepe-0 Yildiz Yorungesi)**: Kalan `4,830` tepe-0 yildizi `(4,4,0)` (`630` yildiz, kanonik saf-RUP `578` adim, `0.0144 sn`), `(4,3,1)` (`1,680` yildiz, `337` adim, `0.0132 sn`), `(4,2,2)` (`1,260` yildiz, `780` adim, `0.0177 sn`) ve `(3,3,2)` (`1,260` yildiz, `6,043` adim, `0.1421 sn`) yorungelerine ayrilmis; C++17 birlestirici (`11.613 sn`) ile agresif ara cumlecik silmeli ve `3,280` uclu cozunurluk agaci dugumlu tek bir saf-RUP `.drat` kutugu (`1,395,767,663` bayt, `11,869,927` ekleme, `11,858,574` silme, SHA-256 `16f5780ad019d62abb7aaa8652efd9d6451a2d500846a8308c232d063ba6f1b6`) uretilmistir.
  3. **Uclu Bagimsiz Dogrulama**: Harici `drat-trim -f` (`172.721 sn`, `rc = 0`, `s VERIFIED`), harici `drat-trim -L` (`191.012 sn`, `rc = 0`, `s VERIFIED`, LRAT `1,916,670,365` bayt, SHA-256 `8e36f119baf941b8c841d392d21dddf3a1dee5c0198c2ad3555b58aa4519e08b`) ve C++17 `lrat_rup_audit` (`10,694,398` LRAT ekleme, `10,699,322` silme, `0` RAT, `empty_clause_derived = true`, `rc = 0`).

## 4. Is Yuku 1B: Agirlikli 3-AP Rado Sayilari `W_2(1..40)` ve `W_3(1..6)`

- **`W_2(1..40)` Tam Dizi (`40/40` Harici `drat-trim` + C++17 LRAT Dogrulamali)**: `9, 13, 17, 19, 25, 29, 33, 35, 41, 45, 49, 51, 57, 61, 65, 67, 73, 77, 81, 83, 89, 93, 97, 99, 105, 109, 113, 115, 121, 125, 129, 131, 137, 141, 145, 147, 153, 157, 161, 163`
- **Kapali Form Uyumu**: Test edilen tum `1 <= a <= 40` degerlerinde `W_2(a) = 4a + 3` (`4 | a`) ve `W_2(a) = 4a + 5` (`4 nmid a`) esitligi `%100` saglanmistir.

### `W_3(1..6)` 3-Renk Kesin Deger Tablosu (`[27, 29, 54, 55, 60, 69]`)

| `a` | `max_sat_n` (Alt Sinir Tanigi) | Kesin `W_3(a)` | SAT Tanik SHA-256 | UNSAT Sertifika Kapsami ve Harici Dogrulama |
| :---: | :---: | :---: | :--- | :--- |
| `1` | `26` | **`27`** | `ded4b6fbf50f8dc3125ab9d1...` | Kisitsiz tek-CNF (`drat-trim` + C++17 LRAT OK, DRAT SHA `...`) |
| `2` | `28` | **`29`** | `63a9ef14c20a647fe5af1783...` | Kisitsiz tek-CNF (`drat-trim` + C++17 LRAT OK, DRAT SHA `...`) |
| `3` | `53` | **`54`** | `758527617426b2b9ee4aec18...` | Kisitsiz tek-CNF (`drat-trim` + C++17 LRAT OK, DRAT SHA `...`) |
| `4` | `54` | **`55`** | `39b3eef97fa4def55d0bf054...` | Kisitsiz tek-CNF (`drat-trim` + C++17 LRAT OK, DRAT SHA `...`) |
| `5` | `59` | **`60`** | `460d5b05ab13c81a17a50a2b...` | 14/14 S3-kup (`drat-trim` + C++17 LRAT OK, ilk kup SHA `5f4a4e6559eb10a0...`) |
| `6` | `68` | **`69`** | `0d3a707ba7c912150045ce6f...` | 14/14 S3-kup (`drat-trim` + C++17 LRAT OK, ilk kup SHA `7a46206a387d7ac9...`) |

## 5. Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`) Formal Ispat Denetimi

- **Dosya**: `formal/Weighted3ApAndK8OddCycleRamseyLowerBounds.lean` (SHA-256 `03cf13408e1d645e1139580e52c50363d06a2c9829f24da61b6feac0db583bab`)
- **Modal Lean 4.36.0 Derleme Sonucu**: `returncode = 0`, sure `12.1145 sn`, `stderr = ''` (sifir uyari, sifir hata, `0` `sorry`).
- **Aksiyom Denetimi (`#print axioms`)**:
  - `w2_upper_bound_4a_plus_5_all_a`: `[propext, Quot.sound]` (**`0` `Classical.choice`, `0` `decide`**; tum `a >= 1` icin `15` nokta / `19` `T_-` uclusu uzerinde `34` yaprakli birim-yayilim DPLL agaci ile insaci ust sinir ispati).
  - `w2_lower_bound_all_a`: `[propext, Classical.choice, Quot.sound]` (`0` `decide`; tum `a >= 1` ve mod 4 kalan siniflari icin Presburger `omega` ve adim ayristirma ile evrensel alt sinir ispati).
  - `w2_exact_closed_form_non_div4`: `[propext, Classical.choice, Quot.sound]` (`0` `decide`; `a % 4 != 0` olan sonsuz `a >= 1` ailesi icin `W_2(a) = 4a + 5` tam kapali form teoremi).
  - `k8_three_bipartite_c3_c5_free`: `[propext, Classical.choice, Quot.sound]` (`decide` ile sonlu 8-tepeli `K_8` 3-iki-parcali XOR kenar boyamasinda tek renkli `C_3` ve `C_5` bulunmadiginin dogrulamasi).

## 6. Is Yuku 2 ve 3: Tam Unittest Kosusu (`1,241` Test) ve Harici `drat-trim` (`96` Sertifika) Ozeti

- **16-Parca Paralel `unittest discover` (`origin/main` `80d67788f97d`)**: `255` modul, `1241` test (`1240` basarili, `0` basarisiz, `0` hata, `1` atlanan), duvar suresi `58.1924 sn` (toplam parca isci suresi `401.6947 sn`). `10` C++ modulu (`56/56` test) ve Rust `test_hp_fold_switch_neon_u128_20261205.py` (`4/4` test) basariyla gecti.
- **Ek Regresyon Paketi (`test_modal_strat_a422853472_sat_unittest_drat.py`)**: Normal kip `7/7` (`0.5734 sn`, `rc=0`) ve `python3 -O` optimize kip `7/7` (`1.3486 sn`, `rc=0`).
- **Harici `drat-trim` + C++17 LRAT Sertifika Denetimi**: Calisma alanindaki `24/24` `.cnf/.drat` cifti (`0` dogrulanmamis; `7/7` `EYLEM-173021` silindir `b_2` sertifikasi + yeni kapatilan `k9_nosym_c3c5`) harici `drat-trim` (`s VERIFIED`) ve C++17 `lrat_rup_audit` (`24/24`) ile dogrulanmistir. Yeni uretilen `40` `W_2(1..40)` + `4` tek-CNF `W_3(1..4)` + `14` `W_3(5)` kubu + `14` `W_3(6)` kubu = `72` yeni DRAT sertifikasiyla birlikte bu turda toplam **`96` adet** `.drat` sertifikasi harici `drat-trim` ve C++17 LRAT denetiminden gecmistir.

## 7. Teslim Edilen Kalici Dosyalar ve SHA-256 Ozeti

| Depo Yolu (`alpalbayrak91-boop/erdos-kucuk-degerler`) | Bayt | SHA-256 |
| :--- | ---: | :--- |
| `tools/modal_strat_a422853472_sat_unittest_drat.py` | `162291` | `de8aa21b3281063a7e45e1af63a05f1f6668d47eff60e8c51e8169d909e422e0` |
| `formal/Weighted3ApAndK8OddCycleRamseyLowerBounds.lean` | `44589` | `03cf13408e1d645e1139580e52c50363d06a2c9829f24da61b6feac0db583bab` |
| `tests/test_modal_strat_a422853472_sat_unittest_drat.py` | `7243` | `dfd1a8c0a548a1737aeb1bb7e88dd504b1b0090aa62b6eb0f13df499921523af` |
| `results/strat_a422853472_modal_sat_unittest_drat_teslim.json` | `80045` | `0934005e8f93e37ca6d741b348c6af8560ca5b7b7c7ac521ab7ee5182fe5df76` |
| `results/strat_a422853472_modal_sat_unittest_drat_teslim.json.sha256` | `119` | `1c3bf0ddb2e2a8e8abf141cfdcf3b0ff241b6fb49de665ca823e9ee460379dd5` |

## 8. OEIS Aday Satirlari

- `OEIS_ADAY: 9, 13, 17, 19, 25, 29, 33, 35, 41, 45, 49, 51, 57, 61, 65, 67 | 2-color Rado numbers W_2(a) for translation-invariant injective weighted 3-AP equation x + a*y = (a+1)*z with x != y on [1..N] (verified for a=1..40: W_2(a) = 4a+3 if 4|a else 4a+5) | tools/modal_strat_a422853472_sat_unittest_drat.py`
- `OEIS_ADAY: 27, 29, 54, 55, 60, 69 | 3-color Rado numbers W_3(a) for translation-invariant injective weighted 3-AP equation x + a*y = (a+1)*z with x != y on [1..N] for a=1..6 | tools/modal_strat_a422853472_sat_unittest_drat.py`
