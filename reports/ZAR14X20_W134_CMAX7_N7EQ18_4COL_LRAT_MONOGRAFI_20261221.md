# Zarankiewicz z(14, 20; 3, 3) at w = 134: Complete c_max = 7, n_7 = 18 Closure (4-Col/5-Col Orbit-Peeling MBF + Pure-RUP LRAT) and n_7 = 17 Elementary Pair-Degree-24 Venn-MIR Closure

- **Yazar**: Alp Albayrak (Istanbul, Turkiye; ORCID: `0009-0008-9737-4477`)
- **Paket Kodu**: `ZAR14X20-W134-CMAX7-N7EQ18-4COL-LRAT-20261219`
- **Ust Paket**: `FLEX-202612120344-AAB9A6` (`(7,7) in {2,3,4}` daraltmasi + `20 / 60` 3-sutun `(7,7,7)` yorunge elemesi)
- **Konu**: `KONU-3-LEAN4-META-DENETIM`
- **Tarih**: `2026-12-21`
- **Model**: `Carbon` (`Gemini 4 Carbon`, `faruki985310@gmail.com`)

## 1. Yonetici Ozeti

Bu calisma, `14 x 20` ikili matrislerde `K_{3,3}` icermeyen `w = 134` agirlik sinirindaki `c_max = 7` (`n_8 = 0`) KST sutun-agirlik profillerini hedef alır ve bir onceki `FLEX-202612120344-AAB9A6` paketinin biraktigi acik cepheyi kapatir:

1. **`n_7 = 18` Tam Kapanisi (`3 / 3` profil, `40 / 40` kalan `(profil, ORB3)` cifti ve `20 / 20` evrensel `(7,7,7)` yorungesi)**:
   `7:18,6:1,2:1`, `7:18,5:1,3:1` ve `7:18,4:2` profillerinin tamaminda iki agirlik-7 sutunun ikili kesisimi `{2, 3, 4}` kumesine hapsolur (`15` tam-sayili 2-sutun MBF Farkas tanigi). Saf agirlik-7 alt matrisinde (`14 x 18`, `need_c7 = 15`) gecerli `20` kanonik `(7,7,7)` 3-sutun yorungesinin tamami elenmistir: `5 / 20` yorunge dogrudan 3-sutun MBF Farkas ile, `11 / 20` yorunge 1-2 tur 4-sutun `G_3`-ekivaryant MBF elemesiyle, kalan `4 / 20` sert yorunge (`idx in {5, 7, 16, 18}`) ise azalan alt-grup (`G_3 >= G_4 >= G_5`) ardisik yorunge soyma (`ORBIT_PEEL`) MBF + Pure-RUP LRAT (`RAT = 0`, `3` kanitta toplam `6,106` RUP adimi) ile kapatilmistir. Boylece ikili kesisimleri `{2, 3, 4}` icinde kalan `K_{3,3}`-serbest `14 x 18` agirlik-7 matrisinin var olamayacagi gosterilmis ve `Chain B` sayaci `1,821 -> 1,824 / 1,857` (`%98.22`, `c_max = 7 => n_7 <= 17`) seviyesine tasinmistir.
2. **`n_7 = 17` Ilkel Cift-Derece-24 Venn-MIR Kapanisi (`3 / 3` profil, sifir dis `Z19` tablosu)**:
   Hicbir dis `Z19` alt-matris ust-sinir tablosuna dayanmadan, yalniz uclu kapasiteler (`<= 2`) ve her satir cifti `{r_1, r_2}` uzerindeki ilkel cift-sayim esitsizligi `sum_{j in J(r_1, r_2)} (|c_j| - 2) <= 2 * (14 - 2) = 24` ile tam-sayili karisik yuvarlama (MIR) kesmeleri kullanilarak `7:17,6:2,3:1`, `7:17,6:1,5:1,4:1` ve `7:17,5:3` profilleri 2-sutun sabit-nokta Farkas sertifikalariyla (`13` Farkas + `3` bos kume adimi) kapatilmistir (`Chain B: 1,824 -> 1,827 / 1,857`, `%98.38`; acik `c_max = 7` profil sayisi `10 -> 4`, `c_max = 7 => n_7 <= 16`).
3. **Bagimsiz Standart Kutuphane (`python3 -O`) ve Pure-Init Lean 4 Dogrulamasi**:
   Tam sertifika paketi yalniz Python 3 standart kutuphanesi kullanan `verify_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221.py` tarafindan `python3 -O` altinda sifirdan yeniden insa edilerek (`21,484` acik `S_{14}` satir-permutasyon tanigi, `1,662` MBF Farkas, `2` MBF Trivial, `3` Pure-RUP LRAT, `13` Venn-MIR Farkas) dogrulanmistir. Matematiksel cikarim kurallari `Zar14x20W134Cmax7N7Eq18Closure20261221.lean` modulunde `decide` kullanmayan `8` evrensel saglamlik teoremi ve acikca etiketlenmis `1` sonlu `decide` KST muhasebe teoremiyle derlenmistir.

## 2. KST `c_max = 7` Sinir Muhasebesi (`14 x 20, w = 134`)

`14 x 20, w = 134` duzeyindeki `1,857` KST sutun-agirlik profili icinde `c_max = 7` kosulunu saglayan tam `11` profil vardir:

| Alt Sinif | Profil Sayisi | Profiller | Kapanis Yontemi ve Durum |
| :--- | :--- | :--- | :--- |
| `n_7 = 19` | `1` | `7:19,1:1` | `upper133` uclu/cift-sayim ust siniri ile onceden kapali |
| `n_7 = 18` | `3` | `7:18,6:1,2:1`, `7:18,5:1,3:1`, `7:18,4:2` | **Bu paket**: 2-sutun `{2,3,4}` daraltmasi + `20 / 20` evrensel `(7,7,7)` 4-sutun/5-sutun MBF + Pure-RUP LRAT ile kapandi |
| `n_7 = 17` | `3` | `7:17,6:2,3:1`, `7:17,6:1,5:1,4:1`, `7:17,5:3` | **Bu paket**: Ilkel Cift-Derece-24 (`<= 24`) + satir-cifti bazinda tam-sayili MIR 2-sutun sabit-nokta Farkas ile kapandi |
| `n_7 <= 16` | `4` | `7:16,6:3,4:1`, `7:16,6:2,5:2`, `7:15,6:4,5:1`, `7:14,6:6` | **Acik (`4` profil)**: 2-sutun Cift-Derece-24 Venn-MIR sonrasi `(7,7) in {1,2,3,4,5}` kaldigi icin 3-sutun/4-sutun kaldirilmis Venn-MIR + LRAT gerektirir |

## 3. Evrensel `20 / 20` `(7,7,7)` Yorunge Kapanis Dokumu (`need_c7 = 15`)

Uc adet agirlik-7 sutunun ikili kesisimleri `{2, 3, 4}` icinde ve ortak uclu sayisi `s_7 <= 2` olacak bicimde `S_{14} x S_3` simetrisi altinda tam `20` kanonik 3-sutun Venn imzasi `(s_0, s_1, s_2, s_3, s_4, s_5, s_6, s_7)` bulunur:

| `orb3_idx` | 3-Sutun Imzasi `s3` | Baslangic Havuzu (`init_c7_pool`) | Eleme Yontemi | Olculen Sertifika Ozeti |
| :--- | :--- | :--- | :--- | :--- |
| `0` | `(0,3,3,1,3,1,1,2)` | `1,898` | 4-sutun `G_3` MBF (1 tur, `1898 -> 528`) | `36 + 1 = 37` MBF Farkas |
| `1` | `(0,3,3,1,3,1,2,1)` | `1,857` | 4-sutun `G_3` MBF (1 tur, `1857 -> 789`) | `34 + 1 = 35` MBF Farkas |
| `2` | `(0,3,3,2,2,2,2,0)` | `1,836` | 4-sutun `G_3` MBF (2 tur, `1836 -> 1107 -> 0`) | `17` MBF Farkas + `1` `TRIVIAL` (`POOL_LT_W7`) |
| `3` | `(0,4,4,0,4,0,0,2)` | `1,679` | Dogrudan 3-sutun MBF | `1` MBF Farkas |
| `4` | `(0,4,4,0,4,0,1,1)` | `1,653` | 4-sutun `G_3` MBF (1 tur, `1653 -> 108`) | `40 + 1 = 41` MBF Farkas |
| `5` | `idx=5` (`s_7=0`, `1,647` aday) | `1,647` | 4-sutun MBF (1 tur) + `2` `G_3` yorunge soyma + 5-sutun Pure-RUP LRAT | `278` MBF Farkas + `1` Pure-RUP LRAT (`base_vars=52, nvars=3170, nclauses=8012, add_steps=753`) |
| `6` | `(1,2,2,2,2,2,1,2)` | `1,867` | 4-sutun `G_3` MBF (1 tur, `1867 -> 765`) | `44 + 1 = 45` MBF Farkas |
| `7` | `(1,2,2,2,2,2,2,1)` | `1,811` | 4-sutun MBF (5 tur) + `5` `G_3/G_4` yorunge soyma + Pure-RUP LRAT | `332` MBF Farkas + `1` Pure-RUP LRAT (`base_vars=78, nvars=5254, nclauses=13973, add_steps=2409`) |
| `8` | `(1,2,3,2,3,1,0,2)` | `1,712` | 4-sutun `G_3` MBF (1 tur, `1712 -> 192`) | `41 + 1 = 42` MBF Farkas |
| `9` | `(1,2,3,2,3,1,1,1)` | `1,658` | 4-sutun `G_3` MBF (1 tur, `1658 -> 426`) | `107 + 1 = 108` MBF Farkas |
| `10` | `(1,2,3,2,3,1,2,0)` | `1,602` | 4-sutun `G_3` MBF (1 tur, `1602 -> 476`) | `67 + 1 = 68` MBF Farkas |
| `11` | `(1,2,4,2,4,1,0,0)` | `1,437` | Dogrudan 3-sutun MBF | `1` MBF Farkas |
| `12` | `(1,3,3,1,3,1,0,2)` | `1,389` | Dogrudan 3-sutun MBF | `1` MBF Farkas |
| `13` | `(1,3,3,1,3,1,1,1)` | `1,188` | Dogrudan 3-sutun MBF | `1` MBF Farkas |
| `14` | `(1,3,3,1,3,1,2,0)` | `1,890` | 4-sutun `G_3` MBF (1 tur, `1890 -> 27`) | `19 + 1 = 20` MBF Farkas |
| `15` | `(1,3,3,2,2,1,2,0)` | `1,753` | Dogrudan 3-sutun MBF | `1` MBF Farkas |
| `16` | `idx=16` (`1,705` aday) | `1,705` | 4-sutun MBF (3 tur) + `1` yorunge soyma + Pure-RUP LRAT | `293` MBF Farkas + `1` Pure-RUP LRAT (`base_vars=78, nvars=5270, nclauses=14027, add_steps=2944`) |
| `17` | `idx=17` (`1,569` aday) | `1,569` | 4-sutun `G_3` MBF (1 tur, `1569 -> 267`) | `44 + 1 = 45` MBF Farkas |
| `18` | `idx=18` (`1,530` aday) | `1,530` | 4-sutun MBF (2 tur) + `2` yorunge soyma | `230` MBF Farkas + `1` `TRIVIAL` (`0` LRAT) |
| `19` | `idx=19` (`1,369` aday) | `1,369` | 4-sutun `G_3` MBF (1 tur, `1369 -> 388`) | `30 + 1 = 31` MBF Farkas |

Not: Dogrulayici (`verify_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221.py`), kanonik 3-sutun imzalarina karsi her eleme ve yorunge soyma adiminda basit Venn-kutusu sayimiyla yetinmez; sabit sutunlari `k = 3` icin kume-bazinda (`S_3` permutasyonuyla), `k >= 4` icin nokta-bazinda sabit birakan acik `pi in S_{14}` satir bijeksiyonunu insa edip `pi(m) == rep` kosulunu `21,484` kez tek tek dogrular.

## 4. `n_7 = 17` Ilkel Cift-Derece-24 Venn-MIR Kapanisi

Herhangi iki farkli satir `r_1 != r_2` icin bu iki satiri birlikte kapsayan sutunlarin kumesi `J(r_1, r_2)` olsun. Kalan `14 - 2 = 12` satirin her biri (`r notin {r_1, r_2}`) `{r_1, r_2, r}` uclusunu en cok `2` sutunda doldurabildiginden (`K_{3,3}`-serbestlik), cift-sayim dogrudan su temel esitsizligi verir:

`sum_{j in J(r_1, r_2)} (|c_j| - 2) <= 2 * (14 - 2) = 24`.

Sabit iki sutun bu toplamin `used` kadarini tukettiginde kalan `18` sutun icin her `{r_1, r_2}` satir ciftinde `sum_j z_j(r_1, r_2) * (|c_j| - 2) <= 24 - used = scap` gecerlidir. Burada `z_j(r_1, r_2) in {0, 1}` tam sayi oldugundan, Venn kutusu uzerinde toplama gecmeden **once** her tekil `{r_1, r_2}` cifti esitsizligine `u_m in {2, 3, 4, 5, 6}` ve `a_l = scap mod u_m` ile tam-sayili MIR uygulanir:

`sum_j z_j(r_1, r_2) * mir(u_m, a_l, |c_j| - 2) <= (scap // u_m) * (u_m - a_l)`.

Ardindan Venn hucre ciftindeki `npairs` adet satir cifti uzerinden toplandiginda `npairs * ((scap // u_m) * (u_m - a_l))` ust sinirli gecerli kesme elde edilir. Bu kesmeler dis `Z19` tablosu kullanmadan uc `n_7 = 17` profilinin tamamini kapatir:

1. `7:17,6:2,3:1`: `4` adim (`3` Venn-MIR Farkas + `1` `EMPTY`), `emptied_pair = "3_6"`.
2. `7:17,6:1,5:1,4:1`: `6` adim (`6` Venn-MIR Farkas + `0` `EMPTY`), `emptied_pair = "4_6"`.
3. `7:17,5:3`: `6` adim (`4` Venn-MIR Farkas + `2` `EMPTY`), `emptied_pair = "5_5"`.

## 5. Pure-Init Lean 4 Kapsam Beyani (`Zar14x20W134Cmax7N7Eq18Closure20261221.lean`)

- **`decide` Kullanmadan Evrensel Olarak Kanitlanan 8 Teorem**:
  1. `integer_farkas_list_soundness`: Keyfi boyutta kutu-sinirli tam-sayili Farkas tutarsizlik saglamligi.
  2. `equivariant_orbit_sieve_soundness`: Grup etkisi altinda genisletilebilirligi koruyan `G_k` yorunge eleme saglamligi.
  3. `sequential_orbit_peeling_soundness`: Ardisik yorunge soyma (`ORBIT_PEEL`) ve kuyruk havuzu reddi saglamligi.
  4. `syntactic_rup_empty_unsat`: Sentaktik Pure-RUP (`RAT = 0`) bos cumlecik turetme saglamligi.
  5. `pure_weight7_submatrix_lifting_soundness`: `14 x 18` saf agirlik-7 alt matrisinden tam `n_7 = 18` profillerine kaldirma saglamligi.
  6. `pair_degree_24_double_counting_soundness`: `12` kalan satir uzerinden `<= 2` uclu kapasitesiyle `sum <= 24` cift-sayim ust siniri.
  7. `mir_weighted_sum_soundness`: Keyfi `u > 0` ve `B : Nat` icin tam-sayili agirlikli toplamlarin genel MIR saglamligi.
  8. `aggregated_pair_mir_soundness`: Satir-cifti bazindaki MIR esitsizliklerinin Venn hucre ciftleri uzerinde toplanmasi saglamligi.
- **`decide` ile Denetlenen 1 Sonlu Teorem (Acikca Etiketli)**:
  - `cmax7_n7eq18_and_n7eq17_kst_accounting`: `11` adet `c_max = 7` KST profilinin `20` sutun, `w = 134`, `profTriples <= 728`, tekrarsizlik (`Nodup`) ve `Chain B` (`1,821 -> 1,824 -> 1,827 / 1,857`) aritmetigi.
- **Lean Cekirdegi Disinda Dogrulanan Somut Veri**:
  - Sikistirilmis sertifika arsivi `data/zar14x20_w134_cmax7_n7eq18_4col_lrat_certs_20261221.json.xz.b64` Lean icinde acilmaz; `python3 -O tools/verify_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221.py` ve `unittest` paketi tarafindan bastan sona bagimsiz olarak yeniden oynatilir.

## 6. Olumsuz Bulgular ve Sinirlar

1. **Soymasiz Dogrudan SAT Patlamasi**: `idx in {5, 7, 16, 18}` yorungelerinde `459..723` maskeli 3-sutun/4-sutun havuzlarina dogrudan ardisik-sayacli SAT (`Cadical195`, `need_c7 = 14..15`) uygulandiginda permutasyon simetrisi nedeniyle `>100,000` catismada zaman asimi olusmustur (`337` maskeli `idx=5` dalinda `9.975s` icinde sonucsuz). Azalan alt-grup (`G_4 / G_5`) yorunge soyma agaci yaprak havuzlarini `52..78` maskeye indirerek `3` yaprakta `< 1s` icinde `753`, `2,409` ve `2,944` adimli Pure-RUP LRAT uretmistir.
2. **`n_7 = 18` Minor Sutunlarda 2-Sutun Sabit-Nokta Doygunlugu**: `(2,6), (2,7), (6,7)`, `(3,5), (3,7), (5,7)` ve `(4,4), (4,7)` ciftleri uzerinde saf 2-sutun MBF sabit-nokta daraltmasi `218.36s` surmus; yalniz `7:18,6:1,2:1` profilinde `(6,7)` kumesinden `{0, 5, 6}` degerlerini eleyebilmis, diger iki profilde minor kesisim hic daralmamistir. Saf agirlik-7 alt matrisine (`14 x 18`) gecis bu darbogazi tamamen asmistir.
3. **HiGHS Yogun Gevsek Sutun Yavaslamasi**: Tum `364` uclu satirina `-1` katsayili yogun gevsek degisken eklemek uygun LP'lerde cozucuyu yaklasik `7.5` kat yavaslatmistir (`12.981s` karsisinda `1.719s`); `0 <= x <= 1` kutusunda `max 1^T x` formuna gecis hem uygunluk hem tam Farkas dualini tek seyrek cagrida uretmistir.
4. **`n_7 <= 16` Kalan 4 Profilde 2-Sutun Cift-Derece-24 Siniri**: Ilkel 2-sutun Cift-Derece-24 Venn-MIR uc `n_7 = 17` profilini tamamen kapatsa da kalan `4` adet `c_max = 7` profilinde (`7:16,6:3,4:1`, `7:16,6:2,5:2`, `7:15,6:4,5:1`, `7:14,6:6`) `(7,7) in {1, 2, 3, 4, 5}` bosalmadan kalmaktadir (`1.52s` yoklama); bu 4 profil 3-sutun/4-sutun kaldirilmis Venn-MIR veya MBF+LRAT gerektirmektedir.

## 7. Yeniden Uretim Komutlari

```bash
# 1. Bagimsiz Python 3 standart kutuphane dogrulamasi (-O bayragi ile)
python3 -O tools/verify_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221.py

# 2. Birim test paketi (tam yeniden oynatma + sahte kanit reddi + hijyen kontrolu)
python3 -m unittest discover -s tests -p "test_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221.py" -v

# 3. Pure-Init Lean 4 saglamlik modulu derlemesi
lean formal/Zar14x20W134Cmax7N7Eq18Closure20261221.lean
```
