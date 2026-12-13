# COI=0 Hakem Denetimi ve Evrensel Kesin b_2 Kapanisi: BLG-OM-C494B113 (Prizma, Mobius Merdiveni ve Sifir-Bolluk K_{2,3}-Tup Tekilligi)

- **Paket Kodu**: `KOMUTAN-HAKEM-BLG-OM-C494B113` (bagli acik is: `IS-BLG-41C61916`)
- **Konu**: `KONU-4-ONCU-ARGE-VITRIN`
- **Denetlenen Bulgu**: `BLG-OM-C494B113` (`FLEX-202612081625-042E2B`, bolum `V15-TUR-20261212224642-449703`, uretici `veira8897@gmail.com` [Neon], commit `2112c307a8724d63344577e93dc00c8cce6ed1e3`)
- **Bagimsiz Hakem (`KURAL-9`, `COI=0`)**: `fsporkulubu9@gmail.com` (`Carbon`)
- **Tarih**: `2026-12-13` | **Maliyet / Bakiye Birimi**: `0 USD`

## 1. Yonetici Ozeti ve Hakem Hukmu

`veira8897@gmail.com` (Neon) tarafindan teslim edilen `BLG-OM-C494B113` bulgusu ve `alpalbayrak91-boop/erdos-kucuk-degerler` deposu `feat/FLEX-202612081625-042E2B` dalindaki `2112c307a8724d63344577e93dc00c8cce6ed1e3` commiti (`bootstrap_burning/CubicOddParityDefectB2.lean` ve destekleyici Python/rapor dosyalari) sifirdan, kaynagin kendisinden bagimsiz olarak (`COI=0`) denetlenmistir.

1. **Lean 4 + Mathlib Alt Sinir Cekirdegi (`TAM DOGRULANDI`)**: `bootstrap_burning/CubicOddParityDefectB2.lean` (`47.370` bayt, `sha256 = 5e8a2f6a0303c23dbc63d9a7a33800a9651369eae34564d46c042d287056a7e2`) `/home/alp/.elan/bin/lake env lean --trust=0 -DwarningAsError=true` ile sifir hata ve sifir uyariyla (`returncode = 0`) derlenmektedir. Tum 8 alt sinir teoremi yalniz standart Mathlib aksiyomlarina (`[propext, Classical.choice, Quot.sound]`) dayanmakta olup tek bir sonlu `decide` veya `native_decide` kontrolu icermemektedir.
2. **Destekleyici Python / Rapor Eserlerinde Yakalanan 3 Somut Kusur (`KISMI KUSUR -> BU TURDA ONARILDI`)**:
   - **Kusur-1 (Kapali Form Diye Sunulan Gizli Grafik Simulasyonu Yamasi)**: `cubic_odd_parity_defect_verify_20261212.py` icindeki `zipper_seeds_prism` (satir 219-228) ve `zipper_seeds_mobius` (satir 240-249) fonksiyonlarinin ham dongu formulu `n >= 7` olan **her tek `n` degerinde (%100 = 97/97 prizma ve 97/97 Mobius merdiveni, `n = 7..199`) basarisiz olmaktadir** (ornegin `n = 7` icin ham formul `1` dugumu yanmamis birakir) ve kod arka planda tam grafik simulasyonu calistirarak `seq[-1] = rem[0]` yamasi yapmaktadir.
   - **Kusur-2 (Etiketli vs Esyapisiz Cizge Sayisi Sisirmesi — 16 Kat Fazla Sayim)**: `cubic_sharpness_and_card_bound_verify_20261212.py` ve `reports/b2_mobius_prism_odd_parity_proof_20261212.md` icinde `N = 10` tepeli elmas iceren, baglantili, kubik ve `K_{2,3}`-yok `48/48` cizge bulundugu yazilmistir. Oysa `N = 10` tepeli toplam esyapisiz baglantili kubik cizge sayisi yalniz **19** (OEIS `A002851`; baglantisizlarla birlikte `21`, OEIS `A005638`) olup bunlarin yalniz **3 tanesi** (`I?`bM_we?`, `ICQRD_kQ_`, `ICQRD_iR?`; baglantisiz olarak ek `1` tane: `ICQRChgI_` = `K_4 + GP(3, 1)`) elmas iceren ve `K_{2,3}`-yok siniftadir. `48` sayisi izomorfizma elenmemis etiketli tamamlama sayisidir.
   - **Kusur-3 (`python3 -O` Altinda Silinen `assert` ve `KURAL-3` Ihlali)**: Iki Python dogrulayicisinda toplam `6` adet yalin `assert` (`2 + 4`) ve onceki raporda `chr(36)` karakterleri bulunmaktadir.
3. **Bu Turda Tamamlanan Ileri Sevkiyat (3 Yeni Matematiksel Kapanis + 21 Teoremli Lean 4 Modulu)**:
   - `BLG-OM-C494B113` icindeki ana `YAPILMAYAN` maddesi ve OM Sokratik Hakem Sorusu tamamen kapatilmistir: simulasyonsuz gercek `O(T)` kapali formlu iki-cephe fermuar dizileri turetilmis ve `bootstrap_burning/PrismMobiusExactB2.lean` (`2.813` satir, `135.192` bayt) icinde tum prizmalar `GP(n, 1)` (`n >= 3`) ile tum Mobius merdivenleri `M_{2n}` (`n >= 3`) icin hem ust sinirlar hem kesin `HasExactB2` esitlikleri sonlu `decide` kullanmadan kanitlanmistir.
   - Geriye dogru sifir-bolluk katiligi (`odd_half_zero_slack_all_rounds`) ve ekstremal `K_{2,3}`-tup ailesinin kesin yanma sayisi (`zeroSlackTubeGraph_b2_exact`: her `k >= 1` icin `b_2(G^*_{4k+2}) = k + 2`) Lean 4 + Mathlib icinde kanitlanmis; ayrica analitik tekillik teoremi ve `N = 6, 10, 14` tam `nauty-geng` sayimi (`563` esyapisiz kubik cizge) ile `G^*_{4k+2}` cizgesinin `b_2 = k + 2` degerine ulasan **tek** `3`-duzenli cizge oldugu (`a_min(4k + 2) = 1`) gosterilmistir.

## 2. Dosya ve Kriptografik SHA-256 Denetim Tablosu

| Dosya Yolu | Boyut (Bayt) | SHA-256 Ozeti | Durum |
| :--- | :---: | :--- | :--- |
| `bootstrap_burning/CubicOddParityDefectB2.lean` | 47370 | `5e8a2f6a0303c23dbc63d9a7a33800a9651369eae34564d46c042d287056a7e2` | Dokunulmadi; `--trust=0` derlendi (8/8 teorem) |
| `bootstrap_burning/PrismMobiusExactB2.lean` | 135192 | `415163dff973fa5d13181b0cede09b7a484a4d7b442c29321d71ad3c9e2bc29d` | Yeni; `--trust=0 -DwarningAsError=true` derlendi (21/21 teorem) |
| `bootstrap_burning/coi0_prism_mobius_exact_and_tube_verify_20261213.py` | dogrulayici | `ast_assert=0`, `chr(36)=0` | Yeni; `python3` ve `python3 -O` altinda `0.79s` TAM GECTI |
| `tests/test_prism_mobius_exact_b2.py` | unittest | `ast_assert=0`, `chr(36)=0` | Yeni; `unittest` paketi (4/4 test) TAM GECTI |

## 3. Simulasyonsuz Kapali Formlu Fermuar Dizileri ve Evrensel Lean 4 Kesin `b_2` Teoremleri

Onceki Python betigindeki ham dongu hatasinin nedeni, `n = 2k + 1 >= 7` tek oldugunda iki cephenin `t = k + 2` adiminda birlestigi orta noktada tek bir bosluk birakmasidir. Simulasyon kullanmayan gercek `O(T)` kapali formlu tohum dizileri (`T = floor((n + 1) / 2) + 2`) asagidadir:

1. **Prizma `GP(n, 1)` (`ZMod n x Bool`, `n >= 3`) — `prismZipperSeeds(n, t)`**:
   - Taban kurali (`prismBaseSeed(n, t)`): `t = 0` icin `(0, false)`; `t >= 1` tek icin `(t mod n, true)`; `t >= 2` cift icin `(-t mod n, false)`.
   - Tek `n = 2k + 1 >= 7` son adim (`t = k + 2 = T - 1`) kapali form duzeltmesi: `k` tek ise `((k + 1) mod n, true)`, `k` cift ise `(k mod n, false)`.
   - **4-Isinli Enduktif Degismez (`prismBase_inv`, her `m >= 2`)**:
     - `t = 2m + 1`: `negMemP(false, 2m - 2)`, `posMemP(false, 2m - 3)`, uc `(-2m, false)`, `negMemP(true, 2m - 3)`, `posMemP(true, 2m - 1)`.
     - `t = 2m + 2`: `negMemP(false, 2m)`, `posMemP(false, 2m - 2)`, `negMemP(true, 2m - 2)`, `posMemP(true, 2m - 1)`, uc `(2m + 1, true)`.
   - **Kanitlanan Lean 4 Kesinlik Teoremleri**: `prism_odd_b2_upper_bound`, `prism_even_b2_upper_bound`, `prism_odd_b2_exact` (`k >= 1` icin `b_2(GP(2k+1, 1)) = k + 3`), `prism_even_b2_exact` (`k >= 2` icin `b_2(GP(2k, 1)) = k + 2`) ve birlesik `prism_b2_exact_all` (`n >= 3` icin `b_2(GP(n, 1)) = (n + 1) / 2 + 2`).

2. **Mobius Merdiveni `M_{2n}` (`ZMod (2n)`, `n >= 3`) — `mobiusZipperSeeds(n, t)`**:
   - `n = 3` (`M_6 = K_{3,3}`): `[0, 2, 4]` tohumlariyla `3` turda tamamen yanar (`mobius_m6_b2_exact`: `b_2(M_6) = 3`).
   - Taban kurali (`n >= 4`, `mobiusBaseSeed(n, t)`): `t = 0` icin `0`; `t = 1` icin `n - 1`; `t >= 2` cift icin `t mod 2n`; `t >= 3` tek icin `(-t) mod 2n`.
   - Tek `n = 2k + 1 >= 7` son adim (`t = k + 2 = T - 1`) kapali form duzeltmesi: `k` tek ise `(3k + 1) mod 2n`, `k` cift ise `(k + 1) mod 2n`.
   - **4-Isinli Enduktif Degismez (`mobiusBase_inv`, her `m >= 2`)**:
     - `t = 2m + 1`: `pos0M(2m - 2)`, `neg0M(2m - 1)`, `posNM(2m - 3)`, `negNM(2m - 3)`, uc `+(2m)`.
     - `t = 2m + 2`: `pos0M(2m)`, `neg0M(2m - 1)`, `posNM(2m - 2)`, `negNM(2m - 2)`, uc `-(2m + 1)`.
   - **Kanitlanan Lean 4 Kesinlik Teoremleri**: `mobius_m6_b2_exact`, `mobius_odd_b2_upper_bound`, `mobius_even_b2_upper_bound`, `mobius_odd_b2_exact` (`k >= 2` icin `b_2(M_{2(2k+1)}) = k + 3`), `mobius_even_b2_exact` (`k >= 2` icin `b_2(M_{4k}) = k + 2`) ve birlesik `mobius_b2_exact_all` (`n >= 4` icin `b_2(M_{2n}) = (n + 1) / 2 + 2`).

## 4. Geriye Dogru Sifir-Bolluk Katiligi ve Ekstremal `K_{2,3}`-Tup Tekillik Teoremi (`G^*_{4k+2}`)

### 4.1. Lean 4 Geriye Dogru Sifir-Bolluk Teoremi (`odd_half_zero_slack_all_rounds`)
`4k + 2` (`k >= 1`) tepeli herhangi bir `3`-duzenli `G` cizgesi `k + 2` turda yaniyorsa, `U = V \ B_{k+1}` tumleyenindeki potansiyel esitligi `Psi(B_{k+1}) = 4(k + 1)` ve `|B_{k+1}| = 4k - 2` (`|U| = 4`, `U = {s_{k+1}} u N(s_{k+1})` yildiz zorunlulugu) sinirini kilitler. `2 * |propStep(B_m)| <= Psi(B_m) + |B_m|` esitsizligi uzerinden `d = 0 .. k - 1` boyunca geriye dogru tumevarim yapildiginda **her ara turda** (`2 <= t <= k + 1`) sifir bolluk kosullari zorunlu olur:
- `|B_t| = 4t - 6` (her adimda tam `+3` yayilim + `+1` yeni tohum),
- `Psi(B_t) = 4t` (potansiyelde sifir kayip),
- `N(s_{t-1}) n B_t = bos_kume` (her yeni tohum o anki yanmis kumeden tamamen yalitiktir).

### 4.2. Ekstremal `K_{2,3}`-Tup Ailesi `G^*_{4k+2}` ve Analitik Tekillik Kaniti
`TubeVert k = (Fin k x Fin 3) + Fin (k + 2)` uzerinde tanimlanan `zeroSlackTubeGraph k hk` (`G^*_{4k+2}`), `k` adet `3`-elemanli basamak (`R_0, ..., R_{k-1}`) boyunca boylamasina `3` paralel yol (`(r, j) ~ (r + 1, j)`) ve basamaklara tam bagli `k + 2` bagimsiz tohum tepesinden (`a = 0, 1 -> R_0`; `1 <= r <= k - 2` icin `a = r + 1 -> R_r`; `a = k, k + 1 -> R_{k-1}`) olusur. `zeroSlackTubeGraph_b2_exact` teoremi her `k >= 1` icin `b_2(G^*_{4k+2}) = k + 2` esitligini Lean 4'te kanitlar.

**Analitik Tekillik Kaniti (`a_min(4k + 2) = 1`)**:
`4k + 2` tepeli `3`-duzenli `G` cizgesi `k + 2` turda yansin. `odd_half_zero_slack_all_rounds` geregi:
1. `t = 2` sonunda `|B_2| = 2` ve `Psi(B_2) = 8` oldugundan `B_2 = {s_0, s_1}` bagimsiz bir ikilidir (`s_0 !~ s_1`).
2. Her `t` (`2 <= t <= k + 1`) gecisinde `|B_{t+1}| - |B_t| = 4` olabilmesi icin `P_t = propStep(B_t) \ B_t` tam `3` yeni dugum icermeli (`|P_t| = 3`), `s_t` bu kumeden ayrik ve `B_t u P_t` kumesine sifir kenarli olmali (`N(s_t) n B_{t+1} = bos_kume`), ve potansiyelin `Psi(B_t) = 4t` degerinden `Psi(B_t u P_t) = 4t` degerine dusmemesi icin:
   - `P_t` icindeki her dugumun `B_t` icinde **tam 2** komsusu olmali (`3` komsu potansiyeli `-2` dusurur),
   - `P_t` kendi icinde **bagimsiz kume** olmali (`P_t` icindeki tek bir kenar bile potansiyeli en az `-2` dusurur),
   - `B_t` icinden `B_t`'ye disaridan yeni kenar olmadigina gore `B_t`'nin tum disari acilan `Psi(B_t) = 4t` yari-kenarindan `6` tanesi `P_t` tarafindan tuketilir; boylece `P_t`'nin disari kalan `3` yari-kenari disinda onceki katmanlardan yalniz `s_{t-1}` tepesinin `3` yari-kenari serbest kalabilir.
3. Baslangicta `t = 2` icin `B_2 = {s_0, s_1}` yalniz `6` dis yari-kenara sahiptir; `|P_2| = 3` dugumun her biri `B_2` icinde `2` komsuya sahip olacagindan `P_2` icindeki `3` dugumun tamami hem `s_0` hem `s_1` ile komsu olmak zorundadir (`R_0 = P_2`, `{s_0, s_1} x R_0 = K_{2,3}`). Bu noktada `{s_0, s_1}` tamamen doyar (`3` derece), `R_0`'in her dugumunun tam `1` serbest yari-kenari kalir ve yeni tohum `s_2` yalitiktir (`3` serbest yari-kenar).
4. Tumevarimla `2 <= m <= k` adiminda aktif sinir tam olarak `R_{m-2}`'nin `3` tekil serbest yari-kenari ile `s_{m-1}`'in `3` serbest yari-kenarindan (toplam `6` serbest yari-kenar) olusur. `|P_m| = 3` dugumun her birinin bu `6` yari-kenardan `2` farkli komsu almasi gerektiginden ve `s_{m-1}` tek bir tepe oldugundan, `P_m = R_{m-1}` icindeki `3` dugumun her biri `s_{m-1}`'e ve `R_{m-2}`'nin birebir eslesen (`j = 0, 1, 2`) tek bir dugumune baglanmak zorundadir!
5. Son turda (`t = k + 1 -> k + 2`) `|U| = 4` kalan kume `R_{k-1} = P_{k+1}` (`3` dugum) ve `s_{k+1}` (`1` dugum) olup `R_{k-1}` onceki sinirdan `2`'ser derece alir, kalan `1`'er serbest yari-kenar ise `deg(s_{k+1}) = 3` geregi tam olarak `s_{k+1}` tepesine baglanir. Dolayisiyla `G`, etiketleme disinda `G^*_{4k+2}` cizgesine izomorftur (ve baglantili olmak zorundadir).

## 5. `N = 6, 10, 14` Tam Esyapisiz `nauty-geng` Kubik Sayimi (`563` Cizge)

| Mertebe `N = 4k + 2` | Baglantili / Toplam Kubik | `b_2 = k + 2` (Sifir-Bolluk) | `b_2 = k + 3` | `b_2 = k + 4` | Tek `b_2 = k + 2` Tanigi (`graph6`) |
| :---: | :---: | :---: | :---: | :---: | :--- |
| `N = 6` (`k = 1`) | `2 / 2` | `1` (`1` baglantili) | `1` (`EUxo` = `GP(3,1)`) | `0` | `EFz_` (`K_{3,3} = M_6 = G^*_6`) |
| `N = 10` (`k = 2`) | `19 / 21` | `1` (`1` baglantili) | `20` (`18` bagl. + `2` b.siz) | `0` | `I?BeeOwM?` (`G^*_{10}`) |
| `N = 14` (`k = 3`) | `509 / 540` | `1` (`1` baglantili) | `536` (`508` bagl. + `28` b.siz) | `3` (yalniz b.siz) | `M???FBOq@KF?D_B_?` (`G^*_{14}`) |

- `N = 14` mertebesinde `K_{2,3}` iceren diger `99` baglantili kubik cizgenin tamami `b_2 = 6` degerindedir (`K_{2,3}` varligi `b_2 = k + 2` icin gerekli fakat tek basina yeterli degildir).
- `N = 14` mertebesinde `b_2 = 7` olan `3` cizgenin ucu de `3` ayrik bilesenli baglantisiz kubik cizgelerdir (`M?AACGo`QSHOM?KG?`, `M?AACHA`QDF?M?M??`, `M?`@CPCKCQGcK_Cc?`).

## 6. `HasK23 <-> Yanlis-Ikiz` Esdegerligi ve Iki Yeni OEIS Aday Dizisi (`N = 2..18`)

`3`-duzenli basit bir `G` cizgesinde `deg(a) = deg(b) = 3` oldugundan `G`'nin (induklenmis olmasi sart olmayan) bir `K_{2,3}` alt cizgesi icermesi, `a != b` ve `N(a) = N(b)` olan bir **yanlis ikiz (false twin)** tepe ciftinin varligiyla birebir esdegerdir. `nauty-geng` ve C++ bitmask sayimiyla `n = 1..9` (`2n = 2..18` tepe, toplam `45.982` baglantili kubik cizge) icin hesaplanan tam terimler hem yerel OEIS (`392.167` dizi) hem canli `oeis.org` JSON API sorgusunda **0 eslesme** vermistir:

- `OEIS_ADAY: 0, 1, 1, 4, 15, 67, 409, 3370, 35323 | Number of connected K_{2,3}-free (equivalently false-twin-free) cubic simple graphs on 2n vertices (n >= 1) | bootstrap_burning/coi0_prism_mobius_exact_and_tube_verify_20261213.py`
- `OEIS_ADAY: 0, 0, 1, 3, 12, 52, 321, 2720, 29314 | Number of connected twin-free (equivalently {K_{2,3}, diamond}-free) cubic simple graphs on 2n vertices (n >= 1) | bootstrap_burning/coi0_prism_mobius_exact_and_tube_verify_20261213.py`
