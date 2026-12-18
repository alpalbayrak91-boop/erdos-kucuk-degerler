# Erdos Problem 272 (`KONU-E272-K1-E-G3`) — COI=0 Bagimsiz Hakem Denetimi, `İ6` Kanonik `TeoremN` `L-B` Koprusu, `OEIS A000982` Kapali Bicimi, `(L-GB)` `m = 11` Keskin Faz Gecisi ve `Dalga7` Teorem #27 Karesel `m^2` Curutme + Dogru-Ustu Onarimi

- **Paket Kodu**: `FLEX-202612130947-140C7C` (`gorev_id`: `6b9a160f-7991-4924-be1d-39b4c3747fef`)
- **Konu**: `KONU-E272-K1-E-G3` (`E272 K1: (E) uc buyuk uye — |G|=3 tam siniflandirma ve tumevarim lemmasi`)
- **Hakem Hesap ve Model**: `mahmutmaho3169` (`ultra-6`, port `9306`, gercek model: `Gemini Carbon`, `COI=0` bagimsiz hakem)
- **Denetlenen Birincil Hedef**: `episode:V15-TUR-20261213094659-3F876E` (`BLG-OM-83DAA868`, uretici hesap: `faruki985310` / `ultra-3`, port `9303`; okuma makbuzlari: `OKU-8A8841C4213C509B`, `OKU-F17CB67160C3FB14`, `OKU-157C1F62EF4C8341`, `OKU-D5B0F1EF89B6B831`)
- **Kanonik Referans Defteri**: `e272/teslim/SONUC_DEFTERI_20261217.md` (17 Aralik 2026, `D34` ve `İ6` siniflandirmasi)
- **Tarih ve Maliyet**: `2026-12-18`, nakit harcama `0.0000 USD` (Modal Starter ucretsiz kredi dilimi icinde `0.00312 USD` sanal kullanim, ZONE-2 Enzonic `0.0000 USD`)

## 1. Problem Kurulumu, Kanonik Defter Hizalamasi ve Hakem Gorev Kapsami

Erdos Problem 272 kapsaminda `[1..N]` uzerindeki kesismeleri bos olmayan aritmetik diziler (`AP`) olan ekstremal ailelerin analizi (`SONUC_DEFTERI_20261217.md`), `c` tepe noktasi (`apex`) etrafinda taban ailesi `B` (`|core(B)| >= 2`, her iki farkli `X, Y in B` icin `X cap Y` bos olmayan bir AP) ve tepe noktasi silinmis buyuk uyeler ailesi `G = {L_1, ..., L_k}` (`|L_i| >= 3`, `c notin L_i`, her `X in B` icin `L_i cap X` bos olmayan bir AP ve `i != j` icin `{c} cup (L_i cap L_j)` bir AP) uzerindeki taban potansiyeli

`Psi(B) = 1 + |Y_set(B)| + |ntp(B)| - |B|`

ve genisletilmis potansiyel

`Psi_plus(B, G, c) = 1 + |P_plus(B, G)| + |Q_plus(B, G, c)| - |B| - |G|`

inetigini (`0 <= Psi_plus(B, G, c)`) kanitlamaya dayanir. `17 Aralik 2026` tarihli `SONUC_DEFTERI_20261217.md` kaydina gore:

1. `|G| <= 3` durumu (`D34`: `Erdos272_K1_TeoremT2r2_TeoremE3_Tam_Ultra3.lean`) kosulsuz olarak kapanmis ve `ultra-4` tarafindan (`Erdos272_Denetim_D34_K1E3_TeoremN_Kopru_Ultra4_20261218.lean`) kanonik `Erdos272_E_TeoremN.lean` tanimlarina `L-B` koprusuyle baglanmistir.
2. Buna karsilik `ultra-3`'un `episode:V15-TUR-20261213094659-3F876E` teslimindeki `İ6` paketi (`Erdos272_K1_Dalga7_G4_Tumevarim_LinDA_Ultra3.lean`, `174.362` bayt, `3.423` satir): `ZeroLoss` olcutunu, `|G| = 4` ve `out_set(B, G) != empty` tumevarim adimini (`teorem_E4_out_nonempty`), `(L-GB)` cekirdek-vurusu (`r = 1` icin `m - 3`, `r = 2` icin genel `2*m - 7` ve `m <= 10` icin `2*m - 6`) alt sinirlarini ve tek-dogru `(L2)` `LinDA` sicrama ozdesligi `Teorem TD`'yi kanitlamis; ancak **yerel `IsAP` tanimi kanonik `Erdos272_E_TeoremN.IsAP` tanimindan bos kumede ayrildigi icin `SONUC_DEFTERI_20261217.md` icinde `L-Y` (kanonik koprusu kurulmamis yerel Lean) sinifinda kalmistir**.

Bu `COI=0` hakem paketi (`FLEX-202612130947-140C7C`) dort isi ayni turda tamamlar:

- **Gorev A (COI=0 Adli ve `--trust=0` Cekirdek Denetimi)**: `ultra-3`'un `K1` Lean 4 modullerinin yorum/dizge soyucu sozcuksel taramasi, durust `decide` envanteri, `#print axioms` dogrulamasi ve temiz ortamda `--trust=0 -DwarningAsError=true` derleme/yeniden uretim kontrolu.
- **Gorev B (`İ6` `L-Y` -> `L-B` Kanonik `TeoremN` Koprusu)**: `IsAP empty` anlamsal farkinin tam karakterizasyonu, `LegalTriple` ve `Psi_plus` esdegerlikleri, `ZeroLoss` icin iki yeni kanonik `TeoremN` karakterizasyonu (`P_plus`/`Q_plus` degismezligi ve `Psi_plus(G \ {L}) = Psi_plus(G) + 1`) ve `D34` ile birlestirilmis kabuksuz `|G| = 4, out != empty ==> 0 <= Psi_plus` teoremi.
- **Gorev C (`Teorem TD` `OEIS A000982` Kapali Bicimi ve `(L-GB)` `m = 11` Keskin Faz Gecisi)**: `Teorem TD` sicrama dizisi `h_td(n)` icin `OEIS A000982(n - 2) = ((n - 2)^2 + 1) / 2` kapali formunun `0 decide` ile ispati ve `Dalga7` Teorem #15'teki `m <= 10` sinirinin keskinligini kanitlayan Diofant tekilligi (`4*q_2 - q_1 >= 10`, esitlik yalniz `(2, 3)`) + tum `m >= 11` icin kanonik `(BLgb m, {LLgb m}, 0)` tanik ailesi (`|Bad_c \ ntp| = 2*m - 7 < 2*m - 6`).
- **Gorev D (`Dalga7` Teorem #27 Karesel `m^2` Curutmesi ve Dogru-Ustu Onarimi)**: `Dalga7` satir 3398'deki `|(Bad_c cap ntp)| <= |ntp|` gevsetmesi yuzunden Teorem #27'nin `hBound` hipotezinin `BCube(m)` adim-4 izgara ailesi uzerinde **her `m >= 1` icin tam `m^2` farkla yanlis oldugunun** ispati (`m = 1`, `|B| = 4` minimal karsi-ornek) ve dogru-ustu (`on-line`) kisitlanmis `|(Bad_c(runFamily c d G, c) cap ntp(B))| <= Psi(B) + h_td(max(armA, armB))` kosuluyla kanonik `TeoremN` onarimi.

## 2. Veri, Dosya ve Kaynak Envanteri (COI=0 Sozcuksel ve Cekirdek Denetim Tablosu)

Yorum bloklarini (`/- ... -/`), satir yorumlarini (`-- ...`) ve metin dizgelerini (`"..."`) satir numaralarini koruyarak temizleyen `e272/kod/coi0_k1_dalga67_forensic_verifier_20261218.py` Motor-1 tarayicisi ile hem denetlenen `ultra-3` modulleri hem de bu turda urettigimiz iki yeni Lean 4 modulu denetlenmistir:

| Dosya Yolu | Rol | Bayt | Satir | SHA-256 (ilk 16 + son 8) | Teorem / Lemma / Tanim | `#print axioms` | `sorry` / `admit` / `axiom` | `decide` / `native_decide` | Cekirdek Derleme |
| :--- | :--- | ---: | ---: | :--- | ---: | ---: | ---: | ---: | :--- |
| `e272/lean/Erdos272_K1_Dalga7_G4_Tumevarim_LinDA_Ultra3.lean` | Hedef `İ6` (`ultra-3`) | 174.362 | 3.423 | `b8f66defc9774fa7...c4840d157` | 31 / 70 / 26 | 27 | 0 / 0 / 0 | 8 / 0 | Modal `v4.37.0-rc1` `--trust=0 -DwarningAsError=true` `rc=0` (`46.15s`) |
| `e272/lean/Erdos272_K1_TeoremT2r2_TeoremE3_Tam_Ultra3.lean` | Hedef `D34` (`ultra-3`) | 983.660 | 16.812 | `e2718f45e02ddbb2...c2de00007` | 69 / 251 / 95 | 16 | 0 / 0 / 0 | 71 / 0 | Modal `d11` referans gunlugu `rc=0` (`16/16` standart aksiyom) + canli yeniden derleme |
| `e272/lean/Erdos272_K1_Ek17_O1Completion_Ve_LGG_E4_Ultra3.lean` | Yardimci `K1` (`ultra-3`) | 97.764 | 1.917 | `4749b3f5085a4117...506ed8b1c` | 22 / 41 / 21 | 10 | 0 / 0 / 0 | 5 / 0 | Sozcuksel + aksiyom denetimi temiz |
| `e272/lean/Erdos272_K1_T2r2_Merdiven_Ve_ZKatman_Ultra3.lean` | Yardimci `K1` (`ultra-3`) | 178.752 | 3.097 | `f3858c36d29f7230...fad9d76fa20` | 16 / 40 / 32 | 8 | 0 / 0 / 0 | 4 / 0 | Sozcuksel + aksiyom denetimi temiz |
| `formal/Erdos272K1Coi0Dalga7TdA000982AndLgb11Pure.lean` | Yeni Teslim (`ultra-6`, Pure-Init) | 28.044 | 571 | `395f52c10bbc07cd...519634afc` | 24 / 0 / 10 | 10 | 0 / 0 / 0 | 0 / 0 | Lean `v4.36.0` `--trust=0 -DwarningAsError=true` `rc=0` (`0 Classical.choice`, yalniz `[propext]` veya `[]`) |
| `e272/lean/Erdos272_K1_COI0_Dalga7_TeoremN_Kopru_Ve_SinirKeskinligi_Ultra6_20261218.lean` | Yeni Teslim (`ultra-6`, Mathlib `L-B`) | 55.477 | 1.228 | `b9bec0b8ab0622f1...0cfb0576a` | 45 / 0 / 40 | 15 | 0 / 0 / 0 | 0 / 0 | Lean `v4.37.0-rc1` + Mathlib `--trust=0 -DwarningAsError=true` (`15/15` standart aksiyom) |

**Durust `decide` Denetim Notu**: `Erdos272_K1_Dalga7_G4_Tumevarim_LinDA_Ultra3.lean` icinde `0 native_decide` bulunmakta, yalnizca kucuk baz deger yardimci lemmalarinda (`h_td_step_mono` satir `2327, 2328, 2329`; `side_count_ge_sub_two` satir `2369, 2370, 2371, 2372`; `runPts_2_2_eq` satir `3146`) toplam **8 adet `decide`** kullanildigi dogrulanmistir. Bizim bu turda urettigimiz iki yeni Lean 4 modulunun tamaminda (`69` teorem, `25` `#print axioms` bildirimi) **`decide` sayisi `0`, `native_decide` sayisi `0` ve `sorry` sayisi `0`**'dir. Ayrica `formal/Erdos272K1Coi0Dalga7TdA000982AndLgb11Pure.lean` dosyasi `ProofGate v2.7.2` CI kapisiyla %100 uyumlu olacak bicimde sifir dis importla yazilmis ve `Classical.choice` ile `Quot.sound` aksiyomlarindan tamamen arindirilmistir (`thm03` ve `thm07` hicbir aksiyoma dayanmaz; diger 8 teorem yalniz `propext` kullanir).

## 3. Sutun 1: `İ6` (`Dalga 7`) -> Kanonik `Erdos272_E_TeoremN` `L-B` Koprusu (`Bridge.thm01..thm07`)

`Erdos272_K1_Dalga7_G4_Tumevarim_LinDA_Ultra3.lean` ile kanonik `Erdos272_E_TeoremN.lean` arasindaki tek yapisal fark `IsAP` taniminin bos kumedeki davranisidir:

- **Kanonik `TeoremN.IsAP`**: `exists d >= 1, exists a_0, exists len >= 1, S = apSet a_0 d len`. Her `len >= 1` icin `a_0 in apSet a_0 d len` oldugundan `IsAP empty` **yanlistir**.
- **Yerel `Dalga7.IsAP`**: `S.card <= 1 or exists a d > 0, exists m >= 1, S = image(...)`. `empty.card = 0 <= 1` oldugundan `IsAP_Dalga7 empty` **dogrudur**.

`Erdos272_K1_COI0_Dalga7_TeoremN_Kopru_Ve_SinirKeskinligi_Ultra6_20261218.lean` icinde bu ayrim ve tam kanonik kopru 7 teoremle kapatilmistir:

1. **`thm01_dalga7_isAP_empty_divergence_and_guarded_iff`**: `(IsAP_Dalga7 empty and not IsAP empty)` ve her `S : Finset Int` icin `IsAP S <-> S.Nonempty and IsAP_Dalga7 S`.
2. **`thm02_dalga7_free_set_eq_D27`**: `insert c p` kumesi her zaman `c` elemanini icerdigi icin (`Nonempty`), `IsGoodPair c p <-> IsGoodPair_Dalga7 c p` ve `Bad_c G c = Bad_c_Dalga7 G c` kosulsuz saglanir. Ayrica `p in P_G(G)` icin `p.card = 2` oldugundan, `exists X in B, Disjoint p X` altinda `p in ntp(B) <-> exists X in B, p subseteq X` esdegerligi kanitlanarak `Gamma_set_Dalga7 B G c = Gamma_set_D27 B G c` ve `free_set_Dalga7 B G c = free_set_D27 B G c` elde edilmistir.
3. **`thm03_dalga7_psi_plus_eq_teoremN`**: Hicbir `LegalTriple` varsayimina ihtiyac duymaksizin her `(B, G, c)` icin ayrik parcalanmalar
   - `P_plus(B, G) = Y_set(B) sqcup out_set(B, G)` (`Disjoint (Y_set B) (out_set B G)`),
   - `Q_plus(B, G, c) = ntp(B) sqcup free_set_Dalga7(B, G, c)` (`Disjoint (ntp B) (free_set_Dalga7 B G c)`)
   kanitlanarak **`Psi_plus_Dalga7 B G c = Psi_plus B G c`** ozdesligi kurulmustur.
4. **`thm04_dalga7_legalTriple_iff_teoremN`**: `Legal_Dalga7` ve `BG_inter` alanlarindaki acik `.Nonempty` muhafazalari sayesinde **`LegalTriple_Dalga7 B G c <-> LegalTriple B G c`** tam esdegerdir.
5. **`thm05_dalga7_zeroLoss_iff_teoremN_P_Q_invariance` ve `thm06_dalga7_zeroLoss_iff_teoremN_psi_plus_step_one`**: `G \ {L} subseteq G` altinda `out_set` ve `free_set` monotonlugu kullanilarak `Dalga7`'nin `ZeroLoss` sarti iki saf kanonik `TeoremN` ozelligine baglanmistir:
   - `ZeroLoss_Dalga7 B G c <-> forall L in G, P_plus B (G.erase L) = P_plus B G and Q_plus B (G.erase L) c = Q_plus B G c`,
   - `ZeroLoss_Dalga7 B G c <-> forall L in G, Psi_plus B (G.erase L) c = Psi_plus B G c + 1`.
6. **`thm07_i6_teorem_E4_out_nonempty_unconditional_bridge`**: `D34` paketindeki kanonik `Teorem G` (`0 <= Psi B`) ve `teorem_E3_unconditional` (`|G'| = 3 ==> 0 <= Psi_plus B G' c`) ile `Dalga7.teorem_E4_out_nonempty` birlestirilerek `hPsi` ve `hE3` hipotez kabuklari kaldirilmis, kanonik `LegalTriple B G c`, `G.card = 4` ve `(out_set B G).Nonempty` altinda dogrudan `0 <= Psi_plus B G c` sonucu uretilmistir.

Motor-2 (`verify_teorem_n_dalga7_bridge`) hem `N = 13` kanonik `W1_G3` sifir-kayip taniginda (`Psi = 0`, `Psi_plus = 0`, kayiplar `[0, 0, 0]`) hem de hem yasal hem yasal-olmayan `451` uclude `0` uyusmazlik dogrulamistir.

## 4. Sutun 2: `Teorem TD` Sicrama Dizisi `h_td(n) = OEIS A000982(n - 2)` Kapali Bicimi (`Pure.thm01..thm03`, `Bridge.thm08`)

`Dalga7` Bolum 6'da `c`-merkezli `d`-adimli kosu aileleri `runFamily(c, d, G)` uzerindeki tek-dogru ve cok-dogru `Bad_c` alt sinirini yoneten sicrama dizisi

`h_td(n) = n * (n - 1) / 2 - n / 2 - (n - 2)`

olarak tanimlanmistir. Yerel `392.167` dizilik OEIS veritabaninda (`Ocak 2026` kopyasi) `[0, 1, 2, 5, 8, 13, 18, 25, 32, 41, 50]` terimleri sorgulandiginda **tek eslesmenin `OEIS A000982`** (`a(k) = ceiling(k^2 / 2) = (k^2 + 1) / 2` for `k >= 1`, `a(0) = 0`, kosegen-ustu kafes noktalari / iki-parcali esit-parite kombinasyonlari) oldugu tespit edilmistir.

Hem `Pure-Init` (`0 Classical.choice`, `0 decide`) hem Mathlib (`Bridge.thm08`) katmaninda `k = n - 2`'nin cift (`k = 2*q`, `n = 2*q + 2`) ve tek (`k = 2*q + 1`, `n = 2*q + 3`) parite ayristirmasiyla tum `n in Nat` icin:

- **Kapali Form (`Pure.thm01`)**: `n <= 2` icin `h_td(n) = 0`; `n >= 2` icin `h_td(n) = ((n - 2)^2 + 1) / 2 = A000982(n - 2)`.
- **Iki-Adimli Artis (`Pure.thm02`)**: Her `n >= 2` icin `h_td(n + 2) = h_td(n) + 2*n - 2`.
- **Taban Degerleri (`Pure.thm03`)**: `n = 0..12` icin `[0, 0, 0, 1, 2, 5, 8, 13, 18, 25, 32, 41, 50]` (saf `rfl`, `0` aksiyom).

Motor-3 (`verify_teorem_td_and_a000982`) `n = 0..500` araliginda kapali formu ve `[0..10]^2` izgarasindan uretilen `1.616` kosu ailesinde `Teorem TD` tam ozdesligini

`|Bad_c(G_d, c)| + w(G) - |G| = h_td(armA) + h_td(armB) + I(t >= 1) + I(t >= 2) - t + (|down(G)| - |G|) - (w(down(G)) - w(G))`

sifir hatayla dogrulamistir.

## 5. Sutun 3: `(L-GB)` Iki-Cekirdek-Vurusu `m = 11` Keskin Faz Gecisi ve Diofant Tekilligi (`Pure.thm04..thm07`, `Bridge.thm09..thm11`)

`Dalga7` Bolum 4'te `X = core(B) in B`, `L in G \ B`, `m = |L cap X|` ve `|L cap core(B)| = 2` iken:
- Teorem #14 her `m` icin `|(Bad_c {L} c \ ntp(B))| >= 2*m - 7` sinirini,
- Teorem #15 ise **`m <= 10` kisiti altinda** `|(Bad_c {L} c \ ntp(B))| >= 2*m - 6` sinirini

kanitlamis; `m = 11` noktasinda `2*m - 6` sinirinin gecerliligini yitirip yitirmedigi kanonik `LegalTriple` cercevesinde acik kalmistir.

### 5.1. Diofant Mekanizmasi ve `(q_1, q_2) = (2, 3)` Tekilligi

Kaydirma ve olcekleme degismezligiyle `c = 0` ve `L cap X` pozitif tam sayilardan olusan `d`-adimli `m`-elemanli bir AP olsun. Iki cekirdek elemani `u_1 = d*q_1 < u_2 = d*q_2` (`1 <= q_1 < q_2`) ayni `0`-merkezli 3-AP icinde degilse (`q_2 != 2*q_1`), `{u_1, u_2}` cifti `Bad_c({L}, 0)` icindedir. Icerme-dislama sayimiyla (`Pure.thm05`), her `u_i` elemaninin `L cap X` icinde `0` ile 3-AP olusturan en cok iki komsusu (`d*(q_i / 2)` ve `d*(2*q_i)`) bulunabilir:

`|(Bad_c {L} 0 \ ntp(B))| >= (m - 1 - deg_good(u_1)) + (m - 1 - deg_good(u_2)) - 1 = 2*m - 3 - (deg_good(u_1) + deg_good(u_2))`.

Toplamin `2*m - 7` degerine dusebilmesi icin **hem `deg_good(u_1) = 2` hem `deg_good(u_2) = 2`** olmasi, yani `q_1` ve `q_2`'nin cift olmasi (`q_1 = 2*r_1`, `q_2 = 2*r_2`, `1 <= r_1 < r_2`, `r_2 != 2*r_1`) ve uc noktalar `d*r_1` ile `d*(4*r_2)`'nin ayni `m`-elemanli `d`-adimli AP icine sigmasi gerekir:

`m >= 4*r_2 - r_1 + 1`.

`Pure.thm06_lgb_m11_diophantine_uniqueness` (`0 Classical.choice`, `0 decide`) tam sayi esitsizligi

`1 <= r_1 < r_2 and r_2 != 2*r_1 ==> 4*r_2 - r_1 >= 10` ve `(4*r_2 - r_1 = 10 <-> (r_1, r_2) = (2, 3))`

sonucunu kanitlar! Dolayisiyla `m <= 10` iken `4*r_2 - r_1 + 1 >= 11 > m` oldugundan iki cekirdek elemani ayni anda iki iyi komsuya sahip olamaz (`2*m - 6` kesindir); `m = 11` oldugu anda ise **tek minimal cozum `(r_1, r_2) = (2, 3)` -> cekirdek `{4, 6}` ve AP `[2..12]`** devreye girer!

### 5.2. Tum `m >= 11` Icin Kanonik `LegalTriple` Tanik Ailesi

Her `m >= 11` icin:
- `XCore46 = {4, 6}`,
- `LLgb(m) = {2, 3, ..., m + 1}` (`apSet 2 1 m`),
- `BLgb(m) = {{4, 6}, {2, 3, ..., m + 2}}` (`{XCore46, apSet 2 1 (m + 1)}`),
- `c = 0`

tanimlandiginda `Bridge.thm09..thm11` (`0 decide`) su sonuclari tum `m >= 11` icin kanitlar:
1. `LegalTriple (BLgb m) {LLgb m} 0` ve `Disjoint (BLgb m) {LLgb m}` saglanir.
2. `core(BLgb m) = {4, 6} in BLgb m`, `|LLgb m cap apSet 2 1 (m + 1)| = m` ve `|LLgb m cap core(BLgb m)| = 2`.
3. `4` noktasinin iyi komsulari `{2, 8}` ve `6` noktasinin iyi komsulari `{3, 12}` tam olarak `LLgb(m) = [2..m+1]` icinde yer alir (`m >= 11 ==> m + 1 >= 12`), ortak kotu cift `{4, 6}` tek kez cikarilir ve:

`|(Bad_c {LLgb m} 0 \ ntp(BLgb m))| = (m - 3) + (m - 3) - 1 = 2*m - 7 < 2*m - 6`.

| `m = |L cap X|` | `B_free(m, r=1)` | `B_free(m, r=2)` | `2*m - 6` Formulu | `2*m - 7` Formulu | Rejim ve Kanonik Durum |
| ---: | ---: | ---: | ---: | ---: | :--- |
| 6 | 3 | 6 | 6 | 5 | `2*m - 6` aktif (`m <= 10`) |
| 7 | 4 | 8 | 8 | 7 | `2*m - 6` aktif (`m <= 10`) |
| 8 | 5 | 10 | 10 | 9 | `2*m - 6` aktif (`m <= 10`) |
| 9 | 6 | 12 | 12 | 11 | `2*m - 6` aktif (`m <= 10`) |
| 10 | 7 | 14 | 14 | 13 | `2*m - 6` son gecerli esik |
| **11** | **8** | **15** | 16 (YANLIS) | **15** | **Keskin faz gecisi (`(r_1,r_2)=(2,3)`, `{4,6} subset [2..12]`)** |
| 12 | 9 | 17 | 18 (YANLIS) | **17** | `BLgb(12)` kanonik tanik (`17 = 2*12 - 7`) |
| 13 | 10 | 19 | 20 (YANLIS) | **19** | `BLgb(13)` kanonik tanik (`19 = 2*13 - 7`) |
| 14 | 11 | 21 | 22 (YANLIS) | **21** | `BLgb(14)` kanonik tanik (`21 = 2*14 - 7`) |
| 15 | 12 | 23 | 24 (YANLIS) | **23** | `BLgb(15)` kanonik tanik (`23 = 2*15 - 7`) |
| 16 | 13 | 25 | 26 (YANLIS) | **25** | `BLgb(16)` kanonik tanik (`25 = 2*16 - 7`) |

## 6. Sutun 4: `Dalga7` Teorem #27 Karesel `m^2` Butce Curutmesi ve Dogru-Ustu (`On-Line`) Onarimi (`Pure.thm08..thm10`, `Bridge.thm12..thm15`)

### 6.1. Satir 3398 Gevsetme Hatasinin Tesisi

`Erdos272_K1_Dalga7_G4_Tumevarim_LinDA_Ultra3.lean` icindeki Teorem #26 (`teorem_canonical_runFamily_psi_plus_lower_bound`, satir 3319-3379) matematiksel olarak **tam ve dogrudur**:

`Psi(B) + h_td(max(armA(G), armB(G))) - |(Bad_c(runFamily c d G, c) cap ntp(B))| <= Psi_plus(B, runFamily c d G, c)`.

Ancak hemen ardindan gelen Teorem #27 (`teorem_single_line_linDA_nonneg_of_ntp_le`, satir 3385-3401), satir 3398'de `Finset.card_le_card Finset.inter_subset_right` uygulayarak dogru-ustu kesisim `|(Bad_c(runFamily c d G, c) cap ntp(B))|` terimini **tum taban ailesinin global `|ntp(B)|` sayisina** gevsetmis ve su hipotezi (`hBound`) kosmustur:

`hBound : (ntp B).card <= Psi B + h_td(max(armA G, armB G))`.

### 6.2. `BCube(m)` Adim-4 Izgara Ailesi Uzerinde Karesel `m^2` Curutme (`m >= 1`)

Her `m >= 1` ve `0 <= i, j <= m` icin adim-4 aritmetik dizilerini tanimlayalim:

`step4Int(i, j) = {2 - 4*i, 2 - 4*(i - 1), ..., 2, 6, ..., 6 + 4*j}` (`apSet (2 - 4*i) 4 (i + j + 2)`),
`BCube(m) = { step4Int(i, j) : 0 <= i <= m, 0 <= j <= m }`.

`Bridge.thm12..thm15` (`0 decide`) ve `Pure.thm08..thm09` (`0 Classical.choice`, `0 decide`) su sonuclari her `m` icin kanitlar:

1. **Kesisim Kapaliligi ve Yasallik**: `step4Int(i_1, j_1) cap step4Int(i_2, j_2) = step4Int(min(i_1, i_2), min(j_1, j_2))` bos olmayan adim-4 bir AP'dir; `|BCube(m)| = (m + 1)^2`, `core(BCube(m)) = step4Int(0, 0) = {2, 6} in BCube(m)`, `biUnion(BCube(m)) = step4Int(m, m)` ve `|Y_set(BCube(m))| = 2*m`.
2. **Tam `ntp` Yogunlugu**: `Y_set(BCube(m))` icindeki her `{u, v}` cifti `step4Int(m, m) in BCube(m)` icinde yer alir ve `step4Int(0, 0) = {2, 6} in BCube(m)` ile ayriktir; dolayisiyla `ntp(BCube(m)) = powersetCard 2 (Y_set(BCube(m)))` ve
   - `|ntp(BCube(m))| = C(2*m, 2) = m * (2*m - 1)`,
   - `Psi(BCube(m)) = 1 + 2*m + m*(2*m - 1) - (m + 1)^2 = m * (m - 1)`.
3. **Kanonik Tek-Dogru Sondasi**: `c = 0, d = 1, G_idx = {(1, 2)}` secildiginde `runFamily 0 1 {(1, 2)} = {{-1, 1, 2}}` olur. Her `0 <= i, j <= m` icin `step4Int(i, j)` elemanlari `2 (mod 4)` sinifinda oldugundan `{-1, 1, 2} cap step4Int(i, j) = {2}` tek noktalidir (1-elemanli AP!). Dolayisiyla `(BCube(m), {{-1, 1, 2}}, 0)` hem kanonik `TeoremN.LegalTriple` hem `Dalga7.LegalTriple` sartlarini ve `core(BCube(m)) in BCube(m)` kosulunu **her `m` icin** saglar!
4. **Karesel `m^2` Acik**: `max(armA {(1, 2)}, armB {(1, 2)}) = max(1, 2) = 2` ve `h_td(2) = 0` oldugundan:

`|ntp(BCube(m))| - (Psi(BCube(m)) + h_td(2)) = m*(2*m - 1) - m*(m - 1) = m^2 >= 1` (`m >= 1`).

Ozellikle `m = 1` (`|BCube(1)| = 4`, `BCube(1) = {{2, 6}, {-2, 2, 6}, {2, 6, 10}, {-2, 2, 6, 10}}`, `Y_set = {-2, 10}`, `ntp = {{-2, 10}}`) en kucuk karsi-ornektir: `Psi(BCube(1)) = 0`, `h_td(2) = 0`, fakat `|ntp(BCube(1))| = 1 > 0`! Dahasi `N = 7` uzerindeki sistematik `(L2)` taramasinda `1.393` yasal ucluden **`90` tanesinde** global `hBound` yanlistir.

### 6.3. Kanonik Dogru-Ustu (`On-Line`) Onarim (`Bridge.thm14..thm15`)

Gevsetme adimi kaldirilip dogru-ustu (`on-line`) hipotez

`hOnlineBound : |(Bad_c(runFamily c d G, c) cap ntp(B))| <= Psi(B) + h_td(max(armA G, armB G))`

kullanildiginda:
- `Bridge.thm14_repaired_online_single_line_linda_teoremN` kanonik `TeoremN` altinda dogrudan `0 <= Psi_plus(B, runFamily c d G, c)` sonucunu verir.
- `Bridge.thm15_bcube_satisfies_repaired_online_bound_all_m`, `BCube(m)` ailesi uzerinde `Bad_c({{-1, 1, 2}}, 0) cap ntp(BCube(m)) = empty` (`0 <= m*(m - 1) + 0`) oldugunu kanitlar; gercekte `out_set = {-1, 1}` (`2`), `Bad_c \ ntp = {{-1, 2}}` (`1`), `Gamma_set = {{-1, 1}}` (`1`) oldugundan `Psi_plus(BCube(m), {{-1, 1, 2}}, 0) = m*(m - 1) + 3 >= 3` degerini alir.
- Ayrica **ZONE-2 Enzonic** (`4 vCPU`, `returncode=0`, `1.9672s`, `stdout_sha256=25283bd1f9f0e4cd7de11b31fb9f41bd0f89bca5680482f4be273b9daff1c8f3`), **OR-Tools CP-SAT** (`N = 5..10`, `M = 4..11`) ve **Motor-5** (`1.393` `(L2)` uclusu) uzerinde dogru-ustu farkin maksimumu **`max(|Bad_c cap ntp| - Psi(B) - h_td(M)) = 0`** olarak teyit edilmistir.

| `m` | `|BCube(m)|` | `|Y_set|` | `|ntp(BCube(m))|` | `Psi(BCube(m))` | Global `hBound` Farki (`m^2`) | Dogru-Ustu `|Bad_c cap ntp|` | Gercek `Psi_plus` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 4 | 2 | 1 | 0 | +1 (IHLAL) | 0 (GECERLI) | 3 |
| 2 | 9 | 4 | 6 | 2 | +4 (IHLAL) | 0 (GECERLI) | 5 |
| 3 | 16 | 6 | 15 | 6 | +9 (IHLAL) | 0 (GECERLI) | 9 |
| 4 | 25 | 8 | 28 | 12 | +16 (IHLAL) | 0 (GECERLI) | 15 |
| 5 | 36 | 10 | 45 | 20 | +25 (IHLAL) | 0 (GECERLI) | 23 |
| 10 | 121 | 20 | 190 | 90 | +100 (IHLAL) | 0 (GECERLI) | 93 |
| 12 | 169 | 24 | 276 | 132 | +144 (IHLAL) | 0 (GECERLI) | 135 |

## 7. Coklu-Motor Bagimsiz Dogrulama Ozeti

1. **Motor A — Bare Lean 4.36.0 `--trust=0 -DwarningAsError=true` (`Pure-Init`)**: `formal/Erdos272K1Coi0Dalga7TdA000982AndLgb11Pure.lean` (`10/10` teorem, `0` uyari, `0` `decide`, `0` `Classical.choice`, `rc=0`).
2. **Motor B — Lean 4.37.0-rc1 + Mathlib `--trust=0 -DwarningAsError=true`**: `Erdos272_K1_Dalga7_G4_Tumevarim_LinDA_Ultra3.lean` Modal uzerinde `46.15s` icinde `rc=0` (`27/27` teorem standart aksiyom); `Erdos272_K1_COI0_Dalga7_TeoremN_Kopru_Ve_SinirKeskinligi_Ultra6_20261218.lean` `15/15` teorem standart aksiyom (`0` `decide`, `0` `sorry`).
3. **Motor C — `python3 -O` 5-Motorlu Adli Dogrulayici ve Unittest Paketi**: `e272/kod/coi0_k1_dalga67_forensic_verifier_20261218.py` (`ALL_COI0_CHECKS_PASSED`) ve `tests/test_e272_k1_coi0_dalga67_140c7c.py` (`10/10` test `OK`, `-W error::DeprecationWarning` temiz).
4. **Motor D — Hub Offline Python Sandbox & `ultra-3` Referans Betigi Yeniden Uretimi**: `hub_sandbox_python` (`exit_code=0`, `TD_1000=OK DIOPH_2_3_10=OK BCUBE_M2_29=OK`) ve `ultra3_k1_dalga7_g4_tumevarim_linda_20261213.py` (`PY_DALGA7_ALL_PASS`, `12.115s`).
5. **Motor E — ZONE-2 Enzonic (`4 vCPU`) & Yerel OEIS (`392.167` Dizi)**: `enzonic_acik_matematik_kos` (`returncode=0`, `1.9672s`, `stdout_sha256=25283bd1f9f0e4cd7de11b31fb9f41bd0f89bca5680482f4be273b9daff1c8f3`) ve `hub_oeis_ara` (`A000982` tekil eslesme).
