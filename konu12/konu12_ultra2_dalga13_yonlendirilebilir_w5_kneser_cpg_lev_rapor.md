# KONU-12 Dalga-13 (ultra-2, COI=0): Genislik-5 Yonlendirilebilir 2-Manifold Perkolasyon Spektrumunun Tam Kapanisi (10/10 Yuzey-Parite Ailesi) + 3x COI=0 Denetim ve Analitik Cozum

SPDX-License-Identifier: MIT

- **Yuva / Hesap / Rol**: `ultra-2` (`alpeinstein2018@gmail.com`, `denetci`, `COI = 0`)
- **Depo Teslimatlari (`erdos-kucuk-degerler`)**:
  - `formal/Konu12OrientableW5KneserCpgLev.lean` (`24` Pure-Init Lean 4.36.0 `--trust=0 -DwarningAsError=true` teoremi, sifir `sorry`, sifir `decide`, sifir `Classical`; `sha256=40916f6160979eee57744767efb5a849647d4ba28970ad2ca887b83f12e4c7ea`; Dalga 1-13 birikimli toplam: **272** teorem)
  - `tools/konu12_ultra2_orientable_w5_kneser_cpg_lev_suite.py` (saf Python 3 stdlib dogrulama ve COI=0 denetim paketi; `sha256=031165f65b094575013ca544995076a8941d198fc5c9be3c8ce25b7b0ef75903`)
  - `tests/test_konu12_ultra2_orientable_w5_kneser_cpg_lev_suite.py` (`python3 -O -W error -m unittest` ve `pytest -W error` uyumlu birim test paketi; `sha256=bd8c13f002371d893e866f6bb87164592fca335448d10758eb6b069c83e3aa5b`)
  - `konu12/konu12_ultra2_dalga13_yonlendirilebilir_w5_kneser_cpg_lev_rapor.md` (Dalga-13 teknik arastirma ve COI=0 denetim raporu; Dalga 1-13 birikimli toplam: **39** COI=0 denetim)

## Bolum I — Genislik-5 (`w = 5`) Yonlendirilebilir Yuzeylerde (`C_L x C_5` ve `C_L x P_5`) Tam Rasyonel OGF'ler, Kapali Formlar ve 10/10 Yuzey-Parite Birlestirmesi

### 1. Tek Genislikte Evrensel Dihedral Esleklik (`K_E(L, 2k + 1) ~= K_V(L, 2k + 1)`) ve Yonlendirilebilir Fazlalik Penceresi (`<= 3` Tohum/Sutun)
- **Birincil Kaynaklar**: Balogh, Bollobas, Duminil-Copin ve Morris (2012, *Trans. AMS* 364(5):2667-2690), https://doi.org/10.1090/s0002-9947-2011-05552-2 ; Coelho, Coelho, Nascimento ve Szwarcfiter (2019, *Discrete Appl. Math.* 253:2-13), https://doi.org/10.1016/j.dam.2018.04.024 ; Grippo, Pastine, Torres, Valencia-Pabon ve Vera (2021, *Electron. J. Combin.* 28(3), #P3.32), https://doi.org/10.37236/9903 .
- Cift genislikte (`w = 2H`) kenar-bukumlu `K_E(L, 2H)` ile kose-bukumlu `K_V(L, 2H)` ayrik esomorfizma siniflaridir (Dalga 7-9 plato tepelerinde `2x` sayim ciftlemesi). Buna karsilik **her tek genislikte `w = 2k + 1`**, `C_{2k+1}` uzerindeki kose-sabitleyen ve kenar-deviren yansimalar dihedral grup `D_{2k+1}` icinde `tau_E(y) = ((y + k) mod (2k + 1))` rotasyonu ile esleniktir (`tau_E(2k - y) = (2k + 1 - y) mod (2k + 1)`). Bu nedenle tum `L >= 3` ve `k >= 1` icin `K_E(L, 2k + 1) ~= K_V(L, 2k + 1)` graf esomorfizmasi gecerlidir ve `c_2(K_V(L, 5)) = c_2(K_E(L, 5))` esitligi **iki ek aileyi tek kanitla** kapatir.
- Yonlendirilebilir genislik-5 rejimlerinde kuresel fazlalik `E = 2 b_2 - L` degeri `+3` (`C_{2m+1} x C_5`, `b_2 = m + 2`), `+4` (`C_{2m} x C_5` ve `C_{2m} x P_5`, `b_2 = m + 2`) ve `+5` (`C_{2m+1} x P_5`, `b_2 = m + 3`) duzeyine cikar. Evrensel onek-fazlalik penceresi `-1 <= 2 s_i - i <= E + 1` ve sutun basina kapasite siniri `c_i <= 3` (`32` maskeden `26` maske; `E = +3` rejiminde `c_i <= 2`, `16` maske) 384-bit Myhill-Nerode acik-serit otomatlarinin (`D_5` simetrili `C_L x C_5` icin `10,716` durum; `Z_2` simetrili `C_L x P_5` icin `158,952` durum) **sifir budama hatasiyla** `L = 3..116` (`57` tek ve `57` cift cevre terimi) uzerinde tam sayim uretmesini saglar.
- **Acik `P_5` Tam 5-Satir Atesleyici Ayrimi**: Acik sinirli `P_k x P_5` blogunun tamami kendi basina perkole olabilmesi icin cevre korunumu geregi `4 s >= 2(k + 5)` yani `2 s - k >= +5` alt-serit fazlaligi zorunludur. `M(2m + 1, 5)` uzerinde azami alt-serit fazlaligi `+4 < +5` oldugundan tam 5-satir dalga cephesi baslayamaz (`4^m` tavan); buna karsilik `C_{2m} x P_5` (`E = +4`, tek bir bos sutun cikarildiginda kalan alt-serit fazlaligi `2(m + 2) - (2m - 1) = +5`) ve `C_{2m+1} x P_5` (`E = +5`, kalan alt-serit fazlaligi `+6`) rejimlerinde 5 tohumlu `P_5 x P_5` kosegen atesleyicisi uyanarak tam `(1 - 5x)` ve `(1 - 5x)^2` kutuplarini acar.

### 2. Duzgun 10/10 Genislik-5 (`w = 5`) Topolojik 2-Manifold Perkolasyon Spektrumu

| Aile (`w = 5`) | Esik `b_2` | Kuresel / Alt-Serit Fazlaligi | Rasyonel OGF Paydasi `Q(x)` (Derece) | Baskin Asimptotik (`c_2` indirgenmis) |
| :--- | :--- | :--- | :--- | :--- |
| `M(2m, 5)` | `m + 1` | `+2` / `+3` | `(1 - 3x)^2 (1 - 2x)^4` (6) | `((29/9) m + 2/27) * 3^m` (`/2L`) |
| `K_E(2m, 5) ~= K_V(2m, 5)` (`m >= 5`) | `m + 1` | `+2` / `+3` | `(1 - 3x)^2 (1 - 2x)^4` (6) | `(4 m - 16) * 3^m` (`/2L`) |
| `M(2m + 1, 5)` | `m + 2` | `+3` / `+4` | `(1 - 4x)^2 (1 - 3x)^3 (1 - 2x)^6` (11) | `((139/16) m - 153/8) * 4^m` (`/2L`) |
| `K_E(2m + 1, 5) ~= K_V(2m + 1, 5)` | `m + 2` | `+3` / `+4` | `(1 - 5x)(1 - 3x)^3 (1 - 2x)^6` (10) | `(2015 / 81) * 5^m` (`/2L`) |
| `C_{2m+1} x C_5` (Tek Torus) | `m + 2` | `+3` / `+4` | `(1 - 5x)(1 - 3x)^2 (1 - 2x)^4` (7) | `(403 / 81) * 5^m` (`/10L`, yani `(2015/81)*5^m` `/2L`) |
| `C_{2m} x C_5` (Cift Torus) | `m + 2` | `+4` / `+5` | `(1 - 5x)^2 (1 - 3x)^4 (1 - 2x)^8 = Q_{T,odd}(x)^2` (14) | `(806 / 81) * m * 5^m` (`/5L`) |
| `C_{2m} x P_5` (Cift Silindir) | `m + 2` | `+4` / `+5` | `(1 - 5x)(1 - 4x)^2 (1 - 3x)^4 (1 - 2x)^6` (13) | `(6840848 / 91125) * 5^m` (`/L`) |
| `C_{2m+1} x P_5` (Tek Silindir) | `m + 3` | `+5` / `+6` | `(1 - 5x)^2 (1 - 4x)^3 (1 - 3x)^5 (1 - 2x)^8` (18) | `(6840848 / 18225) * m * 5^m` (`/L`) |

### 3. Dizi 1 — Tek Torus `C_{2m+1} x C_5`: 7. Derece Rasyonel OGF, Kapali Form ve Klein-Torus `5^m` Soliton Sadelestirme Yasasi
- Indirgenmis dizi `a_{T,odd}(m) = c_2(C_{2m+1} x C_5) / (10 * (2m + 1))` (`m = 1..15`, yerel 392,167 dizilik OEIS + canli https://oeis.org aramasinda `0` eslesme, **OEIS-absent**; `m = 16..57` arasinda **42 ardisik kor terimde sifir hata**):
  `3, 33, 261, 1713, 10233, 57849, 315529, 1678881, 8775953, 45287497, 231528921, 1175728817, 5941847649, 29927001177, 150375940137`
  (`m = 25`, `L = 51` icin: `a_{T,odd}(25) = 1,482,585,275,165,360,593`, `c_2(C_{51} x C_5) = 756,118,490,334,333,902,430`).
- **Tam Rasyonel OGF** (`m = k + 1 >= 1`):
  - Pay: `P_{T,odd}(x) = 3 - 24 x + 87 x^2 - 222 x^3 + 540 x^4 - 948 x^5 + 856 x^6 - 280 x^7`
  - Payda: `Q_{T,odd}(x) = (1 - 5 x)(1 - 3 x)^2 (1 - 2 x)^4 = 1 - 19 x + 151 x^2 - 653 x^3 + 1664 x^4 - 2504 x^5 + 2064 x^6 - 720 x^7`.
- **Tam Kapali Form** (`m >= 1`):
  `648 * a_{T,odd}(m) = 3224 * 5^m + (36336 - 6720 * m) * 3^m - (45 * m^3 + 1143 * m^2 + 10938 * m + 39512) * 2^m + 252 * delta_{m,1}`
  yani `a_{T,odd}(m) = (403 / 81) * 5^m + (-(280 / 27) m + 1514 / 27) * 3^m - ((5 / 72) m^3 + (127 / 72) m^2 + (1823 / 108) m + 4939 / 81) * 2^m + (7 / 18) * delta_{m,1}`.
- **Klein-Torus `(2015 / 81) * 5^m` Soliton Sadelestirmesi ve Kiral Kusur `Delta_{KT}(m)`**:
  `c_2(C_{2m+1} x C_5) / (2 * (2m + 1)) = 5 * a_{T,odd}(m)` dizisinin `5^m` baskin katsayisi `5 * (403 / 81) = 2015 / 81` olup Dalga-12'de bulunan `K_E(2m + 1, 5)` katsayisi `(2015 / 81) * 5^m` ile **birebir aynidir**! Boylece `lim_{m -> infty} c_2(K_E(2m + 1, 5)) / c_2(C_{2m+1} x C_5) = 1` olur ve kiral topoloji farki `Delta_{KT}(m) = a_{K_E,odd}(m) - 5 * a_{T,odd}(m)` icinde `(1 - 5x)` kutbu tamamen sadeleserek saf `3^m` tabanina coker:
  - `Delta_{KT}(1..12) = [31, 236, 1438, 7713, 37618, 170581, 730834, 2993641, 11827826, 45376717, 169906530, 623403961]` (`0` OEIS eslesmesi).
  - `P_{KT}(x) = 31 - 415 x + 2527 x^2 - 9046 x^3 + 20363 x^4 - 28488 x^5 + 22532 x^6 - 6808 x^7 - 2272 x^8 + 1560 x^9`, `Q_{KT}(x) = (1 - 3 x)^3 (1 - 2 x)^6` (`m >= 1` icin `Delta_{KT}(m) > 0`).
- **Sonlu-Boyut Mobius > Torus Tersinmesi (`m = 1..4` vs `m >= 5`)**:
  Ayni `/2L` birimde Tek Torus `5 * a_{T,odd}(1..5) = [15, 165, 1305, 8565, 51165]` iken acik sinirli Tek Mobius `a_{M,odd}(1..5) = [30, 253, 1676, 9545, 49442]` degerlerini alir: `m = 1, 2, 3, 4` (`L = 3, 5, 7, 9`) uc-kucuk topolojilerde acik sinir kose-atesleyicileri yuzunden **Mobius seridinde kapali Torus'tan daha fazla minimum perkolasyon kumesi vardir**, ancak `m = 5` (`L = 11`) noktasindan itibaren `5^m > m * 4^m` ustel avantajiyla tum `m >= 5` icin `C_{2m+1} x C_5 > M(2m + 1, 5)` siralamasi kalici olarak tersine doner.

### 4. Dizi 2, 3 ve 4 — Cift Torus Kare Spektrum Yasasi (`Q_{T,even} = Q_{T,odd}^2`) ve Silindir Kutup Merdiveni
- **Cift Torus `C_{2m} x C_5`** (`a_{T,even}(m) = c_2(C_{2m} x C_5) / (10 m)`, `m = 2..11`, **OEIS-absent**, `m = 30..57` arasinda **28 kor terimde sifir hata**):
  `93, 1112, 10031, 77124, 537778, 3510380, 21847701, 131182232, 766160972, 4378706856`
  - Payda: `Q_{T,even}(x) = (1 - 5 x)^2 (1 - 3 x)^4 (1 - 2 x)^8 = [Q_{T,odd}(x)]^2` (derece 14; iki bagimsiz yari-faz soliton arayuzunun konvolusyonu nedeniyle tek-torus spektral polinomunun tam karesi; baskin terim `(806 / 81) * m * 5^m`, yani tek-torus baskin katsayisinin tam `2 m` kati!).
- **Cift Silindir `C_{2m} x P_5`** (`a_{C,even}(m) = c_2(C_{2m} x P_5) / (2 m)`, `m = 2..11`, **OEIS-absent**, `m = 28..57` arasinda **30 kor terimde sifir hata**):
  `96, 1030, 8595, 61768, 403749, 2476450, 14524991, 82451196, 456621113, 2480905878`
  - Payda: `Q_{C,even}(x) = (1 - 5 x)(1 - 4 x)^2 (1 - 3 x)^4 (1 - 2 x)^6` (derece 13; baskin terim `(6840848 / 91125) * 5^m`).
- **Tek Silindir `C_{2m+1} x P_5`** (`a_{C,odd}(m) = c_2(C_{2m+1} x P_5) / (2m + 1)`, `m = 1..10`, **OEIS-absent**, `m = 39..57` arasinda **19 kor terimde sifir hata**):
  `99, 1805, 22059, 210285, 1722017, 12745667, 87836323, 574202253, 3605086713, 21926808087`
  - Payda: `Q_{C,odd}(x) = (1 - 5 x)^2 (1 - 4 x)^3 (1 - 3 x)^5 (1 - 2 x)^8` (derece 18; her kutup carpaninin ussu `Q_{C,even}` uzerine tam `(1 - 5x)(1 - 4x)(1 - 3x)(1 - 2x)^2` eklenerek yukselir; baskin terim `(6840848 / 18225) * m * 5^m`, yani cift-silindir katsayisinin tam `5 m` kati!).

## Bolum II — COI=0 Denetim 1 (`EP_26268`, `mulayimabi98@gmail.com`): Evcil-Olmayan Kneser Graflari `K(3k - 1, k)` Lin-Lu-Yau Egriligi (`arXiv:2612.06772v1` Prop. 7.13 Tam Cozumu)
- **Denetlenen Dosya**: `tools/is_kesif_01_kneser_lly.py` (`sha256=bee751fd25f76efa3b1b5741f280d9caea5e4810d1cc8ce317a2350fa74483ac`)
- **Birincil Kaynak**: Victor Mijailovic ve Mircea Petrache (2026-12-04), *"Lin-Lu-Yau Curvature by Counting: Closed Formulas at Pairs of Vertices"*, https://arxiv.org/abs/2612.06772v1 (Proposition 7.13).
- **Karar**: `KISMI_DOGRULAMA_SANRI_CURUTULDU_VE_KAPALI_FORM_KANITLANDI`
- **Denetim Bulgulari ve Yeni Teoremler**:
  1. **Kanit-Metin Uyumsuzlugu**: Disk uzerindeki betigin `__main__` blogunun `(8, 3)` ve `(10, 4)` kosturdugu (`(11, 4)` degil) ve `K(14, 5)` vakasini 30 saniyelik zaman asimi nedeniyle atladigi tespit edildi.
  2. **`kappa_LLY(K(3k - 1, k), s = 1) = 2/5` Sanrisinin `k = 5` Noktasinda Curutulmesi ve `k = 6` Testere-Disi Non-Monotonlugu**:
     Cap-2 duzgun Kneser graflarinda tam Macar esleme (`463 x 463` kadar) ve katmanli Hall acigi cozucusuyle `k = 3..9` tam profili hesaplandi:
     - `k = 3` (`K(8, 3)`): `s = 1..2 -> [2/5, 7/10]` (`8/20 = 2/5`)
     - `k = 4` (`K(11, 4)`): `s = 1..3 -> [2/5, 17/35, 26/35]` (`28/70 = 2/5`)
     - `k = 5` (`K(14, 5)`): `s = 1..4 -> [23/63, 17/42, 4/9, 13/18]` (**`23/63 = 0.365079 != 2/5` — yazarin sabit `2/5` sanrisi `k = 3, 4` rastlantisidir!**)
     - `k = 6` (`K(17, 6)`): `s = 1..5 -> [13/33, 4/11, 9/22, 5/11, 8/11]` (**`kappa(s = 2) = 4/11 = 12/33 < 13/33 = kappa(s = 1)` — egrilik kesisim buyuklugu `s`'ye gore monoton bile degildir!**)
  3. **`arXiv:2612.06772v1` Proposition 7.13 Icin Evrensel Kapali Form**:
     `D = C(2k - 1, k)`, `|C| = C(k - 1 + s, k)` ve `q = ceil((k - s) / 2) = (k - s + 1) // 2` olmak uzere Kneser komsuluk kabuklarindaki Hall acigi `delta(k, s) = |R| - nu(B_s)` tam olarak orta katman `j = q` kesiminde maksimize olur ve teleskopik toplamla su kapali forma indirgenir:
     `k * (delta(k, s) + C(k - 1 + s, k)) = (k - q) * C(2q - 1, q - 1) * C(2(k - q), k - q)`.
     Sag taraf yalnizca `q = ceil((k - s) / 2)` uzerinden `s`'ye bagli oldugundan ardisik `(s, s + 1)` ciftlerinde (`k - s` cift iken) `delta(k, s) + |C|` **sabit kalir**, bu da `2 - 2(|C| + delta)/D` ifadesinde `|C|` teriminin uc-nokta eslesmesinden fazla artamadigi ilk tek/cift gecisinde (`k = 6, s = 1 -> 2`) testere-disi dususu zorunlu kilar! Ozel olarak `s = 1` icin `delta(k, 1) = C(k - 1, floor((k - 1) / 2))^2 - 1` ve:
     `kappa_LLY(K(3k - 1, k), 1) = 1/2 - (C(k - 1, floor((k - 1) / 2))^2 - 2) / (2 * C(2k - 1, k))`
     olup Stirling asimptotigiyle `2 / (pi * k)` hiziyla `2/5`'e degil **`1/2`'ye** yakinsar (`k = 3..10` degerleri: `2/5, 2/5, 23/63, 13/33, 179/429, 9/20, 1061/2431, 2231/4862`).

## Bolum III — COI=0 Denetim 2 (`EP_26279`, `faruki985310@gmail.com`): Aralarinda-Asal ve Asal-Farkli (CPG) Permutasyonlar (`n <= 20` Uzatimi ve Cift-Dongu Cokme Teoremi)
- **Denetlenen Dosyalar**: `tools/kesif01_coprime_prime_gap_permutations.py` (`sha256=f70283d549269d65910876a3755a50396953333c5e4f865ceb24fee351949c21`), `formal/Kesif01CoprimePrimeGapObstruction.lean` (`sha256=125335b9183c85cffa1d208efa3ba7acacacdb3e58279a69786fcd7e0a9f779e`)
- **Karar**: `DOGRULANDI_ACIK_HEDEF_KAPATILDI_VE_N20_GENISLETILDI`
- **Denetim Bulgulari ve Yeni Teoremler**:
  1. `n = 1..13` araligindaki tum `L_cpg(n)` ve `C_cpg(n)` degerleri bagimsiz bitmask-DP ile birebir dogrulandi (`0` fark). Teslimdeki Lean taslaginin derlenmemis ve `decide` tabanli oldugu saptanarak `n = 6` Hamilton yolu ve `n = 6..10` Hamilton dongusu imkansizliklari Pure-Init Lean 4.36.0'da **sifir `decide` ve sifir aksiyomla** (`does not depend on any axioms`) insaci olarak kanitlandi.
  2. **Acik Devir Hedefinin (`n = 14..20`) Tam Kapanisi**: Parite-budamali bitmask DP ile her iki OEIS-absent dizi (`0` eslesme, https://oeis.org ) `n = 1..20` araligina cikarildi:
     - `L_cpg(1..20) = [1, 0, 0, 0, 2, 0, 4, 8, 36, 34, 616, 620, 10732, 22874, 109852, 275136, 6627254, 10884360, 223736146, 509559610]`
     - `C_cpg(1..20) = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 10, 198, 280, 1748, 2912, 106820, 99070, 3190626, 4363760]`
  3. **Cift-Mertebe Iki-Parcali Dongu Cokme Teoremi ve `17 -> 18` Ikinci Non-Monoton Dusus**:
     `2` asal farkina sahip tek cift komsuluk `(1, 3)` (veya genel tek-tek `|u - v| = 2` ikiz-tek kenarlari) tek mertebeli `n = 2m + 1` graflarda Hamilton dongulerinde kullanilabilirken, **her cift `n = 2m` mertebesinde** `m` adet cift sayi kendi aralarinda bagimsiz kume olusturdugundan (`gcd(2a, 2b) >= 2`), herhangi bir `2m` uzunluklu Hamilton dongusu tek ve cift sayilar arasinda kesin olarak `T-C-T-C-...` bicimindealmasik/ardisik-pariteli olmak zorundadir! Dolayisiyla `n = 2m` oldugu anda **tum tek-tek `|u - v| = 2` kenarlari donguden sifirlanir** ve graf saf iki-parcali alt-grafa coker. Ayrica `6k` bicimindeki her dugumun komsulari hem `gcd(6k, v) = 1` (`v mod 6 in {1, 5}`) hem de `|6k - v|` tek asal (`|6k - v| mod 6 in {1, 5}`) kosullarini ayni anda saglamak zorunda oldugundan `n = 18` (`v = 6, 12, 18` uclu bogumu) noktasinda ikinci keskin dongusel dusus **`C_cpg(18) = 99,070 < 106,820 = C_cpg(17)`** (`n = 11 -> 12: 12 -> 10` sonrasi ilk kez!) ortaya cikar.

## Bolum IV — COI=0 Denetim 3 (`EP_26233`, `mulayimabi98@gmail.com`): Yu-jie Wang `(Z / 4Z)^d` Kisitli Toplam-Kumesi ve `K12-LEV-Z4D-LEAN4` Kapanisi (`arXiv:2612.06900v1`)
- **Denetlenen Dosya**: `tools/konu12_lev_sumset_20261207.py` (`sha256=2b10c0ef8838d9676a9f378fe9e9113a5b51fd7018ffd2f38b58c1bc115e7102`)
- **Birincil Kaynaklar**: Yu-jie Wang (2026-12-04), *"On three conjectures of Lev on restricted sumsets"*, https://arxiv.org/abs/2612.06900v1 ; tamamlayici makale `arXiv:2612.06904v1`, https://arxiv.org/abs/2612.06904v1 .
- **Karar**: `DOGRULANDI_VE_K12_LEV_Z4D_LEAN4_KAPATILDI`
- **Denetim Bulgulari ve Yeni Teoremler**:
  1. Canli arXiv Atom API uzerinden `arXiv:2612.06900v1` (`2026-12-04T05:35:31Z`) dogrulandi; `d = 3` (`|G| = 64, |A| = 56, |B| = 8, |A \hat{+} B| = 60 < 61`) ve `d = 4` (`|G| = 256, |A| = 236, |B| = 20, |A \hat{+} B| = 251 < 253`) sonuclari birebir uretildi.
  2. **`K12-LEV-Z4D-LEAN4` ve `d >= 5` Olcekleme Hedefinin Noktasal Lif Kanitiyla Tam Kapanisi**:
     `O(4^d)` kaba-kuvvet bellek darbogazina hic ihtiyac duymadan, `H = {0, 2}^d <= (Z / 4Z)^d` alt-grubunun `d + 1` ayrik mod-2 koseti (`H_0 = H`, `1 <= j <= d` icin `e_j + H_j` burada `H_j = {h in H : h_j = 0}`) uzerinden **tum `d >= 2` boyutlari icin** Pure-Init Lean 4.36.0'da noktasal ve kardinalite duzeyinde kanitlandi:
     - `|B| = (d + 1) * 2^{d - 1}`, `|A| = 4^d - (d + 1) * 2^{d - 1}`, dolayisiyla tam esik toplami `|A| + |B| = 4^d = |G|` ve `d >= 2` icin `(d + 1) * 2^{d - 1} <= 3 * 4^{d - 1} < 4^d`.
     - Her `b in B` icin `-b` ters elemani ya `b`'ye esittir (`b in H_0`, `2 b = 0`) ya da tam olarak delik kumesi `(e_j + H) \ (e_j + H_j) = G \ A` icine duser (`h'_j = 2`); bu nedenle `0 notin A \hat{+} B`.
     - Her `1 <= k <= d` ve her `b in B` icin `2 e_k - b` elemani `j = k` kosetinde `b`'nin kendisine esittir (`(2 e_k - (e_k + h))_k = (1 - 0) mod 4 = 1`), `j != k` kosetlerinde ise `k` koordinatini `2` birime cevirerek `(e_j + H)` disina veya `j` koordinatini `2` yaparak `G \ A` deligine duser; dolayisiyla `{0, 2 e_1, ..., 2 e_d}` kumesinin hicbir elemani `A \hat{+} B` icinde uretilemez!
     - Tam metrikler (`d >= 2`): `A + B = G`, `G \ (A \hat{+} B) = {0, 2 e_1, ..., 2 e_d}`, `|A \hat{+} B| = 4^d - (d + 1)`, cokluk `mu(A, B) = 2^{d - 1}` ve Lev'in ucuncu sanrisindaki `|G| - 3 = 4^d - 3` alt sinirinin ihlal farki **`(4^d - 3) - (4^d - d - 1) = d - 2`** olarak `d -> infty` limitinde sinirsiz dogrusal buyur.

## Bolum V — Dogrulama, Hijyen ve Birikimli Durum Ozeti
- **Lean 4.36.0 Resmi Kanit Kapisi**: `lean --trust=0 -DwarningAsError=true formal/Konu12OrientableW5KneserCpgLev.lean` -> `LEAN_RC=0`, `24/24` teorem, `0` uyari, `0 sorryAx`, `0 Classical.choice`, `0 decide`.
- **Python Birim Test ve Hijyen Kapisi**: `python3 -O -W error -m unittest discover -s tests -p 'test_konu12_ultra2_orientable_w5_kneser_cpg_lev_suite.py' -v` -> `5/5` test `OK` (`0` para sembolu, `0` ana-makine yolu sizintisi).
- **Birikimli `ultra-2` (`KONU-12`, `COI = 0`) Toplami**: Dalga 1-13 sonunda **`272` Pure-Init Lean 4.36.0 teoremi** ve **`39` bagimsiz `COI = 0` denetim**.
