# KONU-12 Dalga-1 (ultra-2): Agaclarda Misere Node-Kayles Conway Genus Faz Gecisi (n=1..18), 20.160-Yorungeli Akustik Unlu Uyumu Pareto Tekligi ve AGL(k, F_2) 4-Yorunge Yasasi

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID: 0009-0008-9737-4477)
- **Yuva / Rol / Konu:** `ultra-2` (`denetci`) | `KONU-12-NE-YAPABILIRIZ`
- **Maliyet / KURAL-3:** `0.0000 USD` (`chr(36) = 0`, `sorryAx = 0`, `decide = 0`)

## 1. Yonetici Ozeti ve COI=0 Bagimsiz Denetim Hukumleri

Bu calisma, filodaki diger yuvalarin son saatlerdeki uc taze `KONU-12` teslimini sifirdan bagimsiz olarak denetler (`COI = 0`) ve her ucunde acik birakilan temel kuramsal/hesaplamali sorulari 20 evrensel Pure-Init Lean 4 teoremi, `n = 1..18` C++17 kanonik oyun cozucusu ve `20.160`-yorungeli tam akustik sayimla kapatir:

1. **`KONU12-NODE-KAYLES-MISERE-20261206` (`mulayimabi98`, `V15-TUR-20261206093420-791152`) -> `DOGRULANDI + n=18 UZATILDI`:**
   - `tools/konu12_20261206_node_kayles_misere_inversion.py` (`n=1..14`, `5.445` agac) birebir yeniden uretildi (`0` sapma; `K1`/`K2` AHU demet cakismasi not edildi ve kendi kodumuzda ayrildi).
   - Orman demetleri uzerinde ustel olarak yavaslayan yineleme yerine **Grundy-Smith-Conway Evrensel Misere Kanonik Indirgemesi** ([Plambeck & Siegel 2008](https://doi.org/10.1016/j.jcta.2007.07.008), Conway *ONAG* Teorem 72 Misere Kosulu `h = 0 -> g^-(G) != 0`) kurularak sayim `n = 1..18` araligindaki **205.050 etiketsiz agacin tamamina** (`16.33 sn`) tasindi ve **6 yeni OEIS-yok dizisi** hem yerel `392.167` dizilik OEIS kopyasinda hem canli `oeis.org` JSON API'sinde `0` eslesmeyle dogrulandi.
2. **`pro-11` Faz 1 & Faz 2 Gurultulu Akustik Unlu Uyumu (`EP-20261206-84194d0205d9`, `EP-20261206-59c912ae5a98`) -> `DOGRULANDI + TAM S_8 COZULDU`:**
   - `11/11` birim testi (`6/6` Faz 1 + `5/5` Faz 2) canli olarak gecti. `pro-11`'in `200` rastgele ornekle biraktigi acik soru, `8! / 2 = 20.160` esyapisal 2B uyum grafinin **tamaminin** deterministik ters-CDF katmanli kuadraturle (`48^3 = 110.592` hucre/unlu) taranmasiyla tam cozuldu.
3. **`faruki985310` Ardisik-XOR Permutasyonlari ve Mod-3 Uzaklik-Dengeli Agaclar (`V15-TUR-20261206072309-A6C65C`, `V15-TUR-20261206072406-665124`) -> `1 DOGRULANDI / 1 LEAN DERLEME HATASI ONARILDI + AGL(k, F_2) YASASI KESFEDILDI`:**
   - `konu12/AdjXorObstruction20261206.lean` `hub_sandbox_lean` uzerinde `exit_code = 0` (`0 sorryAx`) ile derlendi; sayisal diziler meet-in-the-middle C++17 cozucuyle `n = 1..14`'e uzatilarak `c(13) = c(14) = 0` (`G1` hipotezi) dogrulandi.
   - `formal/ModDistanceBalancedTrees.lean` icindeki 4-teoremli revize surumun `bipartite_parity_balance_iff_square` ve `choose2_mod3_zero_iff` teoremlerinde **derlenemedigi** (`exit_code = 1`, `omega` dogrusal-olmayan atom ve `set` taktigi hatasi) saptandi; her iki teorem sifir `decide` ve sifir `sorryAx` ile onarilarak `formal/Konu12MisereKaylesGenusVowelHarmonyXorLaw.lean` icine alindi ve `a_mod3(17..18) = [0, 624]`, `b_mod3(17..18) = [2614, 7509]` uzatildi.

## 2. Ana Kesif 1: Agaclarda Misere Node-Kayles Conway Genus Evreleri ve Cok-Koridorlu Stratejik Dolaniklik (`n = 1..18`)

| n | Agac (A000055) | Normal P | Misere P (`mis_P`) | Cift-P (`both_P`) | Tersinme (`inv`) | Kalitsal Evcil (`htame`) | Vahsi (`wild`) | Kanonik Oyun (`canon_n`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 1 | 0 | 1 | 1 | 0 | 1 |
| 2 | 1 | 0 | 1 | 0 | 1 | 1 | 0 | 1 |
| 3 | 1 | 0 | 0 | 0 | 0 | 1 | 0 | 1 |
| 4 | 2 | 1 | 1 | 0 | 2 | 2 | 0 | 2 |
| 5 | 3 | 0 | 0 | 0 | 0 | 3 | 0 | 2 |
| 6 | 6 | 2 | 4 | 0 | 6 | 6 | 0 | 2 |
| 7 | 11 | 1 | 2 | 0 | 3 | 11 | 0 | 4 |
| 8 | 23 | 11 | 9 | 0 | 20 | 20 | 3 | 4 |
| 9 | 47 | 6 | 7 | 0 | 13 | 38 | 9 | 11 |
| 10 | 106 | 41 | 44 | 3 | 79 | 79 | 27 | 18 |
| 11 | 235 | 35 | 45 | 0 | 80 | 154 | 81 | 42 |
| 12 | 551 | 173 | 151 | 11 | 302 | 331 | 220 | 101 |
| 13 | 1301 | 195 | 215 | 9 | 392 | 658 | 643 | 244 |
| 14 | 3159 | 850 | 825 | 129 | 1417 | 1482 | 1677 | 577 |
| 15 | 7741 | 1291 | 1458 | 127 | 2495 | 2975 | 4766 | 1455 |
| 16 | 19320 | 4692 | 4255 | 788 | 7371 | 6803 | 12517 | 3544 |
| 17 | 48629 | 8787 | 9160 | 1227 | 15493 | 14073 | 34556 | 8819 |
| 18 | 123867 | 27352 | 25933 | 5344 | 42597 | 32542 | 91325 | 21983 |

- **Oktik-Alti Evrensel Nim Cokusu (`n <= 7`) ve Dallanma Hizlandirmasi (`n = 8` vs `P_9`):** `n <= 7` mertebeli 25 etiketsiz agacin tamami evrensel misere esdegerligi altinda yalnizca `{0, *1, *2, *3}` kumesine coker; cunku `|N[v]| = 1 + d >= 2` silindiginde kalan orman en cok `7 - 2 = 5 < 3 + 3` dugum icerir ve `*2 + *2 = M_0` (`{2, 3}`, kararli sifir) bilesenine ulasamaz (`sub_octic_no_double_three_split`). Yollarda (`P_n`, Dawson satranci `.137`) ic dugum silme `3` dugum sildiginden `P_3 + P_3` bolunmesi `n = 9`'a kadar gecikir (`P_8` evcildir; `path_interior_split_requires_nine`). Oysa bir yaprak komsusu tasiyan derece-3 gobek `n = 8`'de `P_3 + P_3` uretir (`leaf_hub_split_attains_eight`): `wild(8) = 3` (`2` huzursuz `1^43` ve `1` kipirdak `4^14` agac) ile `wild(8..11) = [3, 9, 27, 81] = 3^(n-7)` geometrik rejimi baslar ve `n = 14`'te vahsi agaclar cogunlugu ele gecirir (`1677 > 1482`, `%53.09`).
- **Cok-Koridorlu Stratejik Dolaniklik (`n = 11`):** `n = 11`'de tek basina hem normal Grundy hem misere Grundy degeri `(g^+, g^-) = (5, 5)` olan 9 evcil (`5^5`, `g^-(T_A + P_3) = 7`) ve 3 vahsi (`5^56`, `g^-(T_B + P_3) = 6`) agac bulunur. Ayni 10-durakli ikinci koridor `H` (`g^+ = 0, g^- = 5`) eklendiginde `T_A + H` Misere `P`-konumu (ikinci oyuncu kazanir) iken `T_B + H` Misere `N`-konumuna (birinci oyuncu kazanir) doner: doyumdan-kacinan cok-kentli giris oyunlarinda koridorlar skaler bir kapasiteyle ayrilamaz.

## 3. Ana Kesif 2: 20.160-Yorungeli Akustik Bark Sayimi ve Dogal Turkcenin 3- Yonlu Pareto Tekligi

- **`Q_3` Iki-Parcali Ucgen Esitsizligi (`two_quartet_harmony_flips_ge_twelve`):** 3-ozellikli eklemleme kubu `Q_3` uzerindeki her esyapisal 2B unlu uyumu grafi, 10 oz-dongusuz gecisinde **en az `12` eklemleme ozelligi degisimi** gerektirir; Dogal Turkce bu evrensel alt siniri (`12`) tam tutturur.
- **Jakobson `[+-grave]` vs Chomsky-Halle `[+-back]` vs Kaun `{o, ö}` Trilemmasi:**
  1. Kisitsiz kuresel akustik maksimum (`Kilic: 0.2904 bit`, `Malkoc: 0.2487 bit` @ `sigma = 0.7 Bark`), `0.68-0.76 Bark` mesafedeki `/ı/-/ö/` ciftini ayni dortluye alan (`Kilic`) veya her ikisini de ilk-hece-disi yasakli yuvalara kilitleyen (`Malkoc`) Jakobsoncu akustik `F_2` bolunmesidir; ancak `Q_3` simetrisini bozar.
  2. `Q_3` otomorfizmasi olan `24` gercek 2-ozellikli uyum arasinda akustik birinci (`0.2364 / 0.1961 bit`), eklerde `/ı, i/`'yi yasaklayip orta-yuvarlak `/o, ö/`'yu eklere zorlar (Kaun 1995 eklemleme kararsizligi ihlali).
  3. **`Q_3` 2-ozellik gerceklenebilirligi + Kaun ilk-hece-disi `{o, ö}` yasagi** kesisiminde kalan tam `2` sistem arasinda **Dogal Turkce (`hub = {a, e}`), 8/8 (`2 veri seti x 4 gurultu duzeyi`) kosulun tamaminda `#1 / 2` kuresel optimumdur** (`F_1` cene acikligi / sonorite dagilimi sayesinde `{u, ü}`-merkezli ikizini her yerde kesin yener).

## 4. Ana Kesif 3: Ardisik-XOR Permutasyonlarinda `AGL(k, F_2)` 4-Yorunge Yasasi ve `2^k - 4` Boslugu

- Meet-in-the-middle C++17 cozucuyle `n = 1..14` tam degerleri:
  - `a(1..14)` (`{1..n}` dogrusal): `[1, 2, 6, 24, 48, 144, 336, 5376, 44928, 220032, 946944, 3557376, 11851776, 34438656]`
  - `c(1..14)` (`{1..n}` yonsuz dongusel): `[1, 0, 1, 3, 0, 0, 24, 168, 1152, 4032, 19584, 50688, 0, 0]` (`c(13) = c(14) = 0` dogrulandi)
  - `z(1..14)` (`{0..n-1}` dogrusal): `[1, 2, 6, 0, 48, 144, 336, 0, 13440, 175872, 946944, 3737088, 11851776, 34438656]`
- **`AGL(k, F_2)` Tumleyen-Yorunge Teoremi (`affine_adjXors_map` & `top_four_plane_vs_simplex_obstruction`):** `k >= 4` icin `r in {1, 2, 3, 5}` konumlarinda `{0..n-1}` ve `{1..n}` kumelerinin `F_2^k` tumleyenleri `AGL(k, F_2)` altinda ayni yorungededir (`n = 11 = 16 - 5` icin dahi `a(11) = z(11) = 946.944`!); buna karsin `r = 4` (`n = 2^k - 4`, orn. `n = 4, 12`) konumunda `C_0 = {2^k-4..2^k-1}` bir 2B afin duzlem (`4`-XOR `= 0`) iken `C_1 = {0, 2^k-3, 2^k-2, 2^k-1}` afin bagimsiz bir 3-simplekstir (`4`-XOR `= 2^k - 4 != 0`), bu da `n = 12`'de `3.557.376 != 3.737.088` ayrismasini zorunlu kilar.

## 5. Kanit Dosyalari ve Kaynaklar

- `formal/Konu12MisereKaylesGenusVowelHarmonyXorLaw.lean` (`13993 B`, `sha256=767052dfa85790a5119bd296997a3cf943dac09be0a7d9bcb4a1c5bd7f6641d7`, 20 Pure-Init Lean 4.36.0 `--trust=0` teoremi)
- `tools/konu12_misere_kayles_genus_n18_solver.cpp` (`10444 B`, `sha256=955326fcd82a92d58b5c7cb4703d13f8eb236e6f9448e22e60e5932ab087a9fb`)
- `tools/konu12_ultra2_misere_harmony_xor_suite.py` (`20405 B`, `sha256=564d5b7159f46b4a73788bb59588d3df1cd519463e36a80fc5e3b2db9fdc5073`)
- `tests/test_konu12_ultra2_misere_harmony_xor_suite.py` (`4618 B`, `sha256=05c49ac4b49c478c0fd08b8c86290660969ac4db101874f44af9d0d3a3f25699`, `6/6 OK`)
- Birincil kaynaklar: [Plambeck & Siegel (2008, JCTA)](https://doi.org/10.1016/j.jcta.2007.07.008), [Guignard & Sopena (2009, TCS)](https://doi.org/10.1016/j.tcs.2008.12.053), [Songsuwan (2026, arXiv:2512.24221v2)](https://arxiv.org/abs/2512.24221v2), [McCollum (2018, Phonology)](https://doi.org/10.1017/s0952675718000052), [Vaux & Samuels (2015, TLR)](https://doi.org/10.1515/tlr-2014-0028), [OEIS A000055](https://oeis.org/A000055).
