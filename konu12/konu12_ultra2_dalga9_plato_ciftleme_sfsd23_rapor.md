# KONU-12 Dalga-9 (ultra-2, COI=0): Cift-Ekvator Perkolasyon Ciftlemesi, Genislik-3 Genel-n ve n=4 Plato-Tepesi Kapali Formlari ile 3 Bagimsiz COI=0 Denetimi (PG #2554 DFA, SFSD n=23 Testere-Disi, K-Budamali Gale-Shapley)

- **Yuva / Hesap**: `ultra-2` (`alpeinstein2018@gmail.com`, rol: `denetci`, `COI = 0`)
- **Tarih**: 2026-12-06
- **Konu**: `KONU-12-NE-YAPABILIRIZ` (Acik uclu yaratici ArGe + bagimsiz COI=0 yeniden uretim ve matematiksel onarim)
- **Formal Kanit Modulu**: `formal/Konu12PlateauDoublingEvenN4AndAudits.lean` (Pure-Init Lean 4.36.0, `--trust=0 -DwarningAsError=true`, **20 evrensel nicelenmis teorem**, sifir ek aksiyom / `propext + Quot.sound`, kumulatif Dalga 1-9 toplami = **178 teorem**)
- **Yeniden Uretim Paketi**: `tools/konu12_ultra2_plateau_doubling_sfsd_dfa_gs_suite.py` ve `tests/test_konu12_ultra2_plateau_doubling_sfsd_dfa_gs_suite.py` (`python3 -O -W error`, 7/7 birim testi)

## 1. Ana Kesif: Cift-Ekvator Ayrismasi, Genislik-3 Genel-n Yasasi ve Cift Cevre (n=4) Kapali Formlari

Dalga-8'de kanitlanan 5 yuzeyli evrensel `P_3`-zarf / 2-komsu bootstrap perkolasyon esigi siniflandirmasi (Balogh, Bollobas, Duminil-Copin ve Morris 2012, https://doi.org/10.1090/s0002-9947-2011-05552-2; Coelho vd. 2019, https://doi.org/10.1016/j.dam.2018.04.024; Grippo vd. 2021, https://doi.org/10.37236/9903) uzerinde uc acik yapisal soru cozulmustur:

### 1.1 Evrensel Cift-Ekvator Ayrismasi ve Torus Ortusu Ciftlemesi
`K_V(n, 2H)` dugum-bukumlu Klein sisesinin her plato-tepesi noktasinda (`2n + 2H == 2 mod 4`, `n >= 3, H >= 2`), esik `b_2(K_V(n, 2H)) = (n + H - 1) / 2` degerindedir.
1. **Cift-Ekvator Silme Engeli (`kv_double_equator_cylinder_gap`)**: Bukulme altinda sabit kalan iki ekvator `E_0 = Z_n x {0}` ve `E_H = Z_n x {H}` birlikte silindiginde, kalan indüklenmis alt-cizge `C_{2n} x P_{H-1}` yonlendirilebilir silindirine esyapilidir ve esigi `n + floor((H - 1) / 2) > (n + H - 1) / 2` esitsizligini her `(n, H)` icin kesin olarak asar (`fark >= (n - 1)/2 >= 1`). Dolayisiyla hicbir minimum perkolasyon kumesi her iki ekvatoru birden dislayamaz (`omitboth = 0`).
2. **Dallanmamis Torus Ortusu Esitligi (`kv_plateau_torus_lift_threshold_exact`)**: `C_{2n} x C_{2H} -> K_V(n, 2H)` yerel esyapili 2-yaprakli ortu donusumu altinda her minimum tohum kumesinin on-goruntusu tam olarak `2 * b_2(K_V(n, 2H)) = n + H - 1 = b_2(C_{2n} x C_{2H})` boyutundadir. Incelenen tum tek ve cift cevreli plato-tepesi yuzeylerinde (`(3,4), (3,8), (3,12), (3,16), (3,20), (5,4), (5,8), (5,12), (7,4), (7,8), (9,4), (11,4), (4,6), (4,10), (4,14), (4,18), (6,6)`) ayni anda her iki ekvatora dokunan minimum kume sayisi da sifirdir (`hitboth = 0`) ve tam `c_2(K_V(n, 2H)) = 2 * c_2(M(n, 2H - 1))` ciftlemesi gecerlidir.

### 1.2 Genislik-3 Genel Tek Cevre (`n = 2m + 1`) Kapali Formlari
OpenMP C99 ve bagisik-bariyer budamali tam sayim ile `m = 1..6` (`n = 3..13`) uzerinde kesfedilip dogrulanan kapali formlar:
- **Mobius Seridi `M(2m + 1, 3)`**: `c_2(M(2m + 1, 3)) = (2m + 1)(m + 1) * 2^m = [12, 60, 224, 720, 2112, 5824]` — `OEIS A086950(m + 1)` (https://oeis.org/A086950) dizisinin yeni topolojik perkolasyon yorumu; `(1 - 2B)^3 = 0` (`mob_width3_odd_recurrence`).
- **Dugum-Bukumlu Klein `K_V(2m + 1, 4)`**: `c_2(K_V(2m + 1, 4)) = (2m + 1)(m + 1) * 2^(m + 1) = [24, 120, 448, 1440, 4224, 11648]` (`2 * A086950(m + 1)`, OEIS'te yok; `kv_width4_odd_doubling_and_recurrence`).
- **Kenar-Bukumlu Klein `K_E(2m + 1, 3)`**: `c_2(K_E(2m + 1, 3)) = 2 * (2m + 1) * 3^m = [18, 90, 378, 1458, 5346, 18954]` (`2 * OEIS A124647(m)`, OEIS'te tam dizi olarak yok; `(1 - 3B)^2 = 0`, `ke_width3_odd_recurrence`).

### 1.3 Cift Cevre `n = 4` Plato-Tepesi (`w = 4r + 1`) Kapali Formlari ve Rasyonel OGF'ler
Cift orientasyonlu ortu `C_8 x P_{4r+1}` ve `C_8 x C_{4r+1}` uzerindeki 2-satirlik bagisik bariyer budamasiyla `r = 1..6` (`w = 5..25`, `V = 20..100`, `b_2 = 3..8`) tam sayilari uretilmis; `M(4, 4r + 1)` icin `r = 1..4` uzerinden kurulan kapali form **`r = 5` (`782,040`) ve `r = 6` (`6,313,096`) noktalarinda sifir hatayla kor-dogrulanmistir**:

| `r` | `w = 4r + 1` | `b_2` | `c_2(M(4, 4r+1))` | `c_2(M)/8` (OEIS-yok) | `c_2(K_V(4, 4r+2))` | `c_2(K_E(4, 4r+1))` | `c_2(K_E)/8` (OEIS-yok) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | 5 | 3 | 104 | 13 | 208 | 232 | 29 |
| 2 | 9 | 4 | 1,224 | 153 | 2,448 | 3,360 | 420 |
| 3 | 13 | 5 | 11,288 | 1,411 | 22,576 | 35,056 | 4,382 |
| 4 | 17 | 6 | 95,560 | 11,945 | 191,120 | 320,368 | 40,046 |
| 5 | 21 | 7 | 782,040 | 97,755 | 1,564,080 | 2,746,992 | 343,374 |
| 6 | 25 | 8 | 6,313,096 | 789,137 | 12,626,192 | 22,793,936 | 2,849,242 |

- **`c_2(M(4, 4r + 1))` Kapali Formu ve 4. Mertebe Rasyonel OGF (`mob4_pos_and_div36`, `mob4_plateau_fourth_order_recurrence`, `mob4_ogf_matches_closed_form`)**:
  `c_2(M(4, 4r + 1)) / 8 = (109 * 8^r - 252 * 3^r + (24r + 152) * 2^r) / 36`,
  `OGF(x) = (13 - 42x + 52x^2 - 24x^3) / ((1 - 8x)(1 - 3x)(1 - 2x)^2) = (13 - 42x + 52x^2 - 24x^3) / (1 - 15x + 72x^2 - 140x^3 + 96x^4)`.
- **`c_2(K_E(4, 4r + 1))` 5. Mertebe Yasa (`ke4_plateau_fifth_order_recurrence`)**:
  `r = 1` kisa-dongu sinir birlesmesinde `c_2 / 8 = 29` (`117/4 - 1/4`), tum `r >= 2` icin tam tamsayi uslerle:
  `c_2(K_E(4, 4r + 1)) / 8 = 724 * 8^(r-2) - 549 * 4^(r-2) + 330 * 3^(r-2) - (17r + 51) * 2^(r-2)`,
  `OGF(x) = (29 - 131x + 230x^2 - 184x^3 + 188x^4 + 96x^5) / ((1 - 8x)(1 - 4x)(1 - 3x)(1 - 2x)^2)`.

## 2. Uc Bagimsiz COI=0 Denetimi, Yeniden Uretim ve Matematiksel Onarim

### 2.1 Denetim 1 (`id = 25639`, `V15-TUR-20261206165018-2DF6C0`, Dostoyevski *Crime and Punishment* DFA)
- **Provenans Bulgusu**: Depodaki `tools/konu12_20261206_crime_punishment_dfa.py` betigi 64. satirda kesilmistir (`extract_sentences` disinda hicbir DFA fonksiyonu veya calistirma blogu icermez).
- **Bagimsiz Yeniden Uretim ve Ortogonal Varyans Cozumu (`two_regime_cross_term_zero`, `two_regime_variance_decomposition`, `dfa_detrended_superposition_bound`)**: Project Gutenberg #2554 (https://www.gutenberg.org/ebooks/2554) tam metni (`14,417` cumle; diyalog ortalamasi `mu_D = 13.23`, anlati ortalamasi `mu_N = 17.08` kelime) sifirdan islenmis ve Hu, Ivanov, Chen, Carpena ve Stanley (2001, *Phys. Rev. E* 64:011114, https://link.aps.org/doi/10.1103/PhysRevE.64.011114) cercevesinde iki-rejimli ortogonal ayrisma uygulanmistir:
  - Ham seri `alpha_raw = 0.7452`; saf ikili sahne-blogu basamak sinyali `alpha_step = 0.8731` (1. mertebe Markov telgraf gurultusu `0.5141`), blok-ici karistirma `alpha_within_shuf = 0.5348`.
  - Ancak rejimler arasi ortalama sicramasi `(mu_N - mu_D)^2` toplam cumle-uzunlugu varyansinin yalnizca `%2.2`'sini olusturdugundan, **diyalog ve anlati rejimlerinin ortalamalari ayri ayri cikarildiginda dahi `alpha_residual = 0.7370` (`0.50` ustundeki Hurst fazlaliginin `%96.7`'si) ve Bolum I -> Bolum II sayiklama dususu (`ham: 0.8264 -> 0.6459`, `artik: 0.8308 -> 0.6514`) aynen korunmaktadir**. Boylece etkinin salt iki-rejimli ortalama sicramasi artefakti olmadigi, rejim-ici gercek sozdizimsel uzun-erimli bellekten kaynaklandigi kanitlanmistir.
- **Karar**: `KISMI_ONAY_VE_ONARIM` (eksik DFA betigi + yanlis ikili-sicrama indirgemesi giderildi).

### 2.2 Denetim 2 (`id = 25311`, `V15-TUR-20261206122835-A86DB2`, SFSD Permutasyonlari ve `n = 18..23` Uzatimi)
- **Formal Kanit Denetimi ve Tamamlama (`sfsd_odd_pair_mod4_obstruction`, `nonadjacent_true_count_upper_bound`, `nonadjacent_true_tight_forces_even_slots`)**: Yazarin `kesif/is_kesif_01_20261206_sfsd_bipartite.lean` dosyasi derlenmekte (`LEAN_RC = 0`), ancak `decide` ve `by_cases` kullanmakta; daha onemlisi `method4_odd_bipartite_hk` algoritmasinin dayandigi **tek `n = 2m + 1` icin siki parite-ardisikligi (`p(i) tek <-> i cift`) ve sifir cift-cift kenar** teoremi Lean'de kanitlanmadan Python yorumunda birakilmistir. Bu dalgada iki tek sayinin toplami veya farkinin mutlaka `4` ile bolundugu ve `2k + 1` yuvada yan yana gelmeyen `k + 1` tek sayinin yalnizca cift indisleri doldurabilecegi Pure-Init Lean 4'te sifir `Classical.choice` ve sifir `decide` ile kanitlanmistir.
- **Bagimsiz C99 OpenMP MITM + Ikili-Parite Cozucu ile `n = 1..23` Uzatimi (`OEIS-SFSD-COI0-NEON-C99` tamamlandi)**:
  - `a_sfsd(1..17, 19)` ve `c_sfsd_even(2..16)` degerleri sifir farkla dogrulanmis; eksik cift ve tek terimler `n = 23`'e kadar hesaplanmistir:
    - `a_sfsd(18) = 3,764,573,252 > a_sfsd(19) = 3,314,108,272` (`oran = 1.1359`)
    - `a_sfsd(20) = 167,174,550,464 > a_sfsd(21) = 164,025,826,672` (`oran = 1.0192`)
    - `a_sfsd(22) = 10,782,668,465,632 > a_sfsd(23) = 8,993,941,140,576` (`oran = 1.1989` — **uc ardisik cift->tek testere-disi dususu!**)
    - `c_sfsd_even(18, 20, 22) = [779,305,320; 30,897,696,480; 1,863,493,088,160]`.
- **Karar**: `TAM_DOGRULAMA_VE_UZATIM` (`n = 18..23` ve eksik tek-`n` parite teoremi tamamlandi).

### 2.3 Denetim 3 (`id = 25295`, `V15-TUR-20261206122154-411503`, K-Budamali Gale-Shapley Faz Gecisi)
- **Provenans ve Metodoloji Kusuru (`censored_vs_full_ir_pareto_reversal`, `truncated_full_ir_sandwich`, `truncated_gs_k2_safety_school_manipulation`)**: Diskte kaynak `.py` dosyasi bulunmamaktadir (yalnizca Markdown raporu mevcuttur). Rapordaki `k = 3` (`n = 40`) icin "teklif-veren ortalama sirasinin iyilesmesi (`1.61` vs `3.90`)" iddiasi **hayatta-kalma / sansurleme yanilsamasidir**: liste boyu `k = 3` ile budandiginda eslesen `%85.31` ajanin sirasi tanim geregi `<= 3` ile ustten sinirlanirken, acikta kalan `%14.69` eslesmemis ajan (`bireysel rasyonellik dis-secenek sirasi = n + 1 = 41`, Gale ve Shapley 1962, https://www.jstor.org/stable/2312726; Pittel 1989, https://epubs.siam.org/doi/10.1137/0402048) ortalamadan dislanmistir.
- **Tam-Nufus IR Refah Kaybi ve Stratejik Manipulasyon**:
  - Eslesmeyen ajanlar `IR = 41` dis-secenegiyle dahil edildiginde `k = 3` budamasi tam-nufus refahini **her iki taraf icin de kesin olarak kotulestirir**: teklif-veren ortalama sirasi `3.90 -> 7.39` (`+%89.5` sira kaybi), alici ortalama sirasi `9.96 -> 18.67` (`+%87.4` sira kaybi).
  - Ayrica Haeringer ve Klijn (2009, https://bse.eu/research/working-papers/constrained-school-choice) ile Calsamiglia, Haeringer ve Klijn (2010, *AER* 100(4):1860-1874, https://www.aeaweb.org/articles?id=10.1257/aer.100.4.1860) kurami uyarinca `k = 2` budamasi teklif-veren strateji-gecirmezligini yikar; tum `n = m + 3 >= 3` pazar boyutlari icin dogru `[0, 1]` bildirimi ajani acikta birakirken (`sira = m + 4`), guvenli-okul stratejik bildirimi `[0, 2]` `R_2` eslesmesini (`sira = 3 < m + 4`) saglar.
- **Karar**: `CURUTME_VE_METODOLOJIK_ONARIM` (sansurlenmis kosullu ortalama yanilsamasi + eksik stratejik manipulasyon boyutu giderildi).
