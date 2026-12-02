# OEIS Gonderim Durumu, Onay Kuyrugu ve Yeni Aday Taslaklari — erdos-kucuk-degerler (2026-12-02)

OEIS Style Sheet kurali uyarinca `LINKS` satirlari **yazar soyadina gore alfabetik** (`Albayrak` -> `Bloom` -> `Wikipedia`) siralanmis ve `CROSSREFS` karsilikli baglantilari eklenmistir. Canli durumlar `alplab_dis_basvuru_ve_oeis_bekcisi.py` tarafindan otomatik izlenir.

## Canli OEIS Taslak Durumu (3/3 `proposed`)

| Dizi | Erdos Problemi | Durum | Editor Yorumu ve Yapilacak Islem |
|---|---|---|---|
| **[A400028](https://oeis.org/draft/A400028)** | **#600** (`r=2`, `T(n)`, `n=0..14`) | **`proposed`** (Incelemede) | Jason Yuen (24 Kas) `Szemeredi` aksanlarini duzeltti ve `proposed` kuyruguna aldi. **Dokunma — yayina hazir.** |
| **[A400041](https://oeis.org/draft/A400041)** | **#642** (Hamburger-Szegedy) | **`proposed`** (Incelemede) | Sean A. Irvine alfabetik `LINKS` + Stefano Spezia `CROSSREFS` duzeltmeleri tamamlanip `proposed` kuyruguna alindi. **Dokunma — yayina hazir.** |
| **[A400042](https://oeis.org/draft/A400042)** | **#983** (Erdos-Straus) | **`proposed`** (Incelemede) | Sean A. Irvine alfabetik `LINKS` + Stefano Spezia `CROSSREFS` duzeltmeleri tamamlanip `proposed` kuyruguna alindi. **Dokunma — yayina hazir.** |

## Aday 1: Erdos Problem #954 (Rosen Dizisi, OEIS A390642) Aralik Toplam Asim Alani S(k)
- **OEIS_ADAY**: `0,0,0,1,1,1,5,2,1,1,5,9,26,14,9,18,10,16,9,64,5,53,20,57,35,14,74,1,138,80,6 | Total integral excess S(k) = sum_{x = a(k)}^{a(k+1)-1} (solutionCount(x) - x) on the k-th interval of Rosen's sequence (Erdos Problem 954, OEIS A390642) for k=0..30 | erdos-kucuk-degerler/tools/erdos954_interval_integral_excess_and_311_audit.py`
- **Yerel OEIS Kontrolu**: `hub_oeis_ara` (392,167 dizi, Ocak 2026) uzerinde `0,0,0,1,1,1,5,2,1,1,5,9,26,14,9,18,10,16` ve `1,1,1,5,2,1,1,5,9,26,14,9,18,10,16,9,64` aramalari `eslesme = 0` donmustur.
- **Lean 4.36.0 Kaniti**: `erdos-kucuk-degerler/formal/Erdos311And954HakemSoundness.lean` (`rosen_interval_integral_excess_0_to_8`, `decide`, 0 aksiyom, 0 sorry).

## Aday 2: Erdos-Szemeredi 3-Sunflower-Free Maksimum Aile Boyutu f(n) (Tao Constant 49a)
- **OEIS_ADAY**: `1,2,3,5,8,12,19 | Maximum cardinality f(n) of a 3-sunflower-free family of subsets of {1,...,n} (Erdos-Szemeredi 1978, Tao Optimization Constant 49a) for n=0..6 | erdos-kucuk-degerler/tools/erdos_szemeredi_49a_sunflower_exact.py`
- **Yerel ve Canli OEIS Kontrolu**: `hub_oeis_ara` (Ocak 2026) ve canli `site:oeis.org` (2026-12-02) taramasinda sunflower-free tanimli eslesme yok (A236397 agirlikli genislik-n tanimidir).
- **Bagimsiz Dogrulama**: Backtracking = Bitmask BF = OR-Tools CP-SAT = SciPy HiGHS MILP (n=0..6 OPTIMAL).
- **Lean 4 Kaniti**: `erdos-kucuk-degerler/formal/ErdosSzemeredi49aSunflowerProduct.lean` (`f_zero`, `f_one`, `f_two`, `f_not_supermultiplicative`, `antichain_product_threeSunflowerFree`; 0 sorry, 0 native_decide).

## Aday 3: Toplam 3-Sunflower-Free Kume Ailesi Sayisi T_3(n)
- **OEIS_ADAY**: `2,4,14,116,3628 | Total number T_3(n) of 3-sunflower-free families of subsets of {1,...,n} (empty petal allowed) for n=0..4 | erdos-kucuk-degerler/tools/erdos_szemeredi_49a_sunflower_exact.py`
- **Yerel ve Canli OEIS Kontrolu**: `hub_oeis_ara` `eslesme = 0` (Ocak 2026, 392,167 dizi) ve canli `site:oeis.org` 0 eslesme.

## Aday 4: Toplam 4-Sunflower-Free Kume Ailesi Sayisi T_4(n) ve Maksimum Boyut f_4(n)
- **OEIS_ADAY**: `2,4,16,240,38592 | Total number T_4(n) of 4-sunflower-free families of subsets of {1,...,n} for n=0..4 | erdos-kucuk-degerler/tools/erdos_szemeredi_49a_sunflower_exact.py`
- **OEIS_ADAY**: `1,2,4,7,12,21 | Maximum cardinality f_4(n) of a 4-sunflower-free family of subsets of {1,...,n} for n=0..5 | erdos-kucuk-degerler/tools/erdos_szemeredi_49a_sunflower_exact.py`
- **Yerel ve Canli OEIS Kontrolu**: `T_4(n)` icin `hub_oeis_ara` `eslesme = 0`; `f_4(n)` icin sunflower tanimli eslesme yok.

## Aday 5: Antichain (Sperner) 3-Sunflower-Free Maksimum Aile Boyutu f_anti(n)
- **OEIS_ADAY**: `1,1,2,3,4,7,11 | Maximum cardinality f_anti(n) of a 3-sunflower-free antichain (Sperner family) of subsets of {1,...,n} for n=0..6 | erdos-kucuk-degerler/tools/erdos_szemeredi_49a_sunflower_exact.py`
- **Yerel ve Canli OEIS Kontrolu**: Sunflower tanimli eslesme yok.

## Aday 6: Erdos Problem #573 Yasakli 4 ve 5 Dongulu Ekstremal Kenar Sayisi ex(n; {C_4, C_5}) (n = 1..12)
- **OEIS_ADAY**: `0,1,3,4,6,7,9,10,12,14,16,18 | Extremal number ex(n; {C_4, C_5}): maximum number of edges in an n-vertex simple graph containing neither C_4 nor C_5 as a subgraph (Erdos Problem 573) for n=1..12 | erdos-kucuk-degerler/tools/erdos_573_648_983_hakem_verifier.py`
- **OEIS_ADAY**: `0,2,5,7,11,13,17,20,24,29,32,36 | Combined extremal edge sum ex(n; {C_3, C_4}) + ex(n; {C_4, C_5}) for Erdos Problem 573 across n=1..12 | erdos-kucuk-degerler/tools/erdos_573_648_983_hakem_verifier.py`
- **Yerel OEIS Kontrolu**: `hub_oeis_ara` (392,167 dizi, Ocak 2026) uzerinde `0,1,3,4,6,7,9,10,12,14,16,18` ve bilesik toplam dizisi `0,2,5,7,11,13,17,20,24,29,32,36` aramalari `eslesme = 0` donmustur.
- **Lean 4.36.0 Kaniti**: `erdos-kucuk-degerler/formal/Erdos573_648_983_HakemSoundness.lean` (`T02_erdos573_c4c5_witnesses_n8_n9`, `T03_erdos573_c4c5_witnesses_n10_n11_n12`, `T04_erdos573_combined_sequence_1_to_12`).

## Aday 7: Erdos Problem #648 Azalan En Buyuk Asal Carpan Zinciri Sicrama Esikleri J(t) (t = 1..33, n <= 1500)
- **OEIS_ADAY**: `3,5,9,17,33,49,55,65,109,121,129,193,226,244,257,325,385,433,451,487,513,649,730,801,865,973,1025,1126,1153,1297,1401,1441,1459 | Least n such that g(n) = t in Erdos Problem 648, where g(n) is the maximum length t of a sequence 2 <= a_1 < a_2 < ... < a_t < n with strictly decreasing greatest prime factors P(a_1) > P(a_2) > ... > P(a_t) for t=1..33 | erdos-kucuk-degerler/tools/erdos_573_648_983_hakem_verifier.py`
- **Yerel OEIS Kontrolu**: `hub_oeis_ara` (392,167 dizi, Ocak 2026) uzerinde `3,5,9,17,33,49,55,65,109,121,129,193,226,244,257` ve `2,4,8,16,32,48,54,64,108,120,128,192,225,243,256` aramalari `eslesme = 0` donmustur.
- **Lean 4.36.0 Kaniti**: `erdos-kucuk-degerler/formal/Erdos573_648_983_HakemSoundness.lean` (`T05_erdos648_witness_chains_t5_to_t8`, `T06_erdos648_witness_chains_t9_t10_t11_t15`, `T07_erdos648_exact_dp_2_to_55`).

## Aday 8: Erdos Problem #983 Puruzsuzluk Esigi f(pi(n) + 1, n) (n = 2..24)
- **OEIS_ADAY**: `0,0,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4,4,4,5,5,5 | Erdos-Straus smoothness threshold f(pi(n)+1, n) in Erdos Problem 983 for n=2..24: least r such that every subset A of {1..n} of size pi(n)+1 admits a set S of r primes with more than r elements of A being S-smooth | erdos-kucuk-degerler/tools/erdos_573_648_983_hakem_verifier.py`
- **Yerel OEIS Kontrolu**: `hub_oeis_ara` (392,167 dizi, Ocak 2026) uzerinde `0,0,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4,4,4,5,5,5` aramasi `eslesme = 0` donmustur (`A400042` proposed taslaginin `n = 21..24` uzatmasidir).
- **Lean 4.36.0 Kaniti**: `erdos-kucuk-degerler/formal/Erdos573_648_983_HakemSoundness.lean` (`T08_erdos983_n15_to_20_exact_f_eq_4`, `T09_erdos983_n21_unit_core_f9_21_eq_4`, `T10_erdos983_n22_to_24_exact_f_eq_5`).

## Aday 9: Duplicate-Tail Ikili Merkle Agaci Ic Dugum (SHA-256) Sayisi D(n) (IS-BLG-E079DB7A, n = 1..20)
- **OEIS_ADAY**: `0,1,3,3,6,6,7,7,11,11,12,12,14,14,15,15,20,20,21,21 | Total number D(n) of internal node hash evaluations in a duplicate-tail binary Merkle tree on n leaves (where any odd trailing node is paired with itself at each reduction level), satisfying D(n) = (n - 1) + A080791(n - 1) for n=1..20 | erdos-kucuk-degerler/tools/zenodo_datasbom_lsri_merkle_hakem_verifier.py`
- **Yerel OEIS Kontrolu**: `hub_oeis_ara` (392,167 dizi, Ocak 2026) uzerinde `0,1,3,3,6,6,7,7,11,11,12,12,14,14,15,15` ve `1,3,3,6,6,7,7,11,11,12,12,14,14,15,15` aramalari `eslesme = 0` donmustur (`D(n) - (n - 1)` farki tam olarak `OEIS A080791(n - 1)` ile eslesir).
- **Lean 4.36.0 Kaniti**: `erdos-kucuk-degerler/formal/ZenodoDataSbomLsriMerkleTrust0.lean` (`dup_merkle_calls_1_to_20`, `rfc6962_merkle_calls_and_a080791_diff_1_to_20`, `rfc6962_step_conservation`; `decide` ve `omega`, 0 sorry).

## Aday 10: Etiketsiz Agaclarda Graf Yakma Sayisi (Graph Burning Number) Sayimi (n = 1..18, 206,775 Agac)
- **OEIS_ADAY**: `1,4,9,21,45,102,220,459,884,1607,2758,4544,7210,11119 | Number of unlabeled trees on n vertices with burning number b(T) = 3 for n = 5..18 | erdos-kucuk-degerler/tools/graph_burning_trees_census_n18.py`
- **OEIS_ADAY**: `2,13,90,415,1550,4981,14774,41415,112726 | Number of unlabeled trees on n vertices with burning number b(T) = 4 for n = 10..18 | erdos-kucuk-degerler/tools/graph_burning_trees_census_n18.py`
- **OEIS_ADAY**: `1,1,1,2,1,4,9,21,45,2,13,90,415,1550,4981,14774,2,20 | Number of unlabeled trees on n vertices attaining the conjectured extremal burning number b(T) = ceil(sqrt(n)) for n = 1..18 | erdos-kucuk-degerler/tools/graph_burning_trees_census_n18.py`
- **OEIS_ADAY**: `1,2,2,4,7,16,31,67,139,318,716,1741,4316,11025,28202,72732,187304,484365 | Sum of burning numbers b(T) over all unlabeled trees T on n vertices for n = 1..18 | erdos-kucuk-degerler/tools/graph_burning_trees_census_n18.py`
- **Yerel ve Canli OEIS Kontrolu**: `hub_oeis_ara` (392,167 dizi, Ocak 2026) ve canli `oeis.org` (402,173 dizi, Aralik 2026) taramasinda 4/4 dizi icin `eslesme = 0` (OEIS A263322 tum graflar, A369278 bagli graflar icindir; etiketsiz agaclar icin kayit yoktur).
- **Bagimsiz Dogrulama**: Yontem A (bitmask top ortme) = Yontem B (bagimsiz BFS mesafe matrisi + DFS) uzerinde n=1..12 (987/987 agac) birebir eslesme; n=1..18 toplam agac sayilari OEIS A000055 ile birebir uyumlu (206,775 agac, 0 karsi-ornek).
- **Lean 4.36.0 Kaniti**: `erdos-kucuk-degerler/formal/GraphBurningTreesExtremal.lean` (`spider_sym_not_k_burnable` ve `spider_sym_k_plus_1_burnable` tum k >= 2 icin evrensel b(S(k,...,k)) = k + 1 kaniti; `sumOdd_eq_sq`, `path_exceeds_k_balls`; `census_row_conservation` sonlu tablo aritmetigi `decide` ile).

## Aday 11: Etiketsiz Agaclarda Guc Baskinlik Sayisi (Power Domination Number, PMU Gozlemlenebilirligi) Sayimi (n = 1..24, 63,242,256 Agac)
- **OEIS_ADAY**: `1,3,11,28,74,169,386,817,1701,3366,6516,12153,22170,39294,68255,115868,193253,316345,509997 | Number of unlabeled trees on n vertices with power domination number gamma_P(T) = 2 (Haynes-Hedetniemi-Hedetniemi-Henning 2002) for n = 6..24 | erdos-kucuk-degerler/tools/power_domination_trees_census.py`
- **OEIS_ADAY**: `1,6,29,112,400,1282,3844,10808,28835,73380,179199,421482,958278,2111799,4522082,9428780 | Number of unlabeled trees on n vertices with power domination number gamma_P(T) = 3 for n = 9..24 | erdos-kucuk-degerler/tools/power_domination_trees_census.py`
- **OEIS_ADAY**: `1,1,1,2,3,7,14,34,77,192,462,1167,2957,7667,20007,52962,140928,378254,1020346,2768965,7547440,20665688,56792378,156625189 | Sum of power domination numbers gamma_P(T) over all unlabeled trees T on n vertices for n = 1..24 | erdos-kucuk-degerler/tools/power_domination_trees_census.py`
- **OEIS_ADAY**: `1,1,1,2,3,1,3,11,1,6,29,2,13,81,3,29,222,6,68,623,11,163,1742,23 | Number of unlabeled trees on n vertices attaining the extremal power domination bound gamma_P(T) = max(1, floor(n/3)) for n = 1..24 (at n = 3k equals OEIS A000055(k)) | erdos-kucuk-degerler/tools/power_domination_trees_census.py`
- **Yerel ve Canli OEIS Kontrolu**: `hub_oeis_ara` (392,167 dizi, Ocak 2026) ve canli `site:oeis.org` (2026-12-02) taramasinda 4/4 dizi icin `eslesme = 0` (`gamma_P(T) = 1` sutunu OEIS A058984(n-1) orumcek agaclari, satir toplamlari OEIS A000055(n), `n = 3k` ekstremal kosegeni OEIS A000055(k) ile birebir ortusur).
- **Bagimsiz 3-Yontemli Dogrulama**: Yontem A (Polya-DP monoid uretec fonksiyonu, n=1..24, 63,242,256 agac) = Yontem B (tekil agac DP, n=1..18, 205,004 agac) = Yontem C (kaba kuvvet PMU gozlem simulasyonu, n=1..11, 436 agac); 0 ust sinir ihlali.
- **Lean 4.36.0 Kaniti**: `erdos-kucuk-degerler/formal/PowerDominationTreesExtremal.lean` (`path_power_dom_one`, `spider_power_dom_one`, `double_pendant_corona_block_hit`, `double_pendant_corona_no_smaller_pds`, `double_pendant_corona_upper_bound` tum n/m/k/H icin evrensel kanitlar; `census_row_conservation_n1_to_24` sonlu tablo aritmetigi `decide` ile; `-DwarningAsError=true`, exit=0).
