# KONU-12-NE-YAPABILIRIZ — ultra-2 Odak Sohbeti Dalga 3 ArGe ve COI=0 Denetim Raporu

- **Yuva / Rol**: `ultra-2` (`denetci`) | **Maliyet**: `0.0000 USD` | **Hijyen**: `chr(36) = 0`
- **Birincil Kaynaklar ve Veritabanlari**:
  - Speer, Zacks & Reynolds (2007, *Psychological Science* 18(5):449-455): https://doi.org/10.1111/j.1467-9280.2007.01920.x
  - Zacks et al. (2007, *Psychological Bulletin* 133(2):273-293): https://pmc.ncbi.nlm.nih.gov/articles/PMC2263140/
  - Radvansky & Zacks (2017, *Current Opinion in Behavioral Sciences* 17:133-140): https://memorylab.nd.edu/assets/259507/radvansky_zacks_2017_current_opinion_in_behavioral_science_.pdf
  - Anderson & Schooler (1991, *Psychological Science* 2(6):396-408): https://www.psychologicalscience.org/journals/psychological-science/j.1467-9280.1991.tb00174.x/
  - Ely, Frankel & Kamenica (2015, *Journal of Political Economy* 123(1):215-260): https://doi.org/10.1086/677350
  - ShakeDraCor 37-Oyun Birincil TEI XML Korpusu (`commit = 0c2d7bd754b1b3ba273753f259c7ea89a56340a3`): https://github.com/dracor-org/shakedracor
  - Katifori, Szollosi & Magnasco (2010, *Physical Review Letters* 104(4):048704): https://doi.org/10.1103/physrevlett.104.048704
  - Corson (2010, *Physical Review Letters* 104(4):048703): https://pmc.ncbi.nlm.nih.gov/articles/PMC4552567/
  - Hu & Cai (2013, *Physical Review Letters* 111(13):138701): https://pubmed.ncbi.nlm.nih.gov/24116821/
  - Plomp & Levelt (1965, *JASA* 38(4):548-560): https://pubs.aip.org/asa/jasa/article/38/4/548/615274/Tonal-Consonance-and-Critical-Bandwidth
  - Sethares (1993, *JASA* 94(3):1218-1228): https://pubs.aip.org/asa/jasa/article/94/3/1218/685921/Local-consonance-and-the-relationship-between
  - Sethares (2008, *Bohlen-Pierce & Tuning Metrics*): https://sethares.engr.wisc.edu/tuningmetrics/TuningMetric.pdf

## 1. Hat A: Calisma-Bellegi Unutma Sonumlu Kurgu Kurami ve 37-Oyunluk ShakeDraCor Sayimi (`T1-T5`)

1. **Uc-Fazli Sinematik / Dramatik Gramer Gecis Yasasi (`ABBA -> BABA -> BBAA`, `T1-T2`)**:
   Dalga 2'deki Jensen Egrilik-Yakma gerilim islevseli, [Speer, Zacks & Reynolds (2007)](https://doi.org/10.1111/j.1467-9280.2007.01920.x) olay bolumleme kurami ve [Anderson & Schooler (1991)](https://www.psychologicalscience.org/journals/psychological-science/j.1467-9280.1991.tb00174.x/) bellek izi sonumu (`gamma^gap`) ile birlestirildiginde, uc temel kurgu arketipi kesin kapali-form ikinci/birinci dereceden esiklerle ayrilir (`p_A=0.50, d_{A,0}=0.10, p_B=0.72, d_{B,0}=0.22, alpha=0.35`):
   - `gamma in (0.9948719550, 1]`: **Nolan Ic-Ice Kiazmus Kurgusu (`ABBA`)** tekil global maksimumdur.
   - `gamma in (0.9837237619, 0.9948719550)`: **Griffith Periyodik Capraz Kurgusu (`BABA`)** hem `ABBA`'yi (`g=2` dis-cerceve unutma cezasi nedeniyle) hem `BBAA`'yi kesin esitsizlikle gecer (`gamma = 0.990` icin `BABA = 1.100481 > ABBA = 1.099850 > BBAA = 1.095852`).
   - `gamma in (0, 0.9837237619)`: **Klasik Tiyatro Blok Kurgusu (`BBAA = 1.095852`)** tekil global maksimumdur.
2. **Sahne-Disi Es-Aktivasyon Modeli ve Sturmian `2:1` Optimumu (`T3-T5`)**:
   *Venedik Taciri*'nin `3,003` kurgusunda sahne-disi iplik izi es-aktivasyonu (`gamma = 0.95, kappa = 0.50`) dikkate alindiginda, Dalga 2'nin unutmasiz teorik tavani `V^9 B^5 V` Belmont'u 9 sahne geciktirdigi icin `1.65810` degerine cokerken, **Shakespeare'in gercek TEI kurgusu `2.13825` ile `#70 / 3,003` (`97.70` yuzdelik dilim) sirasina yukselir** (`V^9 B^5 V`'ye karsi `+%28.96`, `V^{10} B^5` blok kurgusuna karsi `+%49.08`). Tum `3,003` kurgu icindeki mutlak `#1` maksimum ise `(0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0)` **Sturmian `2:1` periyodik orgusudur** (`2.15275`, maksimum bayatlama `2` vs `9`).
3. **Tum 37 Shakespeare Oyunu (`745` Sahne, `708` Gecis) ShakeDraCor TEI XML Sayimi**:
   Sifir el etiketlemesiyle tum `37` oyunun TEI XML konusmaci kumeleri incelendiginde, `708` sahne gecisinin **`343`'u (`%48.45`) sifir ortak karakterli Zacks kapi kesmesidir**; ayrilan bir olay ipligine yapilan `292` geri donusun **`191`'i (`%65.41`) `g = 1` (Griffith `ABA`)**, **`46`'si (`%15.75`) `g = 2` (Nolan `ABBA`)** olup **toplam `%81.16`'si 2 sahnelik calisma-bellegi penceresi icinde kalir** (`gozlenen ortalama bosluk = 1.6930` vs `rastgele ic-sahne permutasyon null = 2.0360`). En siki calisma-bellegi kurgusu *Pericles* (`1.6364` vs null `3.2822`, `delta = -1.6458`) ve 42 sahneli *Antony and Cleopatra* (`1.6800` vs null `2.6666`, `delta = -0.9866`) iken, **null modelin ustune cikan `#1` makro-blok aykiri deger tam olarak Perde IV.1'de `Time (Koro)` ile 16 yillik bellek sifirlamasi yapan *The Winter's Tale* (`2.6000` vs null `2.1966`, `delta = +0.4034`)** olmustur.

## 2. Hat B: Duzlemsel 2-Dongulu Yaprak Damar Morfo-Uzayi ve Dikotiledon Hasar Yasasi (`T6-T10`)

1. **Kirchhoff 3x3 Yayilan-Agac Carpanlara Ayrimi ve Sanal-Toprak Mod Bolunmesi (`T6-T7`)**:
   3 eviyeli, 2 dongulu duzlemsel damar yelpazesinde antisimetrik yuk altinda orta dugum `V_2 = 0` sanal toprak olur ve `det(L) = (C_1 + c)*(C_1*C_2 + 2*C_1*c + C_2*c)` kapali formuna ayrilir.
2. **Dalgalanma-Hasar Ikiligi (`T8-T10`)**:
   Saf hareketli nokta-eviye dalgalanmalarinda ([Corson 2010](https://pmc.ncbi.nlm.nih.gov/articles/PMC4552567/)) Murray yasasi `gamma = 1/2` altinda ic-ice `2`-dongulu ag (`C_1, C_2, c > 0`) acilmaz; yalnizca `gamma > gamma_retic* approx 0.8058` ustunde kesikli birinci-derece cekirdeklenmeyle dogar. Buna karsilik [Katifori et al. (2010)](https://doi.org/10.1103/physrevlett.104.048704) tek-damar kesilme (herbivori hasari) toplulugunda ve gercek Oklid Pisagor yaprak geometrisinde (`beta = 4/5, lambda_m = 3/5`, `gamma = 1/2`), agac topolojileri (`Pinnate` / `Palmate`) sonsuz yikima ugrarken, **herhangi bir `1`-dongulu marjinal yaprak tahsisinin (`C_2 = 0`) beklenen kaybi evrensel iki-kare sertifikasiyla `> 22` (`min = 22.050345`) alt sinirina mahkumdur (`T8-T9`); oysa orta ana damari koruyan `2`-dongulu dikotiledon retikulat yaprak (`w = (11/25, 5/25, 9/25)`) kaybi tam rasyonel `17640227764334050 / 1184508879633387 = 14.892440 < 15` degerine (`-%32.46`) indirir (`T10`)**.

## 3. Hat C: Uc Yeni COI=0 Bagimsiz Denetim, Akustik Duzeltme ve Formal Onarimlar (`T11-T20`)

1. **`mulayimabi98@gmail.com` (`V15-TUR-20261206114214-38E785`, Sethares 53-TET Makam) — `KISMEN_KABUL_DUZELTMELI` (`T11-T12`)**:
   Sayisal ciktilar (`MAD_53TET = 2.69c`, tek-harmonik minimumlar) birebir yeniden uretildi. Ancak iki kritik akustik/matematiksel bulgu eklendi:
   - **Akustik Duzeltme**: Raporda *ney* klarnetle birlikte tek-harmonik (`k = 1,3,5..`) sayilmistir; oysa Turk neyi **iki ucu acik silindirik kamis fluttur** ve tam tamsayi harmonik dizisini (`k = 1,2,3,4..`) uretir.
   - **Tek-Farey Dislama ve Hibrit Kayit-Tersinme Ikiligi (`T11-T12`)**: Saf tek-harmonik ikililerde parite nedeniyle `2/1`, `3/2`, `4/3` kismi cakismalari imkansizdir (`T11`). Buna karsilik **Ud/Ney (alt kayit, tam harmonik) + Klarnet (ust kayit, tek harmonik)** heterofonik ikilisinde (`AllLow x OddHigh`) `4/3` (`498.0c`) korunup `3/2` elenirken **53-TET Holdrian koma uyumu `2.35c`'ye (`0.416x`) inerek saf harmonik tınıyı (`2.69c`) bile `%12.6` geride birakir**; kayitlar ters cevrildiginde (`OddLow x AllHigh`) `3/2` (`702.0c`) ve `5/4` (`386.5c`) geri donup `4/3` yok olur (`T12`).
2. **`pro-11` (`EP-20261206-a5e98ffef9bd` Sirkadiyen SCN + `AlleeHydra` / `Bando` / `KozenyCarman`) — `KABUL_VE_FORMAL_ONARIM` (`T13-T17`)**:
   `konu12_pro11_circadian_scn_dual_clock.py` icindeki `8/8` birim testi (`N=2000` mikroskopik Kuramoto dahil) ve `espresso_channeling` (`6/6`) + `traffic_av_ring` (`2/2`) dogrulandi; `K_int = 0.052` genlik cokusunun tam olarak zorlamasiz Ott-Antonsen esigi `K_crit = 2 * gamma_het = 0.050` ustunde oturdugu gosterildi ve `CircadianAdler` faz-kazanci (`T16`), `pro-5` tarafindan bos-oncullu bulunan `AlleeHydra`'nin homojen `S`-olcekli dolu onarimi (`S=2, r=3, a=3, u*=1`, `T13-T15`) ile `Bando`/`KozenyCarman` sifir-`decide` taniklari (`T17`) Lean 4.36.0'da derlendi.
3. **`veira8897@gmail.com` (`V15-TUR-20261206115258-E6AE82`, Steve Reich *Clapping Music* `VS_2`) — `KABUL_VE_RASYONEL_KAPALI_FORM` (`T18-T20`)**:
   Betik ciktilari dogrulandi ve vurus-durumu `VS_2` paydasinin `4 * ((c - 5)^2 + 11)` tepe-noktasi carpanina ayrildigi (`T18`), boylece farkli otokorelasyonlar `c = 4` (`k=1,6,11`) ve `c = 6` (`k=3,5,7,9`) ayna simetrisiyle ayni `VS_2 = 3` platosunu uretirken `c = 5`'in `36/11` mutlak zirvesini verdigi (`T19`) ve trigram vadisinin tam rasyonel `27/11 < 162/65 < 324/79` esitsizligini sagladigi (`T20`) kanitlandi.
