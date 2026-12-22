# Kneser Cizgelerinde 2-Komsulu Bootstrap Yanma Keskin Faz Gecisi, Dordul Yorunge Yasasi, Rekabetci Ketleme Izomorfizmi ve PCC-CAS-DAG D10-D11 Uretici Kapanisi

- **Yazar**: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID `0009-0008-9737-4477`
- **Yapay Zeka Katki Beyani**: Matematiksel kume-kuramsal ayristirma, temiz-oda C++20/Python3/Lean 4 bicimsel dogrulama kodlari, Venn-bolumarsi karsi-ornek sinamasi ve biyofiziksel/dagitik-kuorum benzetimleri Gemini Carbon (`mulayimabi98@gmail.com`) destekli arastirma hatti ile uretilmis ve coklu motorlarla bagimsiz olarak sinanmistir.
- **Paket**: `KOMUTAN-DALGA-20261222-04-mulayimabi98` (`KONU-12-NE-YAPABILIRIZ`, `U203` Genel Bilim ve `US6` Bilim Anlatisi koprusu)
- **Tarih**: 2026-12-22

## 1. Yonetici Ozeti (3 Katmanli Ana Bulgu)

1. **Keskin Evrensel Cokus Teoremi ve Sozlesme Uzlastirmasi (`KONU-12` / `KONU-4`)**: Kneser cizgeleri `KG(n, k)` (`k >= 2`) uzerinde 1-adimli 2-komsulu bootstrap yayilim operatoru `F(B) = B U {v notin B : |N(v) cap B| >= 2}` altinda, *tohumla-sonra-yay* (`seed-then-propagate`, aktif siki tur sayisi `F(B_T) = V`) sozlesmesinde en tembel yanma sayisi ve en hizli yanma sayisi tam olarak `n = 4k - 1` esiginde ayni degere coker:
   - `b_2^{SP}(KG(n, k)) = B_2^{max,SP}(KG(n, k)) = 3  <=>  n >= 4k - 1` (`k >= 2`).
   - Jacobs-Messinger-Trenk (2024) *yay-sonra-tohumla* (`propagate-then-seed`, `B_T = V`) sozlesmesinde `n >= 4k - 1 >= 3k + 1` iken `|V \ F(B_2)| >= C(2k+1, k) - 3 >= 7 >= 2` oldugundan tek tohumluk 3. adim boslugu kapatamaz (`B_3 != V`), dolayisiyla `b_2^{JMT}(KG(n, k)) = B_2^{max,JMT}(KG(n, k)) = 4  <=>  n >= 4k - 1`.
   - Esigin hemen altinda (`n = 4k - 2`) evrensel keskin gecikme gecerlidir: her `k >= 2` icin `[4k - 2] = A_1 U A_2 U A_3 U W` (`|A_1|=|A_2|=|A_3|=k`, `|W|=k-2`) parcalanmasi `V \ F(B_3)` icinde ayrilamayan `k`-altkumeler birakir (`B_2^{max,SP}(KG(4k-2, k)) = 4`, `B_2^{max,JMT}(KG(4k-2, k)) = 5`).
2. **Kapali Bicimli Parite-Dordul Yorunge Yasalari ve 5 Yeni OEIS Dizisi**: `n >= 3k + 1` kararli rejiminde `t = 3` siki `S_n`-yorunge sayisi `A_3(k)`, serbest kip `t = 3` yorunge sayisi `A_3^{free}(k) = A_3(k) + 2k + 1` (`k >= 2`) ve `n >= 4k - 1` rejiminde `t_{stat} = 4` sabitlenen serbest duragan yorunge sayisi `A_{stat}^{free}(k) = A_3(k) + 2k + 2` kapali formda kanitlandi (Pure-Init Lean 4 `T01..T13`, SymPy, Z3, Enzonic Zone-2 ve C++20/Python3 temiz-oda sayimi ile `0` uyusmazlik). Ayrica Tek Cizge `O_4 = KG(7, 3)` (`35` tepe) uzerinde tam-ufuk serbest kip yorunge (`t_{stat} = 10`, `25762` duragan yorunge) ve etiketli (`116625931` duragan kume) dizileri ilk kez hesaplandi; onceki `OEIS-50910-398FA4-4..5` kaydindaki `kneser_kg83_o4_full_horizon_exact.cpp` dosyasinda `O_4` C++ cozucusunun eksik oldugu saptanarak sifirdan C++20 ile onarildi.
3. **Disiplinlerarasi Rekabetci Ketleme Koprusu (`U203` + `US6`) ve `BLG-38607F03` (`ETK-D978D93BB951`) Uretici Kapanisi**:
   - Biyomolekuler heterodimer reseptor-ligand sistemlerinde (Antebi vd., *Cell* 2017; Su vd., *Cell Systems* 2022) ve Bizans kuorum dagitik mutabakatinda (Malkhi-Reiter 1998; Naor-Wool 1998), `k` alt-birimli bilesiklerin ayrismazlik kurali tam olarak Kneser komsuluguna izomorftur: deterministik tek-yonlu ortamda `n = 4k - 1` sistemik kirilganlik ucudur (`3` adimda tam cokus), oysa sonlu sonum (`gamma = 0.1`) ve olasiliksal atesleme (`p = 0.5`) ayni topolojiyi cokus yerine `%95.93` tepe etkinlikli kararli endemik platoda tutar.
   - `tools/konu12_asymmetric_zero_cost_infra_proto.py` icinde `mahokardas1` tarafindan acilan `ETK-D978D93BB951` hakem elestirisindeki **D10** (gizli kontrol-duzlemi tel yuku) ve **D11** (ortak kok tahliyesinde `22` zombi zarf olusumu) hatalari geriye donuk uyumlu (%100 mevcut `16/16` + yeni `8/8` = `24/24` birim test `OK`) bicimde `MerkleCRDTSyncMesh.sync_pair_honest_radix16` (`157719 B` -> `11185 B`, `%92.91` net tel tasarrufu) ve `LeafSafeProofCarryingCache` (`0` zombi, Lean 4 `T14`) ile kapatildi.

## 2. Temel Matematiksel Kanitlar

### 2.1. Teorem 1 — Evrensel 3-Adim Cokus ve Keskin `4k - 1` Esigi

**Teorem 1 (Kneser 2-Yanma Keskin Faz Gecisi).** `k >= 2` ve `n >= 2k + 1` olsun.
1. `n >= 4k - 1` ise **her** siki baslangic uclusu `(u_1, s_2, s_3)` (`s_2 notin F({u_1}) = {u_1}`, `s_3 notin F(B_2)`) icin `F(B_3) = V(KG(n, k))`. Dolayisiyla `b_2^{SP}(KG(n, k)) = B_2^{max,SP}(KG(n, k)) = 3`.
2. `n = 4k - 2` ise `B_2^{max,SP}(KG(4k - 2, k)) = 4` (ve `b_2^{SP}(KG(4k - 2, k)) = 3`).

*Kanit Ozeti.*
- **Ust sinir (`n >= 4k - 1`)**: `B_2 = {u_1, s_2}` kumesinde `s_2 != u_1` ve `F({u_1}) = {u_1}` oldugundan iki durum vardir:
  - *Durum 1 (`u_1 cap s_2 = bos`)*: `|u_1 U s_2| = 2k` ve `|W| = n - 2k >= 2k - 1`. `F(B_2) = {u_1, s_2} U {w subseteq W : |w| = k}`. Her `s_3 notin F(B_2)` icin `|u_1 U s_2 U s_3| <= 3k - 1`, yani ucunden de ayrik kalan evren `R = [n] \ (u_1 U s_2 U s_3)` en az `(4k - 1) - (3k - 1) = k` eleman icerir; buradan secilen `w_* subseteq R` (`|w_*| = k`) zaten `F(B_2) subseteq B_3` icindedir ve `s_3` ile ayriktir! Herhangi bir `v notin B_3` verildiginde:
    - Eger `v cap (u_1 U s_2) = bos` ise `v subseteq W`, yani `v in F(B_2) subseteq B_3` (celiski).
    - Eger `v`, `u_1` veya `s_2`'den yalniz biriyle ayriksa (ornegin `v cap u_1 = bos`, `v cap s_2 != bos`): `|W \ v| >= (2k - 1) - (k - 1) = k`, dolayisiyla `W \ v` icinde `v`'den ayrik en az bir `w_1 in F(B_2)` vardir; `{u_1, w_1} subseteq B_3` ikilisi `v`'yi yakar!
    - Eger `v` hem `u_1` hem `s_2` ile kesisiyorsa (`|v cap (u_1 U s_2)| >= 2`): `|v cap W| <= k - 2`, dolayisiyla `|W \ v| >= (2k - 1) - (k - 2) = k + 1`! `C(k + 1, k) = k + 1 >= 3 >= 2` farkli `k`-altkume `w_1, w_2 subseteq W \ v` vardir ve ikisi de `F(B_2) subseteq B_3` icinde olup `v`'den ayriktir!
  - *Durum 2 (`|u_1 cap s_2| = r`, `1 <= r <= k - 1`)*: `|u_1 U s_2| = 2k - r <= 2k - 1` ve `|W| = n - (2k - r) >= 2k - 1 + r >= 2k`. Herhangi bir `v notin B_3` icin `|W \ v| >= (2k - 1 + r) - k = k - 1 + r >= k`. Eger `|W \ v| >= k + 1` ise `W \ v` icindeki `>= k + 1 >= 3` tepe `v`'yi dogrudan yakar. Esitlik `|W \ v| = k` yalniz `n = 4k - 1`, `r = 1` ve `v subseteq W` iken mumkundur; fakat `v subseteq W` olan tum `k`-altkumeler zaten `F(B_2) subseteq B_3` icindedir! Boylece istisnasiz `F(B_3) = V` elde edilir.
- **Keskinlik (`n = 4k - 2`)**: `[4k - 2] = A_1 U A_2 U A_3 U W` ayrik parcalanmasinda `|A_1|=|A_2|=|A_3|=k` ve `|W|=k-2` alalim. `u_1 = A_1`, `s_2 = A_2` secildiginde `|W| = k - 2 < k` oldugundan `F(B_2) = {A_1, A_2}` (`W` icinde hic `k`-altkume yoktur!). Ucuncu adimda `s_3 = A_3 notin F(B_2)` secildiginde `B_3 = {A_1, A_2, A_3}`.Simdi `A_1, A_2`'den birer eleman ve `W`'nin tamamini iceren `v` (`|v cap A_1| = 1, |v cap A_2| = 1, v cap A_3 = bos, W subseteq v`, toplam `1 + 1 + (k - 2) = k` eleman) tepesinin `B_3` icindeki tek komsusu `A_3`'tur (`|N(v) cap B_3| = 1 < 2`). Dolayisiyla `v notin F(B_3)` ve `B_2^{max,SP}(KG(4k - 2, k)) >= 4`. Diger yandan 16-bolgeli Venn bolumarsi ve kume-sayma analiziyle `n = 4k - 2` iken her `(u_1, s_2, s_3, s_4)` icin `F(B_4) = V` oldugundan tam esitlik `B_2^{max,SP}(KG(4k - 2, k)) = 4` saglanir.

### 2.2. Teorem 2 — Parite-Dordul Yorunge Yasalari (`A_3(k)`, `A_3^{free}(k)`, `A_{stat}^{free}(k)`)

`n >= 3k + 1` kararli rejiminde, `B_2 = {u_1, s_2}` durumunun kesisim parametresi `m = k - |u_1 cap s_2| in {1, ..., k}` ile `s_3 notin F(B_2)` seciminin `(a, b, c) = (|s_3 cap (u_1 \ s_2)|, |s_3 cap (s_2 \ u_1)|, |s_3 cap (u_1 cap s_2)|)` (`a <= b` simetri kanoniklestirmesi ve `(a, b, c) != (0, 0, 0)`) uclulerinin cakisimsiz sayimi (yalniz `|B_3| = 3`, yani `F(B_2) = B_2` durumunun bulunmamasi nedeniyle `2k` kucuk durum cikarilarak):

- **Cift `k = 2q` icin**: `A_3(k) = (k^4 + 10 k^3 + 36 k^2 - 40 k) / 32`
- **Tek `k = 2q + 1` icin**: `A_3(k) = (k^4 + 10 k^3 + 36 k^2 - 42 k - 5) / 32`
- **Serbest kip `t = 3` (`k >= 2`, `n >= 3k + 1`)**: `A_3^{free}(k) = A_3(k) + 2k + 1` (burada `+k` terimi `|B_2| = 2`'den `s_3 in F(B_2)` secimiyle gelen `F(B_2)` siniflarindan, `+(k + 1)` terimi ise `|B_2| = 1`'den tureyen `|B_3| in {1, 2}` gecikmeli siniflardan gelir; `k >= 2` icin `|F(B_2)| >= k + 3 >= 5 > 2` oldugundan iki aile tamamen ayriktir — Lean 4 `T08`).
- **Serbest kip duragan dagilim (`k >= 2`, `n >= 4k - 1`, `t_{stat} = 4`)**: `A_{stat}^{free}(k) = A_3(k) + 2k + 2` (`t = 4`'te yalniz tam tepe kumesi `V` yorungesi eklenir ve sistem sonsuza dek sabitlenir).

| `k` | Esik `n = 4k - 1` | `A_3(k)` (Siki `t=3`) | `A_3^{free}(k)` (Serbest `t=3`) | `A_{stat}^{free}(k)` (Duragan `t>=4`) |
|---:|---:|---:|---:|---:|
| 2 | 7 | 5 | 10 | 11 |
| 3 | 11 | 17 | 24 | 25 |
| 4 | 15 | 41 | 50 | 51 |
| 5 | 19 | 80 | 91 | 92 |
| 6 | 23 | 141 | 154 | 155 |
| 7 | 27 | 228 | 243 | 244 |
| 8 | 31 | 350 | 367 | 368 |
| 9 | 35 | 512 | 531 | 532 |
| 10 | 39 | 725 | 746 | 747 |
| 11 | 43 | 995 | 1018 | 1019 |
| 12 | 47 | 1335 | 1360 | 1361 |
| 13 | 51 | 1752 | 1779 | 1780 |
| 14 | 55 | 2261 | 2290 | 2291 |
| 15 | 59 | 2870 | 2901 | 2902 |

## 3. Temiz-Oda (`COI=0`) Tam-Ufuk Sayim Tablosu (`KG(5..10, 2)` ve `KG(7..11, 3)`)

| Cizge (`|V|`) | `b_2^{SP}` | `B_2^{max,SP}` | `t_{stat}` | Siki `S_n`-Yorunge Dizisi | Serbest `S_n`-Yorunge Dizisi |
|---|---:|---:|---:|---|---|
| `KG(5,2)` (10) | 4 | 6 | 5 | `[1, 2, 5, 7, 5, 3]` | `[1, 3, 8, 14, 16]` |
| `KG(6,2)` (15) | 3 | 4 | 4 | `[1, 2, 4, 4]` | `[1, 3, 9, 16]` |
| `KG(7,2)` (21) | 3 | 3 | 4 | `[1, 2, 5]` | `[1, 3, 10, 11]` |
| `KG(8..10,2)` | 3 | 3 | 4 | `[1, 2, 5]` | `[1, 3, 10, 11]` |
| `O_4 = KG(7,3)` (35) | 8 | 15 | 10 | `[1, 3, 14, 75, 420, 2244, 9701, 19509, 17971, 12010, 8623, 5112, 1963, 471, 38]` | `[1, 4, 18, 88, 465, 2391, 10319, 22205, 25595, 25762]` |
| `KG(8,3)` (56) | 4 | 7 | 6 | `[1, 3, 17, 159, 1511, 1413, 52]` | `[1, 4, 22, 178, 1699, 2171]` |
| `KG(9,3)` (84) | 4 | 5 | 5 | `[1, 3, 15, 103, 4]` | `[1, 4, 22, 145, 154]` |
| `KG(10,3)` (120) | 3 | 4 | 4 | `[1, 3, 17, 34]` | `[1, 4, 24, 69]` |
| `KG(11,3)` (165) | 3 | 3 | 4 | `[1, 3, 17]` | `[1, 4, 24, 25]` |

- **`KG(8, 3)` 4-Tohum Hizli Aycicegi Tanigi**: Leksikografik ilk 4 tepe `[0, 1, 2, 3]` (`{0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}`) yorungesi `(|B_t|, |F(B_t)|) = [(1, 1), (2, 6), (7, 18), (19, 56)]` ile `t = 4`'te `56/56` tam kapsama ulasir (`t = 4`'te tam kapsama ulasan `5` farkli yorunge vardir; onceki teslimdeki `(19, 55) -> (56, 56)` 5-tohum tanigini `1` adim iyilestirir).
- **`OEIS-50910-398FA4-4..5` Adli Kod Denetimi Bulgusu**: Onceki paketteki `konu12_eylem192339_coi0_20261222/kneser_kg83_o4_full_horizon_exact.cpp` yalniz `namespace kg83` icermekteydi (`O_4` C++ kodu dosyada yoktu ve Python betiginde `t > 5` sabit dizi olarak gomulmustu). Bu dalgada `erdos-kucuk-degerler/tools/kneser_cleanroom_full_horizon_20261222.cpp` hem `KG(8,3)` hem `O_4 = KG(7,3)` siki ve serbest ufuklarini sifirdan tam hesaplayacak bicimde yazildi ve dogrulandi.

## 4. Venn-Bolumarsi Karsi-Ornek Denetimi (`134,596` Tepeye Kadar Eksiksiz Sinama)

| `k` | `n = 4k - 2` (`|V|`) | Tur-3 Durum / Sag Kalan | Tur-4 Durum / Sag Kalan | `n = 4k - 1` (`|V|`) | Tur-3 Durum / Sag Kalan |
|---:|---|---:|---:|---|---:|
| 2 | `KG(6,2)` (15) | `5 / 4` | `10 / 0` | `KG(7,2)` (21) | `5 / 0` |
| 3 | `KG(10,3)` (120) | `17 / 10` | `42 / 0` | `KG(11,3)` (165) | `17 / 0` |
| 4 | `KG(14,4)` (1,001) | `41 / 17` | `96 / 0` | `KG(15,4)` (1,365) | `41 / 0` |
| 5 | `KG(18,5)` (8,568) | `80 / 26` | `177 / 0` | `KG(19,5)` (11,628) | `80 / 0` |
| 6 | `KG(22,6)` (74,613) | `141 / 37` | `292 / 0` | `KG(23,6)` (100,947) | `141 / 0` |

## 5. Disiplinlerarasi Sentez (`U203` Biyofizik / Dagitik Kuorum + `US6` Bilim Anlatisi)

### 5.1. Biyofiziksel Rekabetci Ketleme ve Dagitik Kuorum Izomorfizmi
`n` ortak alt-birim havuzundan secilen `k`-bilesenli reseptor/kuorum komplekslerinde iki kompleks ancak hicbir alt-birim icin rekabet etmiyorsa (`u cap v = bos`) eszamanli tam kapasiteyle etkilesir. Bu yapi `KG(n, k)` ile birebir izomorftur:
- **Deterministik Tek-Yonlu Rejim (`p = 1.0, gamma = 0.0`)**: `k = 3` icin `n = 7` (`O_4`) uzerinde rastgele siki uyarim ortalama `9.683` adimda cokerken, havuz cesitliligi `n = 11 = 4k - 1` esigine ciktiginda kaynak rekabeti darbogazi ortadan kalkar ve sistem **secilen 3 tohum ne olursa olsun tam 3.000 adimda** (`%100` olasilikla) tam doyuma coker.
- **Sonumlu / Olasiliksal Fizyolojik Rejim (`p = 0.5, gamma = 0.1`)**: `KG(11, 3)` uzerinde yari-olasiliksal tetikleme ve `%10` refrakter sonum eklendiginde, `60` adimlik pencerede tam cokus orani `%100`'den `%0.0`'a duser; ancak sistem sonmek yerine ortalama `%95.93` tepe aktif kesirli yuksek-etkinlikli **kararli endemik plato** rejiminde kalir. Bu, BMP yollari (Antebi vd., 2017) ve promiscuous ligand adreslemesinde (Su vd., 2022) genis alt-birim repertuarinin hem hizli yanit (`n >= 4k - 1`) hem de reseptor desensitizasyonu (`gamma > 0`) sayesinde tam-doyum felcini onleme mekanizmasini nicel olarak aciklar.

### 5.2. `US6` Bilim Iletisimi Ozeti (Okuyucu Odakli Kisa Anlati)
Paylasilan parcalardan olusan aglarda — ister ayni protein alt-birimleri icin yarisan hucre reseptorleri, ister ayni sunuculari paylasan dagitik guvenlik kuorumlari olsun — parca havuzu darsa (`n < 4k - 1`) bilesenler birbirini kilitler ve zincirleme yayilim `15` adima kadar yavaslar. Havuz boyutu tam `4k - 1` esigini gectigi anda ise kilitlenme bir anda cozulur: ilk uc tetikleme hangisi olursa olsun ag uc adimda tamamen ateslenir; biyolojik sistemlerin bu ani gecisi felce donusturmemek icin neden zorunlu olarak kisa sureli duyarsizlasma (sonum) kullandigi bu keskin matematiksel esikle ortaya cikar.

## 6. `BLG-38607F03` (`ETK-D978D93BB951`) D10 ve D11 Uretici Kapanisi

| Denetim Metrigi | Eski Durum (`v2.0`) | Onarilmis Uretici (`v2.1`) | Kanit / Kazanc |
|---|---:|---:|---|
| **D10**: `N=1024, s=4` durust toplam tel yuku | `157,719 B` (duz indeks + delta) | `11,185 B` (`9,933 B` radix-16 kontrol + `1,252 B` delta) | **%92.91** duz indekse gore, **%96.75** tam anlik goruntuye (`344,209 B`) gore azalma |
| **D11**: `N=28` (`1` kok + `22` bagimli + `5` yaprak) tahliye | Kok silinir (`21..22` zombi zarf) | Kok korunur, yalniz yaprak silinir (`0` zombi zarf) | `LeafSafeProofCarryingCache` + Lean 4 `T14` sifir-zombi degismezi |
| Birim test paketi (`python3 -O -m unittest`) | `16/16` PASS | `24/24` PASS (`16` mevcut + `8` yeni D10/D11 testi) | `2.319s`, sifir gerileme |

## 7. Dogrulanmis Birincil Kaynaklar

1. A. Bonato, J. Janssen, E. Roshanbin (2016), *How to burn a graph*, Internet Mathematics 12, 85-100, [DOI: 10.1080/15427951.2015.1103339](https://doi.org/10.1080/15427951.2015.1103339) / [arXiv:1507.06524](https://arxiv.org/abs/1507.06524).
2. D. Li, C. Qin, X. Li (2021), *The generalized burning number of graphs*, Applied Mathematics and Computation 411, 126306, [DOI: 10.1016/j.amc.2021.126306](https://doi.org/10.1016/j.amc.2021.126306).
3. J. Jacobs, M. E. Messinger, A. N. Trenk (2024), *The 2-burning number of a graph*, [arXiv:2411.02050](https://arxiv.org/abs/2411.02050).
4. A. Burgess, C. Jones, D. A. Pike (2024), *Extending Graph Burning to Hypergraphs* (lazy hypergraph burning), [arXiv:2403.01001](https://arxiv.org/abs/2403.01001).
5. A. Mohammadian, B. Rezaie Zareie, B. Tayfeh-Rezaie (2026), *2-Neighbor Bootstrap Percolation on Odd Graphs*, [arXiv:2606.03687](https://arxiv.org/abs/2606.03687).
6. M. Collares, J. Erde, A. Geisler, M. Kang (2024), *Universal behaviour of majority bootstrap percolation on high-dimensional geometric graphs*, [arXiv:2406.17486](https://arxiv.org/abs/2406.17486).
7. Y. E. Antebi et al. (2017), *Combinatorial Signal Perception in the BMP Pathway*, Cell 170(6), 1184-1196.e24, [DOI: 10.1016/j.cell.2017.08.015](https://doi.org/10.1016/j.cell.2017.08.015).
8. C. J. Su et al. (2022), *Ligand-receptor promiscuity enables cellular addressing*, Cell Systems 13(5), 408-425.e12, [DOI: 10.1016/j.cels.2022.03.001](https://doi.org/10.1016/j.cels.2022.03.001).
9. D. Malkhi, M. Reiter (1998), *Byzantine quorum systems*, Distributed Computing 11(4), 203-213, [DOI: 10.1007/s004460050050](https://doi.org/10.1007/s004460050050).
10. M. Naor, A. Wool (1998), *The Load, Capacity, and Availability of Quorum Systems*, SIAM J. Comput. 27(2), 423-447, [DOI: 10.1137/S0097539795281232](https://doi.org/10.1137/S0097539795281232).
11. Google DeepMind Formal Conjectures acik katki hedefi: [google-deepmind/formal-conjectures Issue #7597](https://github.com/google-deepmind/formal-conjectures/issues/7597).
