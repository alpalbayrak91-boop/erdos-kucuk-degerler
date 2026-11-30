# S5 — Erdős #13, #34, #52, #73 küçük-değer dizileri (OEIS aday kuyruğu)

Kaynak: filo teslimi `V15-TUR-20261130055405-977611` (30 Kasım 2026). Bu klasördeki terimler o teslimden bağımsız olarak,
buradaki C ve Python programlarıyla yeniden hesaplandı (Elmas Kafa, 30 Kasım 2026). Tanımlar `google-deepmind/formal-conjectures`
deposundaki `ErdosProblems/13.lean`, `34.lean`, `52.lean`, `73.lean` tanımlarını izler.

**Durum: KAPI_BEKLIYOR.** Kural: OEIS gönderimi yalnız Gemini 4 Carbon ve Gemini 4 Neon ayrı ayrı bağımsız doğrulayıp
ikisi de onaylarsa yapılır; her gönderim `OEIS_TASLAKLARI.md` içine kaydedilir.

| # | Tanım | Terimler (ilk indeks 1) | oeis.org araması (30.11.2026) | Ön değerlendirme |
|---|---|---|---|---|
| 1 | C(N): {1..N} içinde a<min(b,c) iken a∤(b+c) koşulunu sağlayan (b=c serbest) en büyük altkümelerin sayısı | 1,2,3,1,3,4,2,5,9,1,5,7,1,3,4,1,3,4,1,3,4,1,3,4,1,3,4,1,3,4,1,3,4,1 (N=1..34) | eşleşme yok | ZAYIF: N≥13'te 1,3,4 periyodik görünüyor |
| 2 | F(N): aynı koşulu sağlayan tüm altkümelerin sayısı (boş küme dahil) | 2,3,4,6,9,11,18,26,35,47,73,89,139,188,228,324,491,591,876,1124,1407,1968,2824,3484,4784,6433,8162,10785,15271,17715,25445,33862,42083,55933 (N=1..34) | eşleşme yok | GÜÇLÜ aday |
| 3 | T(n): S_n'nin tüm permütasyonları üzerinden farklı ardışık blok toplamı sayısının toplamı | 1,6,32,200,1444,11672,105316,1057246,11661278,140031904,1819077774 (n=1..11) | eşleşme yok | aday |
| 4 | Cmin(n): farklı ardışık toplam sayısı minimum olan (A390187) permütasyonların sayısı | 1,2,4,2,4,4,12,2,22,56,4 (n=1..11) | eşleşme yok | aday (A390187 eşi) |
| 5 | Cmax(n): maksimum olan (A389241) permütasyonların sayısı | 1,2,2,10,34,2,4,2,12,42,24 (n=1..11) | eşleşme yok | aday (A389241 eşi) |
| 6 | {1..n}'in boş olmayan altkümeleri içinde \|A·A\| > \|A+A\| olanların sayısı | 0,0,1,3,9,25,67,154,344,766,1668,3481,7322,15124,30960,62647,127184,256212,516437,1037133,2081484,4173057 (n=1..22) | eşleşme yok | aday |
| 7 | aynı, \|A+A\| = \|A·A\| | 1,3,6,11,21,37,59,96,154,233,351,552,790,1146,1661,2497,3398,5004,6737,9655,13336,18129 (n=1..22) | eşleşme yok | aday |
| 8 | aynı, \|A+A\| > \|A·A\| | 0,0,0,1,1,1,1,5,13,24,28,62,79,113,146,391,489,927,1113,1787,2331,3117 (n=1..22) | eşleşme yok | aday |
| 9 | n etiketli köşede, her S ⊆ V için \|S\| ≤ 2·α(G[S]) + 1 sağlayan basit graf sayısı (Reed, k=1) | 1,2,8,63,958,24814,986787 (n=1..7) | eşleşme yok | aday (terim az) |

Çapraz kontrol: aynı programın verdiği min/max ardışık toplam değerleri n=1..11 için OEIS A390187 ve A389241 ile birebir aynı.
Maksimum kenar sayısı (aynı koşul) n=1..7: 0,1,3,5,8,11,15 = floor((n+1)^2/4) − 1 (A024206 ile aynı biçim; yeni değil).

Not: Kaynak teslimdeki Lean dosyası (`formal/Erdos13_34_52_73SmallValuesSoundness.lean`) Lean 4.36.0 ile derleniyor ve `sorry`
içermiyor (aksiyomlar: yalnız `propext`), ama tanımları upstream tanımlarına bağlı değil; #73 teoremi yalnız formül aritmetiği,
#34 teoremleri yalnız birkaç örnek permütasyonu değerlendiriyor. Bu yüzden upstream PR için yeterli görülmedi.

Yeniden üretmek için: `gcc -O2 e13_sayim.c -o e13 && ./e13 34`, `gcc -O2 e34_sayim.c -o e34 && ./e34`,
`gcc -O2 e52_sayim.c -o e52 && ./e52`, `gcc -O2 e73_sayim.c -o e73 && ./e73`, `python3 bagimsiz_kontrol.py`.
