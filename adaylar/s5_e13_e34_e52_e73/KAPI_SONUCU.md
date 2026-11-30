# OEIS ikili kapı sonucu ve Erdos #52 n=23 uzlaşı denetimi (30 Kasım 2026)

Hakemler birbirinin çıktısını görmeden aynı istemi aldı: Gemini 4 Carbon (High) ve Gemini 4 Neon (High), AGY CLI üzerinden.
Ham çıktılar VM'de: `~/alplab-devir/elmas_danis_carbon_agy_20261130.txt`, `~/alplab-devir/elmas_danis_neon_agy_20261130.txt`.
PG17 kayıtları (`IS-OEIS-52-N23-UZLASI`): `public.alplab_oeis_adaylari` (`OEIS-S5-01..09`) ve `public.alplab_oeis_hakem_kayitlari` (`hakem_id = 9..26`).

| # | PG17 Aday Kodu | Dizi | Carbon | Neon | Kapı ve Uzlaşı Durumu |
|---|---|---|---|---|---|
| 1 | `OEIS-S5-01-E13-CN` | #13 C(N) | RED (#9) | RED (#10) | RED (N>=13'te 1,3,4 periyodu) |
| 2 | `OEIS-S5-02-E13-FN` | #13 F(N) | ONAY (#11) | DUZELT (#12) | DUZELT: N=1..42 iki hakemde tam uyumlu; tanım b=c serbest (upstream 13.lean'de b!=c yok), klasik a<b<c ayrımı ve a(0)=1 netleştirilmeli |
| 3 | `OEIS-S5-03-E34-TN` | #34 T(n) | ONAY (#13) | ONAY (#14) | GECTI (`IKILI_ONAYLI`), n=1..12 (n=12: 25465910680, iki hakem birebir aynı) |
| 4 | `OEIS-S5-04-E34-CMIN` | #34 Cmin(n) | DUZELT (#15) | ONAY (#16) | GECMEDI (`NEON_ONAY`): n=1..12 tam uyumlu; ofset a(0)=1 + n=14..15 uzatması istendi |
| 5 | `OEIS-S5-05-E34-CMAX` | #34 Cmax(n) | DUZELT (#17) | ONAY (#18) | GECMEDI (`NEON_ONAY`): n=1..12 tam uyumlu; ofset a(0)=1 + n=14..15 uzatması istendi |
| 6 | `OEIS-S5-06-E52-PRODGT` | #52 \|AA\|>\|A+A\| | ONAY (#19) | DUZELT (#20) | `TERIM_UYUSMAZLIGI` KOK NEDENI COZULDU: n=1..22 dört kodda aynı; n=23 gerçek değer `8361038` (Carbon 512-bit taşmasıyla `8348351`); n=24..26 ikili C/C++ ile `16736016, 33495955, 67031827`. Baskın tümleyen olduğu için ikinci dalga |
| 7 | `OEIS-S5-07-E52-EQ` | #52 \|A+A\|=\|AA\| | ONAY (#21) | ONAY (#22) | `TERIM_UYUSMAZLIGI` KOK NEDENI COZULDU: n=1..22 dört kodda aynı; n=23 gerçek değer `23801` (Neon + 2 bağımsız C/C++ sayımı), Carbon `30817` (`23801 - 5671 + 12687` 512-bit taşma kayması); n=24..26: `34218, 47644, 62784` |
| 8 | `OEIS-S5-08-E52-SUMGT` | #52 \|A+A\|>\|AA\| | ONAY (#23) | ONAY (#24) | `TERIM_UYUSMAZLIGI` KOK NEDENI COZULDU: n=1..22 dört kodda aynı; n=23 gerçek değer `3768` (Neon + 2 bağımsız C/C++ sayımı), Carbon `9439` (`3768 + 5671` 512-bit taşma kayması); n=24..26: `6981, 10832, 14252` |
| 9 | `OEIS-S5-09-E73-REEDK1` | #73 Reed k=1 graf sayısı | ONAY (#25) | ONAY (#26) | GECTI (`IKILI_ONAYLI`), n=1..8 (n=7: 986787, n=8: 55179262, iki hakem birebir aynı). Carbon'un n=9,10 (`4169370352, 418914327146`) terimleri tek kaynaklı |

## Erdos #52 `n=23` Ayrışmasının (`9439` vs `3768`) Kesin Kök Neden Kanıtı (`IS-OEIS-52-N23-UZLASI`)

1. **Kaynak Kod Kusuru (`uint64_t prod_mask[8]` = 512-bit taşması):**
   Carbon hakeminin C++ betiğinde (`extend_34_52.cpp`, `sha256=86b68548d102c0933a3076a4fa3b11c5f25499ab6f78452cc83d21732026f72c`, satır 150) çarpım kümesi bit maskesi `n <= 22` (`22 * 22 = 484 < 512`) varsayımıyla `uint64_t prod_mask[8]` (`8 * 64 = 512` bit, indeks `0..511`) olarak tanımlanmış, ancak `main()` içinde `run_erdos52(23)` çağrılmıştır.
   - `{1..23} x {1..23}` içindeki `512` sınırını aşan **tek** çarpım çifti `(23, 23)` olup `23 * 23 = 529 = 8 * 64 + 17` değerindedir (`22 * 23 = 506 < 512`).
   - `x = 23` eklendiğinde `nst.prod_mask[529 >> 6]` yani `nst.prod_mask[8]` yazması yığın üzerinde hemen arkadaki `uint8_t elems[24]` dizisinin üzerine taşmış (`max_n = 23` yaprak düğüm olduğu için çökme üretmemiş) ve satır 168'deki `for (int w = 0; w < 8; ++w)` döngüsü `529` elemanını hiç saymamıştır.
   - Tek elemanlı `{23}` kümesi satır 225'te `dfs52` dışından doğrudan `eq` sınıfına eklendiğinden etkilenmemiş; `23` içeren ve `|A| >= 2` olan tüm `2^22 - 1 = 4,194,303` altkümede `|A*A|` tam `1` eksik ölçülmüştür.

2. **Tam Sınır Geçiş Muhasebesi ve Sessiz Korunum Yasası:**
   `max(A) = 23` ve `|A| >= 2` koşulunu sağlayan `4,194,303` altkümenin gerçek fark sınıflarına dağılımı:
   - `|AA| - |A+A| >= 2`: `4,175,294` altküme (`-1` kayıptan sonra da `gt` içinde kalır)
   - `c_plus1` (`|AA| - |A+A| == 1`): `12,687` altküme (`-1` kayıpla `gt` sınıfından `eq` sınıfına düşer)
   - `c_zero` (`|AA| - |A+A| == 0`): `5,671` altküme (`-1` kayıpla `eq` sınıfından `lt` sınıfına düşer)
   - `|AA| - |A+A| <= -1`: `651` altküme (`lt` içinde kalır)

   Böylece Carbon'un ürettiği üçlü tam sayı hassasiyetinde yeniden üretilir:
   - `gt_carbon(23) = 8,361,038 - 12,687 = 8,348,351`
   - `eq_carbon(23) = 23,801 - 5,671 + 12,687 = 30,817`
   - `lt_carbon(23) = 3,768 + 5,671 = 9,439`
   Üç sınıfın toplamı her iki durumda da `8,388,607 = 2^23 - 1` kaldığından Carbon'un satır 249'daki `pg[n] + eq[n] + sg[n] != (1ULL << n) - 1` kontrolü hatayı yakalayamamıştır.

3. **Çift Algoritmalı `n = 1..26` Kesin Uzatma ve Biçimsel Doğrulama:**
   - `adaylar/s5_e13_e34_e52_e73/e52_n25_uzlasi_denetci.cpp` (`PROD_WORDS = 12`, 768-bit `static_assert` korumalı OpenMP C++17) ve `e52_sayim_paralel.c` (`P[700]` bayt dizili bağımsız C) `n = 1..26` aralığında (`67,108,863` boş olmayan altküme) birebir aynı sonuçları vermiştir:
     - `n = 23`: `(8361038, 23801, 3768)`
     - `n = 24`: `(16736016, 34218, 6981)`
     - `n = 25`: `(33495955, 47644, 10832)`
     - `n = 26`: `(67031827, 62784, 14252)`
   - `formal/Erdos52BitsetTruncationReconciliation.lean`: Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, sıfır aksiyom) ile 9 genel (`forall`) yapısal teorem ve açıkça etiketlenmiş 3 sonlu (`rfl`) tanık doğrulaması derlenmiştir.
   - `tools/is_oeis_52_n23_uzlasi_verifier.py` ve `tests/test_is_oeis_52_n23_uzlasi_verifier.py`: saf Python `n = 1..13` referans sayımı ve `n = 1..26` mutabakat testleri eklendi.

Gönderim durumu: OEIS hesabı aynı anda en fazla 3 aktif taslağa izin veriyor. A400028, A400041 ve A400042 hâlâ taslak ve Erdős #934 sırada önde. Yer açılınca öncelik #934, ardından ikili onaylı `OEIS-S5-09-E73-REEDK1` (#9) ve `OEIS-S5-03-E34-TN` (#3); #7 ve #8 için `n = 1..22` terimleri dört kaynakta ortak olup `n = 23..26` uzatması Carbon ikinci tur doğrulamasına hazırdır.
