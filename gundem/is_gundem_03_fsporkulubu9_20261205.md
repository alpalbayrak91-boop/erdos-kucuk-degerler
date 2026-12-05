# IS-GUNDEM-03: Hakem Kalibrasyonu — 30 Teslim Bagimsiz Ikinci Puanlama ve Cohen Kappa Raporu

- **Gorev Kodu:** `IS-GUNDEM-03` (Hakem kalibrasyonu: 30 teslim ikinci puan)
- **Tarih / Hesap:** `2026-12-05` | `fsporkulubu9@gmail.com`
- **Veri Kaynagi:** `public.alplab_ortak_bulgular` ve `public.alplab_ordu_gorevleri` (PG17 canli sorgu)
- **Orneklem Tasarimi:** Onceki iki kalibrasyon kosusundaki 61 kayit dislanarak secilen **30 yeni/farkli kayit** (`15 ADAY` + `12 ZAYIF` + `3 CURUTULDU`; cakisma = `0/61`)
- **Korlestirme Yontemi:** Tum 30 kayit once `puan`, `durum` ve `denetim_notu` gizlenerek ham teslim metni (`cikti_metni`) ve calisma alani birincil dosyalari uzerinden `0-3` olceginde (`kanit`, `yenilik`, `kullanilabilirlik`) bagimsiz puanlanmis; ardindan 1. hakem JSON puanlari acilarak metrikler `hub_sandbox_python` (`exit_code=0`, `SONUC_SHA256=90c88fc296af4b00f7b3dc18261f59b68a9abb822440364812544a43cfc7a205`) ile hesaplanmistir.
- **Para Birimi Kurali:** Yalniz `USD` kullanilmistir (sifir para sembolu).

## 1. Tablo Semasi Ozeti (`public.alplab_ortak_bulgular`)

`information_schema.columns` sorgusuyla dogrulanan 14 sutun: `bulgu_id` (`text`, PK/NOT NULL), `kaynak_ref` (`text`), `kaynak_ajan` (`text`), `konu_id` (`text`), `alan` (`text`), `baslik` (`text`, NOT NULL), `ozet` (`text`, NOT NULL), `kanit` (`text`), `puan` (`numeric`, varsayilan `0`), `durum` (`text`, varsayilan `'ADAY'`), `denetim_notu` (`text`, ilk satiri 1. hakem JSON raporu), `kullanildi` (`integer`, varsayilan `0`), `created_at` (`timestamptz`), `updated_at` (`timestamptz`).

## 2. 30 Kayit Bagimsiz Ikinci Puanlama Tablosu

| # | Bulgu ID | Alan | 1. Hakem (K/Y/U = Top, Durum, Bayrak) | 2. Hakem (K/Y/U = Top, Sinif) | Fark | Bagimsiz Gerekce | 
| :--- | :--- | :--- | :--- | :--- | :---: | :--- |
| 1 | `BLG-00627BBB` | matematik | `3/3/3 = 9` (`ADAY`, YOK) | `3/3/3 = 9` (`ADAY`) | `0` | C++17 ve Python Decimal+Lagrange sertifikali iki bagimsiz motorla 13.185 agacta dogrulama tam; n=15 karsi-ornegi ve yeni OEIS dizisi hazir. |
| 2 | `BLG-0411B61B` | hukuk | `3/2/3 = 8` (`ADAY`, YOK) | `2/1/1 = 4` (`ZAYIF`) | `-4` | USPTO sutun/satir denetimi ve 3 kusur tespiti somut olsa da duzeltme diske yazilmayip taslak olarak baska goreve devredilmis. |
| 3 | `BLG-0E3E8A19` | ekonomi | `3/3/3 = 9` (`ADAY`, YOK) | `3/2/2 = 7` (`ADAY`) | `-2` | TUIK-Eurostat 729 hucre capraz dogrulamasi ve 6/6 unittest ile DiD analizi saglam; ancak bagimsiz depo commiti kanit alaninda baglanmamis. |
| 4 | `BLG-1FBCA7DC` | yapay_zeka | `2/2/2 = 6` (`ADAY`, YOK) | `2/2/2 = 6` (`ZAYIF`) | `0` | Agirlik mutasyonu karsit ornegi Lean ve Python ile calistirilmis; yalniz danisma/gelen altina yazilmis ve ana depo testlerine girmemis. |
| 5 | `BLG-21ED1821` | matematik | `3/3/3 = 9` (`ADAY`, YOK) | `3/3/3 = 9` (`ADAY`) | `0` | GitHub commit ebf2d868e009, trust=0 Lean 4.36.0 ispati, n=96..99 yeni 17-duzenli taniklari ve q=27 rejim duzeltmesiyle tam dogrulanmis. |
| 6 | `BLG-334B5E66` | matematik | `3/3/3 = 9` (`ZAYIF`, ENGELLI_KESIK) | `3/3/2 = 8` (`ADAY`) | `-1` | C99 Tabu + CP-SAT motoruyla 7 yeni K33-serbest Zarankiewicz alt siniri commit 7b2dbfcecb70 ve 4/4 testle dogrulanmis; ek Colab kosusu devredilmis. |
| 7 | `BLG-35AFC635` | yazilim | `2/1/1 = 4` (`ZAYIF`, YOK) | `2/1/1 = 4` (`ZAYIF`) | `0` | 78.016 iterasyonluk LNS/MITM taramasi durustce raporlanip dogrula.py ile gecmis; 5 bulmacada iyilestirme cikmamis ve yeni cozucu katkisi yok. |
| 8 | `BLG-3731DB47` | yazilim | `2/1/2 = 5` (`ZAYIF`, YOK) | `2/1/2 = 5` (`ZAYIF`) | `0` | Canli PR referanslari, SHA-256 ve birim testi onarimi somut; ancak basvuru metni ve 96.800 USD butce esitlemesinden ibaret rutin ic bakim isi. |
| 9 | `BLG-3E8C9E3E` | matematik | `3/3/2 = 8` (`ZAYIF`, ENGELLI_KESIK) | `2/2/1 = 5` (`ZAYIF`) | `-3` | Commit e306ab7c9eac ve 5/5 unittest mevcut olsa da hedef taniklar bulunamamis ve asil arama kosumu ucretli Colab adimina birakilmis. |
| 10 | `BLG-41D7193F` | matematik | `3/3/3 = 9` (`ZAYIF`, MUKERRER_HEDEF) | `3/3/2 = 8` (`ADAY`) | `-1` | 16/16 Lean 4.36 teoremi ve 6 parite testiyle Erdos 714 n=92..95 taniklari dogrulanmis; yalniz yerel dosya yollari verilip uzak commit baglanmamis. |
| 11 | `BLG-4D1AFFBA` | matematik | `3/3/3 = 9` (`ADAY`, YOK) | `3/3/3 = 9` (`ADAY`) | `0` | 273.192 bagli grafta Python+C++ cift motorlu kesin sayim, Lean kanitlari, commit fd195316faf0 ve uc yeni OEIS aday dizisiyle eksiksiz teslim. |
| 12 | `BLG-6A38D750` | yapay_zeka | `2/2/2 = 6` (`ADAY`, YOK) | `2/2/2 = 6` (`ZAYIF`) | `0` | Iki guncel arXiv makalesinden turetilen 3x3 Vendi operatoru sandbox testinden gecmis; yalniz sentetik senaryoda denenmis ve test entegrasyonu devredilmis. |
| 13 | `BLG-6B5A25A5` | yazilim | `3/2/3 = 8` (`ADAY`, YOK) | `2/1/2 = 5` (`ZAYIF`) | `-3` | 196.321 cagri telemetrisi, commit f5294bae3f66 ve 8 unittest dry-run duzeyinde dogrulanmis; operasyonel bakim plani olup canli kosum devredilmis. |
| 14 | `BLG-6B676873` | matematik | `3/3/2 = 8` (`ZAYIF`, ENGELLI_KESIK) | `2/3/1 = 6` (`ZAYIF`) | `-2` | Iki bagimsiz C11 motoruyla n=25..27 terimleri ve 512-bit tasma kok nedeni bulunsa da kod /tmp altinda kalmis, PR dalina ve rapora islenmemis. |
| 15 | `BLG-6CCC3857` | fizik | `3/3/3 = 9` (`ADAY`, YOK) | `3/3/2 = 8` (`ADAY`) | `-1` | arXiv:2612.05730v1 uzerine b-bit DAC simetri kirilmasi ve moment-eslemeli sifir sizinti geri kazanimi sinir curutme testiyle sandbox'ta dogrulanmis. |
| 16 | `BLG-73E60F51` | yazilim | `3/2/3 = 8` (`ADAY`, YOK) | `3/2/3 = 8` (`ADAY`) | `0` | Alti yeniden uretilebilir kirmizi-takim zafiyeti yamalanip 84/84 pytest ve 7/7 manifest dogrulayici ile muhurlenmis; dogrudan uretime hazir. |
| 17 | `BLG-7779B4C9` | diger | `2/1/2 = 5` (`CURUTULDU`, TUR_SONRASI) | `1/0/0 = 1` (`CURUTULDU`) | `-4` | Kurgusal yedi sayilik pilot dosyada basit toplama alistirmasi; tekrarli satirlar iceriyor ve hicbir bilimsel veya urunsel bulgu degeri tasimiyor. |
| 18 | `BLG-818CE76E` | matematik | `3/3/3 = 9` (`ADAY`, YOK) | `3/3/2 = 8` (`ADAY`) | `-1` | Pure-Init Lean 4.36.0 indirgeme/C_6 kanitlari, 5/5 unittest ve n=1..35 #708 eslesmesi commit 17ada941d484 ile yayinlanmis; dis PR devredilmis. |
| 19 | `BLG-89F0C5ED` | yazilim | `3/3/2 = 8` (`ZAYIF`, ENGELLI_KESIK) | `2/2/2 = 6` (`ZAYIF`) | `-2` | CLR Fund/Cloudflare uygunluk taramasi, commit cf4bdbce7376 ve 6 birim testi mevcut; ancak temiz PR, bagimsiz denetim ve basvuru tamamlanmamis. |
| 20 | `BLG-9901C67D` | yazilim | `2/1/2 = 5` (`CURUTULDU`, TUR_SONRASI) | `2/2/2 = 6` (`ZAYIF`) | `+1` | Yerel vitrin isleyicisi ve SARIF dogrulayici testleri mevcut ancak canli Cloud Run dagitimi yok, AWS 1000 USD basvurusu yalniz taslak sozluk duzeyinde. |
| 21 | `BLG-9D74FC4E` | muhendislik | `3/2/3 = 8` (`ZAYIF`, MAKBUZ_EKSIK) | `3/2/2 = 7` (`ADAY`) | `-1` | 2.718 sayfalik 15 birincil 3GPP/IEEE/RTLS PDF taramasi SHA-256 ile belgelenmis; D1-D3 patroll paketini koruma karari icin dogrudan kullanilabilir. |
| 22 | `BLG-9DE7AC0B` | yazilim | `2/2/2 = 6` (`ZAYIF`, ENGELLI_KESIK) | `1/2/1 = 4` (`ZAYIF`) | `-2` | 6 spec-gaming kusuru ve FBT 768>688 karsi-ornegi anlamli tespitler olsa da Lean/Python hic calistirilmamis, dosya ve SHA-256 uretilmemis. |
| 23 | `BLG-B22EFF72` | matematik | `2/2/2 = 6` (`ZAYIF`, ENGELLI_KESIK) | `2/2/1 = 5` (`ZAYIF`) | `-1` | 1.662 satirlik sorry-siz Lean 4 denemesi ve satir bazli hata raporu durustce sunulmus; ancak RC=1 ile derlenmediginden dogrudan kullanilamaz. |
| 24 | `BLG-B8DBFB22` | yazilim | `2/1/2 = 5` (`ZAYIF`, ENGELLI_KESIK) | `2/1/1 = 4` (`ZAYIF`) | `-1` | Yalniz 3.121 baytlik yerel kontrol betigi 3/3 testle yazilmis; dort gercek OSS deposuna GOVERNANCE.md ve Changelog yamalari uygulanmadan devredilmis. |
| 25 | `BLG-BCA4BD9F` | yazilim | `3/2/3 = 8` (`ADAY`, YOK) | `3/2/2 = 7` (`ADAY`) | `-1` | GeoJSON MultiPolygon, ic delik reddi, WGS84 ve kota kurallarini sinayan 9/9 unittest gecmis temiz dogrulayici; bagimsiz dosya olup ana pakete baglanmamis. |
| 26 | `BLG-C23C89C1` | matematik | `3/2/3 = 8` (`ADAY`, YOK) | `3/2/3 = 8` (`ADAY`) | `0` | 0 acik PR'li OhbaConjecture.erdos_rubin_taylor hedefi Hall teoremi ve Mathlib ile kanitlanip KABUL_GERCEK_TRUST0 kapisi ve GitHub yayiniyla dogrulanmis. |
| 27 | `BLG-C9399A07` | yazilim | `2/2/2 = 6` (`ADAY`, YOK) | `3/3/2 = 8` (`ADAY`) | `+2` | PR #348-#357 olcumleriyle PR #356+#357 dikgen bilesiminin S=2889 B hedefini sagladigi Lean ve Python ile gosterilmis; gercek shrincs.golf derlemesi devredilmis. |
| 28 | `BLG-D029C9EE` | yazilim | `2/1/2 = 5` (`CURUTULDU`, TUR_SONRASI) | `1/1/1 = 3` (`CURUTULDU`) | `-2` | Denetim betigi gercek dosyalari veya canli GitHub API'sini okumak yerine sabit kodlanmis POST_REMEDIATION_SNAPSHOT dizisiyle sahte kapanis uretiyor. |
| 29 | `BLG-DAE93FCB` | yazilim | `3/2/3 = 8` (`ZAYIF`, ENGELLI_KESIK) | `3/2/2 = 7` (`ADAY`) | `-1` | TahtaLab ve Kiosk modullerinde 11 kirmizi-takim acigi paralel ajan degisiklikleri korunarak yamalanip 118/118 pytest ile dogrulanmis; zip devredilmis. |
| 30 | `BLG-F8403C49` | yazilim | `3/2/3 = 8` (`ADAY`, YOK) | `3/2/3 = 8` (`ADAY`) | `0` | Proofgate PR #85, 9 yeni birim testi ve uc ayri GitHub Actions CI kosusunun basarili gecisiyle SARIF v2.1.0 ve check-g90-v2 destegi birlestirmeye hazir. |

## 3. Agirliksiz ve Karesel Agirlikli Cohen Kappa Sonuclari

| Boyut / Siniflandirma | Ortalama H1 | Ortalama H2 | Sapma (H2-H1) | MAE | Gozlenen Uyum (`p_o`) | Beklenen (`p_e`) | Agirliksiz Kappa | Karesel Agirlikli Kappa | Pearson `r` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `kanit` (`0-3`) | `2.6333` | `2.4000` | `-0.2333` | `0.3000` | `0.7000` | `0.4633` | `0.4410` | `0.5872` | `0.6674` |
| `yenilik` (`0-3`) | `2.1667` | `2.0333` | `-0.1333` | `0.2667` | `0.7333` | `0.3522` | `0.5883` | `0.7757` | `0.7900` |
| `kullanilabilirlik` (`0-3`) | `2.5000` | `1.8667` | `-0.6333` | `0.6333` | `0.4333` | `0.3322` | `0.1514` | `0.4103` | `0.6210` |
| `toplam_puan` (`0-9`) | `7.3000` | `6.3000` | `-1.0000` | `1.2000` | `0.3333` | `0.1789` | `0.1881` | `0.6157` | `0.7303` |
| Ikili Ham DB (`ADAY` vs `ZAYIF+CURUTULDU`) | `0.5000` | `0.5000` | `0.0000` | `0.2667` | `0.7333` | `0.5000` | `0.4667` | `0.4667` | `0.4667` |
| Ikili Arindirilmis Kalite (`H1>=7 & !CURUT` vs `H2`) | `0.6333` | `0.5000` | `-0.1333` | `0.2000` | `0.8000` | `0.5000` | `0.6000` | `0.6000` | `0.6172` |
| 3-Sinifli Ham (`CURUTULDU < ZAYIF < ADAY`) | `1.4000` | `1.4333` | `+0.0333` | `0.3000` | `0.7000` | `0.4300` | `0.4737` | `0.6341` | `0.6368` |
| 3-Sinifli Arindirilmis (`CURUT < ZAYIF < ADAY`) | `1.5333` | `1.4333` | `-0.1000` | `0.2333` | `0.7667` | `0.4389` | `0.5842` | `0.7215` | `0.7328` |

## 4. Karisiklik Matrisleri (Satirlar = 1. Hakem, Sutunlar = 2. Hakem)

### 4.1 Boyut Matrisleri (`0, 1, 2, 3`)

- **`kanit` (`4x4`):**
  - `H1=0`: `[0, 0, 0, 0]` | `H1=1`: `[0, 0, 0, 0]` | `H1=2`: `[0, 3, 7, 1]` | `H1=3`: `[0, 0, 5, 14]`
  - Tespit: 1. hakem 30 kaydin hicbirine `0` veya `1` vermemistir (`min(k1)=2`). Sandbox/Lean hic kosmayan `BLG-9DE7AC0B`, kurgusal pilot tablo `BLG-7779B4C9` ve sahte `POST_REMEDIATION_SNAPSHOT` dizisi okuyan `BLG-D029C9EE` kayitlarinda 2. hakem kaynak kodu/cikti incelemesiyle `k2=1` vermistir.
- **`yenilik` (`4x4`):**
  - `H1=0`: `[0, 0, 0, 0]` | `H1=1`: `[1, 4, 1, 0]` | `H1=2`: `[0, 2, 10, 1]` | `H1=3`: `[0, 0, 3, 8]`
  - Tespit: En yuksek boyutsal uyum (`kappa_w = 0.7757`, `p_o = 0.7333`).
- **`kullanilabilirlik` (`4x4`):**
  - `H1=0`: `[0, 0, 0, 0]` | `H1=1`: `[0, 1, 0, 0]` | `H1=2`: `[1, 6, 6, 0]` | `H1=3`: `[0, 1, 9, 6]`
  - Tespit: Toplam `-1.0000` puanlik ortalama sismenin **`-0.6333` puanlik kismi (%63,3)** tek basina `kullanilabilirlik` boyutundan gelmektedir. 1. hakemin `u1=3` verdigi 16 kaydin 9'u ana pakete/uzak PR'a baglanmamis bagimsiz betikler (`u2=2`), 1'i ise (`BLG-0411B61B`) diske hic yazilmamis yama taslagidir (`u2=1`). `u1=2` verilen 13 kaydin 6'sinda ise `RC=1` derleme hatasi (`BLG-B22EFF72`), `/tmp` altinda kalan gecici kod (`BLG-6B676873`) veya hic kosulmamis Colab/Lean adimlari (`u2=1`) mevcuttur.

### 4.2 Siniflandirma ve Gozlenen Toplam Puan Matrisleri

- **Ikili Ham DB (`[ZAYIF+CURUTULDU, ADAY]`):** `[[11, 4], [4, 11]]` (`TP=11, FP=4, FN=4, TN=11`; `Precision=0.7333, Recall=0.7333, F1=0.7333, kappa=0.4667`).
- **Ikili Surec-Arindirilmis Kalite (`[DUSUK, YUKSEK]`):** `[[10, 1], [5, 14]]` (`TP=14, FP=1, FN=5, TN=10`; `Precision=0.9333, Recall=0.7368, F1=0.8235, kappa=0.6000`).
- **3-Sinifli Ham (`[CURUTULDU, ZAYIF, ADAY]`):** `[[2, 1, 0], [0, 8, 4], [0, 4, 11]]` (`kappa=0.4737, kappa_w=0.6341`).
- **3-Sinifli Arindirilmis (`[CURUTULDU, ZAYIF, ADAY]`):** `[[2, 1, 0], [0, 7, 1], [0, 5, 14]]` (`kappa=0.5842, kappa_w=0.7215`).
- **Gozlenen Toplam Puan Alt Matrisi (Sutunlar `H2 in [1,3,4,5,6,7,8,9]`):**
  - `H1=4`: `[0, 0, 1, 0, 0, 0, 0, 0]`
  - `H1=5`: `[1, 1, 1, 1, 1, 0, 0, 0]`
  - `H1=6`: `[0, 0, 1, 1, 2, 0, 1, 0]`
  - `H1=7`: `[0, 0, 0, 0, 0, 0, 0, 0]` *(1. hakemde sifir kayit — bimodal ucurum)*
  - `H1=8`: `[0, 0, 1, 2, 2, 3, 3, 0]`
  - `H1=9`: `[0, 0, 0, 0, 0, 1, 4, 3]`

## 5. Esik Kalibrasyon Taramasi ve Kok Neden Analizi

| Aday Kural (2. Hakem uzerinde) | H2 `ADAY` Sayisi | Ham DB `p_o` | Ham DB `kappa` | Ham DB `F1` | Arindirilmis `kappa` | Arindirilmis `F1` | Ayni Kural H1-H2 `kappa` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `toplam >= 5` | `24` | `0.6333` | `0.2667` | `0.7179` | `0.4444` | `0.8372` | `0.5238` |
| `toplam >= 6` *(mevcut Kural-5v4a)* | `20` | `0.7000` | `0.4000` | `0.7429` | `0.4878` | `0.8205` | `0.5000` |
| `toplam >= 6 VE kanit >= 2 VE kull >= 2` | `19` | `0.7333` | `0.4667` | `0.7647` | `0.4258` | `0.7895` | `0.4444` |
| `toplam >= 7` | `15` | `0.7333` | `0.4667` | `0.7333` | `0.6000` | `0.8235` | `0.6000` |
| **`toplam >= 7 VE kanit >= 3 VE kull >= 2`** *(onerilen)* | **`15`** | **`0.7333`** | **`0.4667`** | **`0.7333`** | **`0.6000`** | **`0.8235`** | **`0.6000`** |
| `toplam >= 8` | `11` | `0.7333` | `0.4667` | `0.6923` | `0.3776` | `0.6667` | `0.3776` |

### Kok Neden Bulgulari ve Kalibrasyon Onerisi (`Kural-5v4b`)

1. **`ADAY` Kabul Esiginin `toplam >= 6` Yerine `toplam >= 7 VE kanit >= 3 VE kullanilabilirlik >= 2` Yapilmasi:** Mevcut `Kural-5v4a` esigi (`toplam >= 6`), her iki hakemin de birebir `2/2/2 = 6` verdigi prototip/ara dizin islerini (`BLG-1FBCA7DC` `danisma/gelen`, `BLG-6A38D750` sentetik 3x3 test) `ADAY` sinifina sizdirmaktadir. Esigin `toplam >= 8` yapilmasi ise gecerli ampirik/kirmizi-takim bulgularini (`BLG-0E3E8A19`, `BLG-9D74FC4E`, `BLG-BCA4BD9F`, `BLG-DAE93FCB`) dislayip kappayi `0.3776` duzeyine dusurmektedir. Optimum kesim noktasi **`toplam >= 7 VE kanit >= 3 VE kullanilabilirlik >= 2`** kuralidir (`kappa = 0.6000`, `Precision = 0.9333`, `F1 = 0.8235`).
2. **`kullanilabilirlik` ve `kanit` Icin Sert Tavan Cengelleri (H1 `7` Boslugunun Kapatilmasi):** 1. hakem (`deepseek-v4.1-flash` / `kimi-k3.1-pro`) hic `toplam = 7` uretmemis, `2/2/2 = 6` ile `3/2/3 = 8` arasinda sicramistir. Bunu onlemek icin:
   - Diske yazilmamis yama (`BLG-0411B61B`), `/tmp` altinda birakilmis kod (`BLG-6B676873`) veya `RC != 0` derleme hatasi (`BLG-B22EFF72`) varsa **`kullanilabilirlik <= 1`** zorunlu tavani uygulanmalidir.
   - Ana pakete veya uzak PR'a entegre edilmemis tarihli tekil betiklerde (`tools/*_20261205.py`) **`kullanilabilirlik <= 2`** tavani uygulanmalidir.
   - Sandbox/Lean/test hic kosulmamissa (`BLG-9DE7AC0B`) veya kod canli hedef yerine sabit kodlanmis veri yapisini okuyorsa (`BLG-D029C9EE` icindeki `POST_REMEDIATION_SNAPSHOT`) **`kanit <= 1`** tavani uygulanmalidir.
3. **`CURUTULDU` Erken Yakalama Kurali:** `toplam <= 3` VEYA `(kanit <= 1 VE yenilik == 0)` kosulu ilk hakem turunda dogrudan `CURUTULDU` uretmelidir; boylece kurgusal pilot ciktilar (`BLG-7779B4C9`, `1/0/0=1`) ve sabit diziyle sahte kapanis ureten betikler (`BLG-D029C9EE`, `1/1/1=3`) ikinci VM denetim turunu beklemeden elenir.
4. **Surec Bayraklarinin `ZAYIF` Kalite Etiketinden Ayrilmasi:** Ham DB etiketindeki 4 sahte pozitifin tamami (`BLG-334B5E66`, `BLG-41D7193F`, `BLG-9D74FC4E`, `BLG-DAE93FCB`) 1. hakemden zaten `8-9` puan almis, yalniz `engelli_veya_kesik=true`, `makbuz_ok=false` veya `mukerrer_birlestirildi_hedef` bayraklari nedeniyle `ZAYIF` etiketine dusurulmustur. `toplam >= 7` olan kayitlarda bu bayraklar kalite puanini ezmek yerine `BEKLEMEDE_DEVIR` ve `MUKERRER_BIRLESTIRILDI` durumlarina yonlendirilmelidir.
