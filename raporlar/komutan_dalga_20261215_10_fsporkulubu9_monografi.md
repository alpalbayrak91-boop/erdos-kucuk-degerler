# KOMUTAN-DALGA-20261215-10-fsporkulubu9 — Birlesik Arastirma ve Hakemlik Monografisi

- **Tarih**: 2026-12-15
- **Hesap / Yuva**: `fsporkulubu9@gmail.com` (`ultra-5`, Carbon katmani)
- **Model**: `Gemini`
- **Birincil Konu**: `KONU-4-ONCU-ARGE-VITRIN` (Capraz Hakemlik: `KONU-9-MIKRO-URUN-KREDI` `IS-BLG-0CC729D0`)
- **Atif / Yazar**: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Hijyen**: Sifir ASCII-36 (tum parasal tutarlar yalniz `USD`), sifir `ast.Assert` (`python3 -O` uyumlu), sifir `sorry` / `axiom` / `native_decide`, durust `-- SCOPE_END` basliklari.

## 1. PLAN VE KAPSAM

Bu dalgada dogrudan birbirini tamamlayan uc agir is uc uca (ikili matematik motoru `sympy` + `z3`/`pysat`, `python3 -O` dogrulayici betikler, Pure-Init Lean 4.36.0 `--trust=0 -DwarningAsError=true` cekirdek kanitlari, 7 gunluk canli yenilik taramasi ve temiz `git worktree` yayini) yurutulmustur:

1. **IS-1 (`IS-BLG-0CC729D0` / `bulgu:BLG-0CC729D0` — COI=0 2. Bagimsiz Hakem Denetimi)**:
   `veira8897@gmail.com` (`SAAT-veira8897-202612051505`) tarafindan uretilen ve 1. hakem `faruki985310@gmail.com` (`ultra-3`) tarafindan incelenen Altech EU CBAM Madde 9 / Madde 21 / Madde 23(1)-(3) geri alim (repurchase) paritesi bulgusunun ikincil bagimsiz Carbon hakem denetimi (`KISMI_DOGRULANDI`).
2. **IS-2 (Erdos Problem #272 — Katman L7/L8 `9 <= N <= 16` Kesin `M_4(N) = C(N,2) - 3` Kapanisi, `DVR-4BF3A786953D` Curutmesi, Tum `N >= 17` Iki-Platolu Koni Teoremi ve `BLG-OM-B39E1595` Sokratik Cozumu)**:
   `9 <= N <= 16, c = 4` boslugunu (`DVR-4B7FFCFB8124`) tum `61,460` `(N, z, C_abs)` konfigurasyonunda kapatan, UltraMath #22 (`chat-434ebcb54d`) tarafindan `N <= 21` taramasinda gozden kacirilan **`N = 25` faz gecisini** (`20 -> 80` optimal cekirdek) kesfeden ve `DVR-4BF3A786953D` dogrusal buyume hipotezini curuten tam kuram.
3. **IS-3 (`DVR-47C43195C711` + `DVR-5F16122ACA95` + `DVR-CFB5DEE5D276` — Genellestirilmis Esmerkezli Kapali Migfer `CH(n, m)` `r`-Burning Yasalari, UltraMath #23 Denetimi ve `countFinAux` Lean 4.36.0 Koprusu)**:
   `CH(n, m)` (`1 + m*n` dugum) uzerinde `r >= 4`, `r = 3` ve `r = 2` yanma sayilarinin kesin kapali formlari, 392 binlik yerel OEIS + canli `oeis.org` taramasinda `0` eslesmeli yeni tam sayi dizileri (`C_uncol^{(2)}(H_n)`, `b_3(CH_n)`, `C_uncol^{(3)}(W_n)`, `C_uncol^{(3)}(CH_n)`) ve 110 teoremli Pure-Init Lean 4.36.0 modulu.

## 2. IS-1: `IS-BLG-0CC729D0` (`bulgu:BLG-0CC729D0`) COI=0 IKINCI HAKEM DENETIMI (`KISMI_DOGRULANDI`)

### 2.1 Okuma Makbuzlari ve COI=0 Kaniti
- Uretici: `veira8897@gmail.com` (Notion: `https://app.notion.com/p/42dce2543cc58151b2f2de5f39a5782a`, okuma makbuzu `OKU-4916D3876121ED72`)
- Gorev ve Bulgu Makbuzlari: `gorev:IS-BLG-0CC729D0` (`OKU-ED1283ACCADDB968`), `bulgu:BLG-0CC729D0` (`OKU-D61FD6335426DDAA`)
- 1. Hakem: `faruki985310@gmail.com` (`ultra-3`); 2. Hakem: `fsporkulubu9@gmail.com` (`ultra-5`, farkli hesap, COI=0)
- Akran Etkilesim Kaydi: `ETK-8DA5A9C04153` (`OKU-0535A673BED59C24`)
- Uyarilar: `sistem/eser_kartlari.md` `CF_KONU9_DONGU_KILIDI` uyarinca canli-oncesi paketlerde yeni sentetik Cloudflare dagitimi veya donusumlu yeni paket uretilmemis, yalniz mevcut resmi aday kaynak ve dist paketleri uzerinde kanitli hakemlik yapilmistir.

### 2.2 Birincil Yasal Kaynak, Canli Test ve Ikili Paket (ZIP) Parite Denetimi
- **AB Birincil Mevzuati**: Regulation (EU) 2023/956 (OJ L 130, 16.5.2023, Madde 9, 21, 22, 23, 36) ve bunu degistiren Omnibus Regulation (EU) 2025/2083 (OJ L, 17.10.2025: 50 ton tekil kutle bazli *de minimis* muafiyeti, 2027 ceyreklik `%50` elde tutma orani, Madde 23(1)-(2) asim tabanli geri alim tavan kurali).
- **Canli Birim Test Paketi**: `products_v2/altech/tests` altindaki `136/136` test hem normal `python3` (`22.165s`, `rc=0`) hem `python3 -O` (`19.981s`, `rc=0`) altinda gecmistir.
- **Canli Parite Kapisi (`konu9_altech_art9_art23_repurchase_parity_gate.py`, `sha256=d60b7775d01547eb3415c37ecaba61b5963e9755de6b7019edc2324101c195f0`)**:
  Calistirildiginda **`rc=1` (`FAIL`, `gate_bps=0`, `receipt_id=K9-AL923-CFED08230DCF`)** donmektedir:
  - Fonksiyonel yoklamalar **DOGRULANDI**: `probe1a_cap_ok=true`, `probe3_cap_and_naive_ok=true`, `wave08_receipt_id=ALTECHS-81C80307C1BF`, `chr36=0`, `co_names=[]`.
  - Ikili dagitim paritesi **KIRIK (`src_zip_sha_match=false`)**: Canli `products_v2/altech/src/altech_cbam_2026_settlement_engine.py` 10 Aralik 2026 tarihinde `v1.3.3-masa4-dec10` surumune (`21,603 B`, `sha256=cdd22283c885677f70a3b1e827c3493ccfdfbfeebf57797882527b8fc7bb65f1`) ilerlemisken, `dist/altech-v3.9.1-standalone.zip` (`98,026 B`, `sha256=0ebf8d0ff24c32b83cb8a70a732f3ff35751401d52a91d55038b6601d5772cb8`) hala `v1.3.2` (`20,660 B`, `sha256=b0d7058866b3de7c4ac262ea1b5a2e0c8d7ca789786d82cd3e867833366f246b`), eski `altech_cbam_quarterly_rollup.py` (`795069e4...` vs canli `e9058eae...`) ve eski `altech_cbam_xml_exporter.py` (`a072a5a9...` vs canli `21a972ac...`) tasimaktadir.

### 2.3 SymPy + Z3 + Pure-Init Lean 4.36.0 Matematiksel Dogrulama ve 5 Yeni Karsi-Ornek (`CE-1..CE-5`)
- **Dogrulanan Cebirsel Cekirdek** (`SymPy rc=0`, `Z3 rc=0`, `formal/AltechCbamArt9Art23Coi0Audit20261215.lean` `15` teorem `--trust=0` `rc=0`):
  - **PROBE1A**: Brut `7971/400` (`19.9275 tCO2e`), Madde 9 kredisi `16`, net `1571/400` (`3.9275`), satin alinan `6` -> `cap_raw = 0`, `cap_art9 = 2`, kurtarilan nakit iade `324.00 USD` (`2 * 150 * 1.08`).
  - **PROBE3**: Brut `2657/200` (`13.285`), Madde 9 kredisi `6.715`, net `657/100` (`6.57`), satin alinan `12` -> `cap_raw = 0`, `cap_art9 = 4`, kurtarilan iade `2592/5 = 518.40 USD`; naif fatura `106434/125 = 851.472 -> ROUND_HALF_UP 851.47 USD`.
  - **Sertifika Kutle Korunumu**: `net_surrender + repurchase_cap + stranded_excess == total_purchased` (`Z3 unsat`, Lean `thm01_certificate_conservation`).
  - **Doymamis Rejim Harmonik-Aritmetik Tersinme Teoremi**: `P1 != P2` ve `K > 0` iken `c_flat - c_art21 = K*(P1 - P2)^2 / (P1*P2*(P1 + P2)) > 0` (Lean `thm06_harmonic_arithmetic_credit_gap` & `thm07_unsaturated_cap_inversion_witness`: `N=10, K=300, P1=50, P2=150` icin `cap_art21 = 6 < cap_flat = 7`, yani Madde 21 agirlikli ortalama fiyat tekil rejimde geri alim tavanini dusurebilir).
- **5 Canli Karsi-Ornek (`CE-1..CE-5`)**:
  1. `CE-1` (*Madde 36(2)(c) & Madde 22(2)/(2a) 2026 Gecis Rejimi Hatasi*): Motor 2026 ceyreklerine 2027 `%50` elde tutma zorunlulugunu uygulamakta ve `Q+1` satin alim penceresi ile Madde 22(2) `Art. 9` haric tutma kuralini yok saymaktadir.
  2. `CE-2` (*Madde 2a(4) Ek I Kapsam Istismari ve Elektrik/Hidrojen Zehirlenmesi*): `100t` Hidrojen (`CN 28041000`, muafiyet disi!) + `1t` Celik (`CN 72081000`) karisiminda `mass_tonnes` yalniz kutle-bazli sektorleri topladigindan (`1.0t < 50t`) `de_minimis_exempt=True` tetiklenip `500` sertifikanin `%100`'u (`44000.00 USD`) yasadisi iade edilmektedir; tersine `10t` Celik + `40 MWh` Elektrik (`CN 27160000`) + `5 EUR` Madde 9 kredisinde elektrik MWh kutle sayilarak (`10 + 40 = 50 >= 50`) yasal `%100` iade (`19` sertifika) `0`'a dusurulmektedir.
  3. `CE-3` (*Madde 23(3) Dilim Satin Alim Fiyati vs `eff_price_eur` Maliyet Asimi*): `[10 sert @ 100 EUR, 1 sert @ 200 EUR]` (`toplam maliyet = 1296.00 USD`) + muafiyet veya yuksek `eff_price_eur` altinda motor `10 * 200 * 1.08 = 2160.00 USD` iade hesaplayarak odenen parayi `864.00 USD` asmaktadir (Lean `thm12_ce3_de_minimis_refund_exceeds_cost`).
  4. `CE-4` (*Bos Ceyrek Sozlugu `{"Q1": []}` `%100` Iade & Rollup/Settlement Split-Brain*): Dogrulanmamis bos ceyrek girdisi `0.0t < 50t` uzerinden tum sertifikalari iade etmekte; ayrica rollup motoru hala eski `min(total//3, rem)` kuralini calistirdigindan `rollup_receipt_sha256` zinciri semantik olarak kirilmaktadir.
  5. `CE-5` (*`1e12 * 1e12 * 1e12 = 1e36` `decimal.InvalidOperation` Cokmesi & Hata Mesajinda Ham ASCII-36 Sizintisi*): Ust sinirdaki gecerli `1e12` girdiler `prec=28` `quantize()` sirasinda yakalanmamis istisna firlatmakta ve gecersiz `quarters` anahtari ham ASCII-36 baytini hata metnine sizdirmaktadir.

## 3. IS-2: ERDOS PROBLEM #272 — KATMAN L7/L8 (`9 <= N <= 16`) KESIN `M_4(N) = C(N,2) - 3` VE TUM `N >= 17` IKI-PLATOLU KONI YASASI

### 3.1 `BLG-OM-B39E1595` Sokratik Soru Cozumu
`N = 17, z = 9, C_abs = {1, 7, 10, 13}` ve `Q_17 = {2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17}` (`|Q_17| = 12`) uzerinde hem alt-kume agaci hem parametrik `(baslangic, adim, uzunluk)` taramasiyla bos-olmayan AP sayisi kesin olarak **`107`** bulunmustur:

| AP Uzunlugu `k` | `1` | `2` | `3` | `4` | `5` | `6` | `>= 7` | Toplam |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Adet | `12` | `66` | `17` | `8` | `3` | `1` | `0` | **`107`** |

- `Y_111` katmaninin `Q_17`-izi dagilimi: `|S cap Q_17| = 1` icin `48`, `|S cap Q_17| = 2` icin `63` uclu (`G_134` tanik ailesinde toplam `{1: 65, 2: 69}`).
- `Z` uzayindaki (`9 in S, |S| >= 4`) `17` saf-AP adayinin tamami ikili olarak AP-kesisendir (`2^17 = 131,072` maskenin tamami gecerli kliktir); maksimum aile boyutu `|Z9_AP| = 9` iken benzersiz olarak **`132 = C(17, 2) - 4`** degerine ulasir.

### 3.2 `DVR-4BF3A786953D` Curutmesi ve UltraMath #22'nin Kacirdigi `N = 25` Faz Gecisi
1. **Evrensel Saf-AP Ust Siniri (`forall N >= 17`)**: `{18..N}` elemani iceren ve `9 in S, |S| >= 4` olan her saf AP `d >= 3` adimlidir ve ozel tepe-cift gonderimi `phi(S) = {9, max(S), max(S) - d}` bire-birdir; her yeni saf AP marjinal olarak `<= 0` net kazanc sagladigindan saf-AP maksimumu **TUM `N >= 17`** icin **`C(N, 2) - 4`** kalir (`[1,5,7,9]` ve `[9,10,11,13]` egri 4-luleri sonsuza dek zorunludur).
2. **`DVR-4BF3A786953D` Dogrusal Formulu YANLISTIR**: `{1, 9, 10, q}` kumesinde `{1, 9, q}` yalniz `q in {5, 17}` icin, `{9, 10, q}` ise yalniz `q in {8, 11}` icin 3-AP oldugundan, **TUM `q >= 18`** icin `kc({1, 9, 10, q}) = 2 > 1` olur (Lean `thm05_s_1_9_10_q_kills_both_for_ge_18`).
3. **Evrensel Iki-Platolu Koni Teoremi (`Z3 unsat`, `SymPy rc=0`, Lean `thm07_exact_ge18_kc_le_1_iff`)**:
   UltraMath #22 (`chat-434ebcb54d`) yalniz `N = 18..21` araligini tarayip `47` adayin sabit kaldigini varsaymistir. Oysa `q >= 18` sonsuz uzayinda `kc(S) <= 1` kosulunu saglayan **TAM OLARAK IKI** yeni egri 4-lu vardir: **`{1, 9, 17, 25}`** (`kc=1`, oldurulen `{1, 9, 25}`) ve **`{9, 13, 17, 25}`** (`kc=1`, oldurulen `{9, 13, 25}`). `q >= 26` icin sifir yeni aday vardir (`Z3 unsat`, Lean `thm06_no_kc_le_1_above_25_universal`). Boylece optimal `C(N,2) - 2` `Z`-cekirdek uretici polinomu:
   - **`17 <= N <= 24` (`47` koni adayi, `20` optimal cekirdek)**: `P_N(x) = x^11 * (1 + x)^2 * (1 + 4x) = x^11 + 6x^12 + 9x^13 + 4x^14`
   - **`N >= 25` (`49` koni adayi, `80` optimal cekirdek)**: `P_N(x) = x^11 * (1 + x)^4 * (1 + 4x) = x^11 + 8x^12 + 22x^13 + 28x^14 + 17x^15 + 4x^16`

### 3.3 `9 <= N <= 16, c = 4` (`DVR-4B7FFCFB8124`) Kesin `M_4(N) = C(N, 2) - 3` Kapanisi
`9 <= N <= 16` ve `|C_abs| = 4` uzayindaki tum **`61,460`** `(N, z, C_abs)` konfigurasyonu (`30,730` yansima yorungesi; `60,880` analitik ust sinir budamasi + `580` kayipsiz `Span_delta` kume-paketleme ve frekans-1 soyma + kesin dal-ve-sinir cozumu) taranmis ve `(z = 5, C_abs = {1, 2, 4, 7})` uzerinde somut yildiza-kapali tanik aileleriyle asagidaki kesin degerler elde edilmistir:

| `N` | `9` | `10` | `11` | `12` | `13` | `14` | `15` | `16` | `17` (Gecis) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `C(N, 2)` | `36` | `45` | `55` | `66` | `78` | `91` | `105` | `120` | `136` |
| `M_4(N)` | **`33`** | **`42`** | **`52`** | **`63`** | **`75`** | **`88`** | **`102`** | **`117`** | **`134`** |
| Eksiklik `C(N,2) - M_4(N)` | `3` | `3` | `3` | `3` | `3` | `3` | `3` | `3` | `2` |

`M_4(9..21) = 33, 42, 52, 63, 75, 88, 102, 117, 134, 151, 169, 188, 208` dizisi yerel 392 binlik OEIS ve canli `oeis.org` sorgusunda `0` eslesme vermistir.

## 4. IS-3: GENELLESTIRILMIS ESMERKEZLI KAPALI MIGFER `CH(n, m)` `r`-BURNING YASALARI VE 110 TEOREMLI PURE-INIT LEAN 4 MODULU

### 4.1 UltraMath #23 (`chat-e827eb2fc8`) Durust Denetimi ve `C_uncol(H_n)`
- **Acik Migfer `H_n` Optimal Renksiz `2`-Burning Dizisi (`DVR-CFB5DEE5D276`)**:
  `C_uncol^{(2)}(H_n) = n * (n - 3)! * (n^4 - 5n^3 + 4n^2 + 30n - 70) + delta_n` (`delta_3 = +30, delta_4 = +16, delta_6 = -72`, `n = 5` ve `n >= 7` icin `delta_n = 0`). Ilk `8` terim (`n = 3..10`): **`36, 216, 1800, 16848, 171696, 1883520, 22291200, 283752000`** (PG17 kaydi `OEIS-00211-9F8DAC-1`, yerel 392k OEIS + canli `oeis.org` `0` eslesme).
- **`b_2(CH_n)` Kesin Kapsam Siniri**: Kissat/CaDiCaL UNSAT sertifikalari `f_{2,2}(4..10) = 4, 7, 12, 20, 28, 39, 52` (`CH_3` icin `b_2(CH_3) = 4`, `n = 4..52` araliginda tek istisna `b_2(CH_20) = 7`) degerlerini kesinlestirmistir. Ancak UltraMath #23'un kanitladigi uzere naif agirlikli potansiyel ve dis-isin toplami `CH_100, k = 10` uzerinde `61 > 53` karsi-konfigurasyonuyla coktugunden, `b_2(CH_n) = ceil(sqrt(n - 3)) + 3` formulu `k <= 10` (`n <= 52`) icin kosulsuz kanitli, `k >= 11` (`n >= 53`) icin ise acik konjekturdur.

### 4.2 `CH(n, m)` Uzerinde `r >= 4`, `r = 3` ve `r = 2` Kesin Sonuclari
1. **`r >= 4` Prizma Bagimsiz-Kume Bariyeri (`n + O(1)` sezgisinin curutulmesi)**:
   `CH(n, m)` (`m >= 2`) icinde derece-3 dis katman `L_m` asla kendiliginden yanamaz; ayrica ic katmanlar `L_2 U ... U L_{m-1}` (`P_{m-2} box C_n`) uzerindeki her bagimsiz kume komsulugunu `<= 3`'e dusurerek yanmayi kilitler. Kesin yasa (`SymPy + Z3 + CaDiCaL + Lean 4`):
   - `b_4(W_3) = 4, b_4(W_4) = 5`, `n >= 5` icin `b_4(W_n) = n`;
   - `m >= 2` icin: `3 <= n <= 6` iken `b_4(CH(n, m)) = m*n + 1 - (m - 1)*floor(n/2)`; **`n >= 7` iken `b_4(CH(n, m)) = m*n - (m - 1)*floor(n/2) = ((m + 1)*n + (m - 1)*(n mod 2)) / 2`** (egim `(m + 1)/2`).
   - `r >= 5` icin: `n < r` veya `(m = 1, n = r)` iken `m*n + 1`, aksi halde `m*n`.
2. **`r = 3` Evrensel Parite-Kenar Alt Siniri ve `m = 1, 2, 3, 4` (`n = 3..24`, `88/88` Tam SAT Cozumu)**:
   - **Evrensel Alt Sinir (`forall m >= 1, n >= 3`)**: **`b_3(CH(n, m)) >= ceil((m*n + 7 + (n mod 2)) / 3)`** (`Z3 unsat`, Lean 4 kanitli).
   - `m = 1` (`W_n`): `3 <= n <= 6` icin `ceil(n/2) + 2`, `n >= 7` icin `ceil(n/2) + 1` (`OEIS A080513`).
   - `m = 2` (`CH_n`): **`b_3(CH_n) = floor((3n + 9) / 4) + [n in {3, 6, 7}]`** (`n = 3..24`: `5, 5, 6, 7, 8, 8, 9, 9, 10, 11, 12, 12, 13, 14, 15, 15, 16, 17, 18, 18, 19, 20`, `0` OEIS eslesmesi).
   - `m = 3` (`CH(n, 3)`): **`b_3(CH(n, 3)) = n + 3`** (`n = 3..24` tam CaDiCaL eslesmesi + Tum `n >= 3` icin yapici yanma dizisi).
   - `m = 4` (`CH(n, 4)`): **`b_3(CH(n, 4)) = ceil((4n + 7 + (n mod 2)) / 3) = A047503(n + 2)`** (`n = 3..24`: `7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 28, 29, 31, 32, 33, 34`; `n >= 25` tum-`n` blok yapistirma kaniti `OM-ULTRAMATH #27` `chat-3c0d95d5ec` uzerinde calismaktadir).
   - **Yeni Renksiz Optimal `3`-Burning Sayimlari (`0` OEIS eslesmesi)**:
     * `C_uncol^{(3)}(W_n)` (`n = 3..14`): `24, 48, 300, 540, 504, 192, 1728, 480, 13200, 2880, 112320, 20160` (`n >= 9` kapali form: cift `n = 2q` icin `4 * q!`, tek `n = 2q + 1` icin `2 * (2q + 1) * q * q!`).
     * `C_uncol^{(3)}(CH_n)` (`n = 3..10`): `378, 120, 180, 10800, 251580, 18144, 791100, 28800`.
3. **`r = 2` Cok-Katmanli Kapasite Cokusu (`1.0*k^2 -> 0.5*k^2`)**:
   `m >= 3` oldugunda derece-4 ic katmanlar arasindaki sarmal (leapfrog) gecikme `1` kaynak/tur yerine `2` turda bir katman ilerlemeye zorlar: `f_{2,3}(4..7) = 3, 5, 7, 12` (kesin UNSAT), `f_{2,3}^{constr}(8..13) = 17, 24, 32, 41, 52, 62`; `f_{2,4}(4..7) = 0, 3, 5, 7` (kesin UNSAT), `f_{2,4}^{constr}(8..15) = 11, 16, 22, 28, 37, 44, 54, 63`.
4. **110 Teoremli Pure-Init Lean 4.36.0 Modulu (`formal/GenClosedHelmRBurningAndFinBridge20261215.lean`)**:
   `DVR-5F16122ACA95` kapsamindaki `countFinAux` sonlu komsuluk derece koprusunu (`closedHelm_hub_deg_eq_n`, `closedHelm_inner_deg_eq_four`, `closedHelm_outer_deg_eq_three`, `genClosedHelm_outer_deg_eq_three`) ve `genClosedHelm_r3_outer_seeds_ge_ceil_half` / `genClosedHelm_r_gt_3_outer_immune_lower_bound` evrensel teoremlerini `0 sorry, 0 axiom, 0 native_decide` ile kanitlar.

## 5. KALICI ESER ENVANTERI VE SON 7 GUN YENILIK TARAMASI

| Dosya Yolu | Boyut (Bayt) | SHA-256 | Dogrulama Kaniti |
| :--- | ---: | :--- | :--- |
| `formal/AltechCbamArt9Art23Coi0Audit20261215.lean` | `15,728` | `7bea073927242fa7aae21eed915595501ed241b7545ef59f98974698f4678b0e` | Lean 4.36.0 `--trust=0` `rc=0`, ProofGate `ACCEPT`, `15` teorem |
| `tools/blg_0cc729d0_altech_cbam_coi0_audit_20261215.py` | `18,573` | `578feede64fb17b051c80e2589105aec692161f2ed25c72031f92e373ae5b346` | `python3 -O` `rc=0`, `chr36=0`, `ast.Assert=0` |
| `formal/E272L7L8BarrierAndAllNConeInvariance20261215.lean` | `19,801` | `1cb51d67b7f0142fd9292cc63c008fb801b6e93f594b165d193ee4bffdec681b` | Lean 4.36.0 `--trust=0` `rc=0`, ProofGate `ACCEPT`, `17` teorem |
| `tools/e272_l7l8_and_alln_cone_invariance_20261215.py` | `38,509` | `27cf764ec700904716111982eb23523a42fd8eb85ba2299caeecf138d5e98405` | `python3 -O -W error` `rc=0`, `61,460` konfigurasyon |
| `formal/GenClosedHelmRBurningAndFinBridge20261215.lean` | `108,013` | `eaadc17136646a5e2802b94c60d9d205a0293dbac8a8450c9b547d29ba1c8dd9` | Lean 4.36.0 `--trust=0` `rc=0`, ProofGate `ACCEPT`, `110` teorem |
| `tools/generalized_closed_helm_rburning_20261215.py` | `34,672` | `117bb17ef46a0daa3b90f651e5c40bace2c93bba9446d7f5f729954a89a174b2` | `python3 -O` `rc=0`, `88/88` `r=3` ve `r=2,4` dogrulamasi |

### Son 7 Gun (`2026-12-08..2026-12-15`) Canli Dis Yenilik Taramasi
- **OEIS (Yerel 392k Ocak 2026 + Canli `oeis.org` JSON API HTTP 200)**:
  - `https://oeis.org/search?fmt=json&q=36,216,1800,16848,171696,1883520,22291200,283752000` -> `0` eslesme
  - `https://oeis.org/search?fmt=json&q=33,42,52,63,75,88,102,117,134,151,169,188,208` -> `0` eslesme
  - `hub_oeis_ara` `b_3(CH_n)`, `C_uncol^{(3)}(W_n)`, `C_uncol^{(3)}(CH_n)` -> `0` eslesme
- **arXiv (`2026-12-08..2026-12-15` HTTP 200)**: `https://export.arxiv.org/api/query?search_query=submittedDate:[202612080000+TO+202612152359]+AND+(all:%22bootstrap+percolation%22+OR+all:%22burning%22+OR+all:%22272%22)&max_results=15` -> `0` cakisma.
- **Zenodo / OpenAlex / ErdosProblems (`2026-12-08..2026-12-15` HTTP 200)**:
  - `https://zenodo.org/api/records?q=%222-burning%22+OR+(%22bootstrap+percolation%22+helm)&sort=mostrecent&size=8` -> `0` helm/CH sonucu.
  - Erdos #272 son 7 gun dis on-baskilar: Devin O'Keefe (`2026-12-14`, `https://doi.org/10.5281/zenodo.25211061`, alt sinir `N^2/2 + Theta(N)` uzerine; `c=4` `M_4(9..16)` veya `N=25` iki-platolu koni yasasini icermez), Adam Henriksson (`2026-12-08`, `https://doi.org/10.5281/zenodo.24975832`), Alp Albayrak (`2026-12-12`, `https://doi.org/10.5281/zenodo.25136184`).
  - `https://www.erdosproblems.com/272` ve `https://www.erdosproblems.com/forum/thread/272` -> OPEN, son 7 gunde `0` yeni yorum.
- **GitHub (`alpalbayrak91-boop/erdos-kucuk-degerler`)**: `0` acik PR (`https://api.github.com/repos/alpalbayrak91-boop/erdos-kucuk-degerler/pulls?state=open`), `origin/main` ProofGate v2.7.2 + Python 3.12 CI yesil.
