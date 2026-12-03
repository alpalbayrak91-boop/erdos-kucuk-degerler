# Erdos Problem #272 (EYLEM-64949) — BOSLUK-H4-1 Analitik Inceleme/Curutme + Numarali Lemmalar ve BOSLUK-H4-2 N=33 Global MILP Kapanis Notu

- **Gorev / Paket:** `EYLEM-64949` (tekrar 2) | `STRAT-511D1F951A` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` (`veira8897`)
- **Tarih (UTC):** `2026-12-03` | **Maliyet:** `0.0000 USD` (alp-bulut CPU yorulmadan izole sandbox VM uzerinde cozuldu)
- **Dayanak Dosyalar:** `e272/teslim/A_mahokardas1_20261203-2110.md`, `e272/teslim/T3_neon9301_20261203-1526.kismi.md`, `e272/teslim/A_parska97_20261203-2245.md`
- **Yeni Depo Dosyalari (`erdos-kucuk-degerler`):**
  - `docs/erdos272_eylem64949_bosluk_h4_1_h4_2_closure.md` (bu kapanis notu)
  - `data/erdos272_eylem64949_h4_verified_witnesses.json` (dogrulanmis tanik + global MILP sertifikasi)
  - `tools/erdos272_eylem64949_h4_milp_and_witness_verifier.py` (bagimsiz dogrulayici ve MILP yeniden uretici)
  - `tests/test_erdos272_eylem64949_h4_closure.py` (birim test paketi)

## 1. Yonetici Ozeti

1. **BOSLUK-H4-1 (Genel `c >= 5`, `R != empty` Analitik Incelemesi ve Kesin Curutme):**
   - Genel `c >= 5`, keyfi `C` ve `R != empty` icin one surulen `|G_{>=4}| - |R| <= c(c+1)/2 - 3` (esdeger olarak `|G| <= C(N, 2) - 3`) esitsizligi **iki tek-kisim bilesenli `C` kumeleri icin `c = 5` duzeyinde YANLISTIR**.
   - **Kesin Karsi-Ornek (`N = 25, z = 13, c = 5`):** Otelenmis koordinatlarda (`[-12, 12]`) `C = {-6, -4, 2, 6, 8}` (`[1..25]` icinde `{7, 9, 15, 19, 21}`), yani iki tek-kisim bileseni `C_1 = {2, -4, 8}` (`Delta_1 = 1`) ve `C_3 = {-6, +6}` (`Delta_3 = 1`, toplam `Delta = 2`). Yalniz saf AP kumelerinden olusan `|Z| = 29`, `|R| = |K_Q(Z)| = 16`, `|Z| - |R| = 13 > 12 = 5*6/2 - 3` ailesi **`|G| = 298 = C(25, 2) - 2`** (kayip = `2 < 3`) verir. Tum `298` `Q`-kesisimi ve tum `C(298, 2) = 44,253` ikili kesisim bos olmayan AP olarak dogrulanmistir. Yapi her `d >= 1`, `eps in {+1, -1}` icin `C = eps*d*{-6, -4, 2, 6, 8}` (`min(L, R_end) >= 12d`) seklinde olceklenir.
   - **Duzeltilmis Keskin Teorem (Lemmalar 1-6):** `Delta >= 3` (tumu), `Delta = 1` (`c >= 5`, tumu, keyfi `R`), tek tek-kisim bilesenli `Delta = 2` (`c >= 5`, tumu; Lemma 2 kapanisiyla `46/46` sablon bloklu) ve iki tek-kisim bilesenli `Delta = 2` icinde `max(c_{m_1}, c_{m_2}) >= 4` (`c >= 7` tamami + `c = 6` icin `4+2` ve `5+1`) alt-durumlari numarali lemmalarla kapatilmistir. Yalnizca `c = 6` icin simetrik `(3+3)` iki-bilesenli alt-durumun genel analitik kaniti acik birakilmistir (kucuk `(m_1, m_2)` taramasinda `0` adet tumu `P_d` icinde kalan sablon bulunmustur).
   - **KARSI Notu (`A_parska97_20261203-2245.md` Teorem 8):** `parska97` teslimindeki `c_ge_5_universal_loss_ge_3` iddiasi yalniz tek tek-kisimli diyadik kule `{-2^k, +2^k : 0 <= k <= 5}` uzerinden kuruldugu icin genel `C` (iki tek-kisimli `C = {-6, -4, 2, 6, 8}`) karsi-ornegini kacirmistir; sinir yalniz tek tek-kisim bilesenli (veya `Delta != 2`) `C` kumeleri icin gecerlidir.

2. **BOSLUK-H4-2 (`N = 33, z = 17, c = 5, C = {1, -2, 4, -8, 16}` Global MILP Kapanisi):**
   - `Q = [-16, 16] \ ({0} U C)` (`|Q| = 27`) uzerindeki `672` bos olmayan `Q`-AP kesitinden uretilen **tum `20,991` buyuk aday kume** (`3,938` adet `confs <= 4` + **`17,053` adet `confs >= 5`**) tam global MILP cercevesinde cozulmustur.
   - **Asama 1 (AP-Yalniz Kesin MILP):** `M_global = max_{Z_AP} (|Z_AP| - |K_Q(Z_AP)| + |B(C) \ K_C(Z_AP)|) = 14` (`mip_gap = 0.000000`, `0.0051s`).
   - **Asama 2 (Teorem 1 + Kesin `U(B)` Budamasi):** Yang Teorem 5.2 geregi `|K_C(B)| = 0` olan `3,501` AP-olmayan aday (`1,617` tanesi `confs >= 5`) `|Z| - |K_Q|` degerini artiramaz. Kalan `17,458` aday icinde `|U(B)| > M_global - 11 = 3` olan `16,474` aday (`15,398` tanesi `confs >= 5`) `obj >= 11` (`|G| >= 524`) veren hicbir ailede yer alamaz. Geriye tam **`984`** AP-olmayan aday (`36` tanesi `confs >= 5`) + **`32`** AP adayi (`2` tanesi `confs >= 5`) kalir.
   - **Asama 3 (Guclendirilmis Dal-Kesme HiGHS MILP):** `2,222` ikili degisken, `2,371` taban kisit + `6` kaldirilmis (lifted) AP-olmayan catisma kesmesi ile **6 yinelemede** kesin global optimuma ulasilmistir: **`obj = |Z| - |R| = 11.0`**, **`|G| = 524 = C(33, 2) - 4`**, **`optimality_gap = 0.000000` (0.00%)**, toplam sure **`8.7999s`** (SciPy 1.15.2 HiGHS).

## 2. BOSLUK-H4-1: Numarali Lemmalar, Varsayimlar ve Kapatilan Bosluklar

Sabit `N >= 3`, `z in [N]` (`0`'a otelenmis: `[-L, R_end]`, `L + R_end = N - 1`, `I = [-L, R_end] \ {0}`), bos olmayan `Q subseteq I`, `C = I \ Q`, `c = |C| >= 5`. `G = X U Y U Z` (`|A| <= 2`, `|A| = 3`, `|A| >= 4`) her elemani `0`'i iceren ve `A cap Q` bos olmayan AP olan bir AP-kesisimli aile; `R = K_Q(Z)` (`Z` icindeki `C`-disi kotu ikililer) olsun.

### Lemma 1 (Keyfi `R` Icin Ana Kayip Esitsizligi ve `Delta >= 3` Kapanisi)
- **Varsayimlar:** Yang (Y1), (Y2), (Y3) ve Neon Teorem 1 Adim 1-3 (`T3_neon9301_20261203-1526.kismi.md`); `R = K_Q(Z)` bos veya bos olmayan keyfi kume.
- **Ifade:** `|X| <= N - 1 - c` ve `|Y| <= C(N - 1, 2) - C(c, 2) - |R|` oldugundan
  `C(N, 2) - |G| >= Delta + |B(C) \ K*_C| + |K_Q \ K*_Q| + sum_{d >= 1} delta_d`,
  esdeger olarak `|Z| - |R| <= c(c + 1)/2 - (Delta + |B(C) \ K*_C| + |K_Q \ K*_Q| + sum_{d >= 1} delta_d)`,
  burada `Delta = sum_{m tek} Delta_m`, `Delta_m = (c_m - g_m) + G_m >= 1` (`c_m >= 1` icin).
- **Kapatilan Bosluk:** `Delta >= 3` olan tum `C` kumeleri (ozellikle `>= 3` tek-kisim bileseni bulunan tum `C`'ler) icin keyfi `R` altinda `|G| <= C(N, 2) - 3` dogrudan kanitlanir.

### Lemma 2 (Ilkel AP Zorunlu Icerme Lemmasi — `A_min(u, x) subseteq B`)
- **Varsayimlar:** `G` AP-kesisimli, `B in Z_non`, `{0, u, x} subseteq B`, `{u, x}` kotu ikili (`x not in {-u, 2u, u/2}`), `d = gcd(|u|, |x|)` ve `{u, x} in P_d`.
- **Ifade:** `A_min(u, x) := [min(0, u, x), max(0, u, x)]_d subseteq B`.
- **Kanit:** `{u, x} in P_d` geregi `{0, u, x} subseteq A` saglayan bir `A in S_d` vardir. `A subseteq d*Z` oldugundan `{0, u, x} subseteq A cap B subseteq d*Z`. `A cap B` adimi `delta >= 1` olan bir AP'dir; `0, u, x in A cap B` oldugundan `delta | gcd(|u|, |x|) = d`, ve `|A cap B| >= 3` ile `A cap B subseteq d*Z` oldugundan `d | delta`. Dolayisiyla `delta = d`, yani `0, u, x` iceren her `d`-AP `[min(0, u, x), max(0, u, x)]_d` araliginin tamamini icerir.
- **Kapatilan Bosluk:** Bir `B in Z_non` uyesinin `{u, v}` kotu ikilisini sifir kayipla (`K_Q = K*_Q`) ortme girisiminde, `B` icine yalnizca `x` degil tum `A_min(u, x)` ve `A_min(v, x)` zincirlerinin zorunlu olarak girmesi gerektigini gostererek `Delta = 2` alt-durumlarindaki delik-kurtarma girisimlerini kapatir.

### Lemma 3 (`Delta = 1` ve Genel `c >= 5` Tam Analitik Kapanisi)
- **Varsayimlar:** `Delta = 1`, `c >= 5`, keyfi `N` ve keyfi `R`.
- **Ifade:** `C(N, 2) - |G| >= 3` (yani `|Z| - |R| <= c(c + 1)/2 - 3`).
- **Kanit:** Neon Adim 3-4 geregi `Delta = 1` ve `c >= 5` yalniz tek tek-kisim bileseninde `G(C) = 0`, `c - g = 1` ile mumkundur; genelligi bozmadan (`eps = +1`) `C = {(-2)^k d_0 : 0 <= k <= c - 1} supseteq {d_0, -2d_0, 4d_0, -8d_0, 16d_0}`. Iki kose-ayrik kotu cifti alalim: `p_1 = {d_0, -8d_0}` ve `p_2 = {-2d_0, 16d_0}` (`p_1 cap p_2 = empty`).
  1. Neon Adim 6-7 geregi `p_1 not in P_{d_0}`. Dolayisiyla ya `p_1 in B(C) \ K*_C`, ya da `p_1 = e_{B_1}` (`B_1 in Z_non`) olup herhangi bir `x_1 in B_1 cap Q` icin `{d_0, x_1}` veya `{-8d_0, x_1}` ciftlerinden en az biri `K_Q \ K*_Q` icindedir.
  2. `-2` olceklemesiyle `p_2 = (-2) * p_1`: Adim 6-7'de `p_1` icin kullanilan tum `Q`-noktalari (`{-4, -3, -1, -6, 2, 3, 5, 8, 12} * d_0`) `-2` ile carpildiginda `{8, 6, 2, 12, -4, -6, -10, -16, -24} * d_0` elde edilir; bunlarin hicbiri `C = {(-2)^k d_0 : k >= 0}` icinde degildir (ve olceklenmis 7B-ii `a=2, b=1` alt-durumu `x_2 = d_0 in C` vererek `x_2 in Q` ile dogrudan celisir). Dolayisiyla ya `p_2 in B(C) \ K*_C`, ya da `p_2 = e_{B_2}` olup herhangi bir `x_2 in B_2 cap Q` icin `{-2d_0, x_2}` veya `{16d_0, x_2}` ciftlerinden en az biri `K_Q \ K*_Q` icindedir.
  3. `p_1 cap p_2 = empty` ve `x_1, x_2 in Q = I \ C` oldugundan `p_1` ve `p_2` tarafindan zorlanan `K_Q \ K*_Q` ciftleri kesinlikle farklidir. Boylece `|B(C) \ K*_C| + |K_Q \ K*_Q| >= 2` ve `C(N, 2) - |G| >= 1 + 2 = 3`.
- **Kapatilan Bosluk:** `Delta = 1` durumunda genel `c >= 5` ve keyfi `R != empty` boslugu tum `N` icin sonlu taramaya gerek kalmadan tamamen kapatildi.

### Lemma 4 (Tek Tek-Kisim Bilesenli `Delta = 2`, `c >= 5` Siniflandirmasi ve Kapanisi)
- **Varsayimlar:** `C = C_m` (tek tek-kisim bileseni), `c >= 5`, `Delta = (c_m - g_m) + G_m = 2`, keyfi `R`.
- **Alt-durumlar ve Kapanis:**
  - **4a (`c_m - g_m = 0, G_m = 2`):** Olanaksiz. Neon Adim 3a geregi her `a_k in {0, 2}`, dolayisiyla `b = c_m / 2 >= 3` ve `G_m >= b >= 3 > 2`, celiski.
  - **4b (`c_m - g_m = 2, G_m = 0`):** Her `a_k <= 1`, ardisik dolu duzeyler zit isaretli ve `(V, J)` cizgesi iki baglantili aralik bilesenine ayrilir. En kucuk ve en buyuk mutlak degerli ogeler `u_min, u_max` icin `|u_max| / |u_min| >= 16` (`k_max - k_min >= 4`), dolayisiyla `p = {u_min, u_max}` ciftinin ortak 3-AP ortagi yoktur (`T(u_min) cap T(u_max) = empty`) ve `A_min(u_min, u_max)` icindeki `3, 5, 7, ...` tek katlari `Q`'da kalirken ic `C` ogeleri atlandigindan `p not in P_{|u_min|}`.
  - **4c (`c_m - g_m = 1, G_m = 1`):** Tek iyi cift vardir (`a_k = 2` veya bir ayni-isaretli ardisik cift). `k = 0..6` uzerindeki tum `46` normallesmis tek-bilesenli `Delta = 2, c = 5` sablonu Lemma 2 kapanisiyla denetlenmis ve **`0/46`** sablon sifir-kayip kosulunu gecebilmistir (`bosluk_h4_1_single_comp_delta2_audit`).
- **Kapatilan Bosluk:** Tek tek-kisim bilesenli tum `c >= 5` yapilari icin `|G| <= C(N, 2) - 3` (keyfi `R`) kapanmistir.

### Lemma 5 (Genel `c = 5`, `R != empty` Iddiasinin Curutulmesi — Iki Tek-Kisimli `Delta = 2` Karsi-Ornegi)
- **Varsayimlar:** `c = 5`, `C = C_{m_1} U C_{m_2}` (`m_1 != m_2` tek), `Delta_1 = Delta_2 = 1`, `R != empty`.
- **Ifade:** `N = 25, z = 13` (`[-12, 12]`) uzerinde `C = {-6, -4, 2, 6, 8}` (`C_1 = {2, -4, 8}`, `C_3 = {-6, +6}`) icin `|Z| = 29` (tumu saf AP), `|R| = |K_Q(Z)| = 16`, `|Z| - |R| = 13 > 12 = 5*6/2 - 3` ve **`|G| = 298 = C(25, 2) - 2`** saglayan gecerli bir `G` ailesi vardir.
- **Yapisal Neden:** `C subseteq 2*Z` oldugundan `[-8, 8]_2 \ ({0} U C) = {-8, -2, 4}` kumesi adimi `6` olan bir 3-AP'dir; dolayisiyla `S_2` tek basina `B(C)` icindeki `9` kotu ciftin tamamini kapsayabilir. Olceklenmis aile her `d >= 1, eps in {+1, -1}` icin `min(L, R_end) >= 12d` kosuluyla gecerlidir.
- **Kapatilan Bosluk:** Genel `c >= 5, R != empty` ifadesindeki gizli tek-bilesen varsayimini ortaya cikarip `c = 5` genel sinirini kesin olarak curutur.

### Lemma 6 (Iki Tek-Kisim Bilesenli `Delta = 2` ve `max(c_{m_1}, c_{m_2}) >= 4` Kapanisi)
- **Varsayimlar:** `C = C_{m_1} U C_{m_2}` (`m_1 != m_2` tek, `Delta_{m_1} = Delta_{m_2} = 1`) ve genelligi bozmadan `c_{m_1} >= 4` (tum `c >= 7` ile `c = 6` icin `4+2` ve `5+1` bolunmeleri).
- **Ifade:** `C_{m_1} supseteq {d_1, -2d_1, 4d_1, -8d_1}` (`eps_1 = +1`). `p_1 = {d_1, -8d_1}` icin `A_min(p_1)` icindeki `-4d_1, -d_1` tek kismi `m_1` oldugundan `C_{m_2}`'de olamaz (`Q`'da kalir), `-2d_1 in C_{m_1}` ve `C_{m_2}` yalniz bir tek-kisim sinifina (`3m_1`, `5m_1` veya `7m_1`) isabet edebilir; dolayisiyla `p_1 not in P_{d_1}` kosulsuzdur. `p_1 = e_B` durumunda `C_{m_2}`'nin `A_min(u, x) cap Q` kumesini 2-elemanli AP'ye dusurerek yaptigi delik-kurtarma girisimleri (orn. `-3d_1 in C_{m_2}, x = -4d_1` veya `-6d_1 in C_{m_2}, x = 2d_1`) Lemma 2 geregi diger `Q`-noktasini (`-d_1` veya `-4d_1`) `B` icine zorlayip `{-8d_1, -d_1} not in P_{d_1}` veya `{-4d_1, d_1} not in P_{d_1}` celiskisini dogurur.
- **Acik Kalan Tek Alt-Durum:** `c = 6` icin simetrik `(c_{m_1}, c_{m_2}) = (3, 3)` bolunmesi (`m_1, m_2 in {1,3,5,7}`, `p_1, p_2 in {1,2}` taramasinda `0` adet tumu `P_d` icinde kalan sablon bulundu, ancak genel analitik ispat henuz yazilmadi).

## 3. BOSLUK-H4-2: N=33 Global MILP Log Ozeti ve Dogrulama

Hedef ornek: `N = 33, z = 17, c = 5, C = {1, -2, 4, -8, 16}` (`[1..33]` icinde `{9, 15, 18, 21, 33}`).

| Parametre / Olcum | Deger |
|---|---|
| Bos olmayan `Q`-AP kesit sayisi | `672` |
| Toplam buyuk aday kume (`|A| >= 4`) | `20,991` (`3,938` `confs <= 4` + `17,053` `confs >= 5`) |
| AP aday sayisi (`confs >= 5` olanlar) | `32` (`2` adet: `[-15,-12,-9,-6,-3,0]`, `[0,3,6,9,12,15]`) |
| Teorem 1 ile elenen (`|K_C(B)| = 0`) | `3,501` (`1,617` adet `confs >= 5`) |
| Asama 1 AP-Yalniz Kesin MILP (`M_global`) | `14` (`mip_gap = 0.000000`, `0.0051s`) |
| Asama 2 Kesin `|U(B)| <= 3` Budamasi Sonrasi | `984` AP-olmayan (`36` adet `confs >= 5`) + `32` AP |
| Asama 3 MILP Boyutu (SciPy 1.15.2 HiGHS) | `2,222` ikili degisken, `2,371` taban kisit, `6` kaldirilmis kesme |
| Sertifikali Global Optimum | **`|Z| - |R| = 11.0`**, **`|G| = 524 = C(33, 2) - 4`** |
| **Optimality Gap (`mip_gap`)** | **`0.000000` (0.00%)** |
| **Toplam Cozum Suresi (Wall Time)** | **`8.7999s`** (izole sandbox VM, `0.0000 USD`) |

### Dal-Kesme (Branch-and-Cut) Yineleme Gunlugu

| Iter | Durum | `obj = |Z|-|R|` | `|G|` | `mip_gap` | Secilen (AP + non-AP) | Catisma | Sure (s) |
|---:|---:|---:|---:|---:|---|---:|---:|
| 1 | `0 (OPTIMAL)` | `12.0` | `525.0` | `0.000000` | `18 (12 + 6)` | `1` | `1.3268` |
| 2 | `0 (OPTIMAL)` | `12.0` | `525.0` | `0.000000` | `18 (12 + 6)` | `1` | `1.3184` |
| 3 | `0 (OPTIMAL)` | `12.0` | `525.0` | `0.000000` | `18 (12 + 6)` | `2` | `1.3342` |
| 4 | `0 (OPTIMAL)` | `12.0` | `525.0` | `0.000000` | `18 (12 + 6)` | `1` | `1.3761` |
| 5 | `0 (OPTIMAL)` | `12.0` | `525.0` | `0.000000` | `18 (12 + 6)` | `1` | `1.3752` |
| **6** | **`0 (OPTIMAL)`** | **`11.0`** | **`524.0`** | **`0.000000`** | **`15 (12 + 3)`** | **`0`** | **`1.3865`** |

Sertifikali `15` uyeli optimal `Z` tanigi (`12` AP + `3` non-AP: `{-8,-4,-2,0}`, `{0,1,2,4}`, `{0,4,8,16}`) ve `N = 25` karsi-ornek tanigi `data/erdos272_eylem64949_h4_verified_witnesses.json` dosyasinda saklanmistir.
