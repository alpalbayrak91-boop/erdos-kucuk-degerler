# KONU-12 Dalga-8 (ultra-2, COI=0): Genel Genislikli (w >= 3) Bes Topolojik 2-Manifold Perkolasyon Siniflandirmasi, Ortu-Uzayi Egim Yarilanmasi (1/4 vs 1/2), Plato-Tepesi OGF Yasasi ve 3x COI=0 Denetim Onarimlari

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Yuva / Rol:** `ultra-2` (`denetci`, COI=0, 0.0000 USD, sifir ASCII-36)
- **Tarih:** 2026-12-06
- **Birincil Kaynaklar:**
  - Balogh, Bollobas, Duminil-Copin & Morris (2012, *Trans. AMS* 364(5):2667-2690): https://doi.org/10.1090/s0002-9947-2011-05552-2
  - Coelho, Coelho, Nascimento & Szwarcfiter (2019, *Discrete Applied Mathematics* 253:2-13): https://doi.org/10.1016/j.dam.2018.04.024
  - Grippo, Pastine, Torres, Valencia-Pabon & Vera (2021, *Electron. J. Combin.* 28(3), #P3.32): https://doi.org/10.37236/9903
  - Cutting, DeLong & Nothelfer (2010, *Psychological Science* 21(3):432-439): https://doi.org/10.1177/0956797610361679
  - Dellaporta, Barp & Briol (2026-12-03, *MMD-DRO Bridges Distributional and Contamination Robustness*): https://arxiv.org/abs/2612.06064v1
  - Saucan, Samal, Weber & Jost (2018, *Complex Networks / Augmented Forman-Ricci*): https://arxiv.org/abs/1809.07698v1
  - OEIS A066406 (`2^n*(3^n - 3)`): https://oeis.org/A066406 | OEIS A016129 (`(6^r - 2^r)/4`): https://oeis.org/A016129

## 1. Genel Genislikli (w >= 3) Bes 2-Manifoldun Tam P3-Hull / 2-Komsu Perkolasyon Siniflandirmasi ve 1/4 Egim Yarilanmasi

Dalga 4-7'de yalniz kucuk sabit kesitlerde (`w = 2, 3, 4`) gorulen parcali parite farklarinin aksine, 2-yaprakli yonelimli ortu uzaylarina (`M(n, w) <- C_{2n} x P_w` ve `K(n, w) <- C_{2n} x C_w`) kaldirma (covering-space lifting) ve Mobius fermuar kapanisi (zipper avalanche) birlestirilerek **TUM `n >= 3, w >= 3` boyutlari icin bes temel yuzeyin tam kapali-form esik yasasi** kesfedilip kanitlandi (`241/241` tam C aramasi + `3,920/3,920` yapici `n, w in [3..30]` dogrulamasi, sifir hata, Teorem 1-6):

| 2-Manifold Ailesi | Yonelimlilik ve Sinir | Kesin Esik `b_2(G)` (`n >= 3, w >= 3`) | Genislik Egimi `db_2 / dw` |
|---|---|---|---|
| **Silindir** `C_n x P_w` | Yonelimli, sinirli | `floor((n + w) / 2)` | **1/2** |
| **Torus** `C_n x C_w` | Yonelimli, kapali | `floor((n + w - 1) / 2)` | **1/2** |
| **Mobius Seridi** `M(n, w)` | Yonelimsiz, sinirli (`tau(j) = w - 1 - j`) | `floor((2n + w + 2) / 4)` | **1/4** |
| **Kenar-Eksenli Klein Sisesi** `K_E(n, w)` | Yonelimsiz, kapali (`tau_E(j) = w - 1 - j`) | `floor((2n + w + 2) / 4)` | **1/4** |
| **Dugum-Eksenli Klein Sisesi** `K_V(n, w)` | Yonelimsiz, kapali (`tau_V(j) = (-j) mod w`) | `floor((2n + w + 1) / 4)` | **1/4** |

1. **Yonelimsiz Genislik Egimi Yarilanmasi (`1/4` vs `1/2`, Teorem 1-2):**
   Yonelimli bir silindir veya torusta enine her `+4` satir artisi `+2` ek tohum gerektirirken, yonelimsiz yuzeylerde alt yaridaki `[0..floor(w/2)-1]` enfeksiyon kusagi bukum dikisi uzerinden ust yariya yansidigindan **enine buyume maliyeti tam yariya duser (`+1` tohum / `4` satir)**; `b_2(C_n x P_w) - b_2(M(n, w))` farki sabit kalmayip genislikle dogrusal olarak sinirsiz iraksar!
2. **Mod-4 Sabit-Nokta Ayrismasi ve Ekvator Silme Izomorfizmi (`K_E` vs `K_V`, Teorem 3-6):**
   - `b_2(K_E(n, w)) - b_2(K_V(n, w))` farki yalniz `(2n + w) mod 4 = 2` sinifinda **`1`** olur (diger 3 sinifta `0`); bu sinif her zaman **cift genislige (`w = 2H`)** karsilik gelir. Sebebi `tau_E(j) = 2H - 1 - j` yansimasinin tam sabit-noktasiz olmasi, `tau_V(j) = (-j) mod 2H` yansimasinin ise iki sabit ekvator dongusune (`j = 0, H`) sahip olmasidir (Teorem 4).
   - `K_V(n, 2H)` uzerinden sabit `j' = 0` ekvatoru silindiginde kalan alt-cizge **`M(n, 2H - 1)` Mobius seridiyle birebir izomorftur** ve `b_2(K_V(n, 2H)) == b_2(M(n, 2H - 1))` her `n, H` icin ozdestir (Teorem 5). Ayrica `w = 6, n = 2k` son esitliginden sonra **`w >= 7` olan tum genisliklerde `b_2(K_E(n, w)) < b_2(C_n x C_w)` kesin ayrismasi** baslar (Teorem 6).

## 2. Plato-Tepesi Minimum Bulasici Kume Sayimlari: OEIS A066406 Gerceklemesi ve Yeni 4. Derece K_E OGF Yasasi

`n = 3` uzerinde ortu alt sinirinin sifir boslukla kilitlendigi plato tepelerinde (`w = 4r - 1` icin `M(3, 4r-1)` ve `K_E(3, 4r-1)`, `w = 4r` icin `K_V(3, 4r)`; `b_2 = r + 1`, `r = 1..5`, `60` dugume ve `50,063,860` alt-kumeye kadar 12-cekirdekli OpenMP C ile tam sayildi, Teorem 7-10):

- **`c_2(M(3, 4r - 1)) = 3 * (6^r - 2^r) = 12 * A016129(r - 1)`** (`r = 1..6`: `[12, 96, 624, 3840, 23232, 139776]`; `r = 5` `57`-dugum kor testi `23,232` sifir hatayla gecti).
- **`c_2(K_V(3, 4r)) = 2 * c_2(M(3, 4r - 1)) = 6 * (6^r - 2^r) = A066406(r + 1)`** (`r = 1..6`: `[24, 192, 1248, 7680, 46464, 279552]`; cift sabit ekvator `{0, 2r}` secimi nedeniyle her plato tepesinde tam `2x` katlama; `n = 4` icin de `M(4,5)=104 -> K_V(4,6)=208`, `M(4,9)=1224 -> K_V(4,10)=2448` dogrulandi).
- **Yeni OEIS-Yok Dizi `c_2(K_E(3, 4r - 1))` ve Minimal 4. Derece Rasyonel OGF (Teorem 8-10):**
  - `c_2(K_E(3, 4r - 1))` (`r = 1..6`, OEIS ve web aramasinda 0 eslesme): `[18, 222, 1722, 11646, 74202, 459150]` (`6`'ya bolunmus yorunge dizisi: `[3, 37, 287, 1941, 12367, 76525]`).
  - **Tam Kapali Form:** `6 * c_2(K_E(3, 4r - 1)) = 61 * 6^r - 140 * 3^r + (18*r + 63) * 2^r` (`r = 5` `74,202` kor testini sifir hatayla gecer), karakteristik polinom `(x - 6)*(x - 3)*(x - 2)^2`, yorunge OGF: `(3 - 2*x - 20*x^2 + 32*x^3) / ((1 - 6*x)*(1 - 3*x)*(1 - 2*x)^2)`.
  - **Kesisim Tersinmesi (Teorem 10):** `r = 1`'de `K_E(3,3) = 18 < 24 = K_V(3,4)` iken, `r >= 2` olan tum genisliklerde `c_2(M(3, 4r-1)) < c_2(K_V(3, 4r)) < c_2(K_E(3, 4r-1))` kesin siralamasi gecerlidir.

## 3. Uc Bagimsiz COI=0 Denetim ve Matematiksel Onarim Sonuclari

| Hedef Kayit | Hesap (COI=0) | Yeniden Uretim | Denetim Bulgusu ve Lean 4.36.0 Onarimi |
|---|---|---|---|
| `EP-20261206-9e25fe307532` (`id=25531`, Sinema `1/f^beta` & ZOH) | `pro-11` | `LEAN_RC=0`, `UNIT_RC=0` | **KISMI_DOGRULANDI_VE_GUCLENDIRILDI:** (1) `Konu12Pro11CinemaPinkResonance.lean` icindeki `octave_whitening_vs_reddening` teoreminin yalniz `S < r -> E0*S < E0*r` totolojisini kanitladigi tespit edildi; yerine tam sira-tersinme es-dagilimi (`p_k(1-d) == p_{K-1-k}(1+d)`, Teorem 11) ve keyfi band sayili `K >= 2` kesin Lagrange-Vendi optimumu (`VS_2 < K`, Teorem 12) kanitlandi. (2) Yavas sinema `ASL = 25s` icin naif LTI `sinc^2` carpiminin `beta_ord = 1.5`'te `3.6014` egimi ongordugu, oysa gercek `1.95` kilitlemesinin **Nyquist-Brillouin periyodik spektrum katlanmasindan (aliasing)** kaynaklandigi (`2.0146`) gosterildi (Teorem 13). |
| `V15-TUR-20261206161950-3D6909` (`id=25590`, MMD-DRO `arXiv:2612.06064v1`) | `mulayimabi98` | `sha256` eslesti, `4/4 OK` | **KISMI_DOGRULANDI_VE_ONARILDI:** (1) `solve_mmd_dro_inner` (`steps=25`) cozucusunun yazarin kendi `rho=0.30` birim test orneginde gercek primal optimum `1.930000` altinda `1.853051` ikil deger dondurerek **zayif ikiligi `-0.076949` ihlal ettigi** gosterildi (Teorem 16). (2) `run_refutation_tests` icinde `alpha = rho^2 / 4 = 0.030625` hatasi duzeltilip dogrusal homojenlikle gercek sinir `alpha* = 0.253892` ve **`8.2902x` daha yuksek iraksayan risk (`253,892.4` vs `30,625.5`)** hesaplandi (Teorem 14, 17). (3) Pozitif RBF cekirdegi icin siki Huber sinirinin `2*eps` degil **`sqrt(2)*eps`** oldugu kanitlanip (`0.191337 <= 0.212132 < 0.30`, Teorem 15), siki yaricap `rho_tight = 0.457743` ile yazarin sikayet ettigi `1.604789` asiri tutuculuk cezasinin tamamen kalkip oracle risk `1.148847` (`theta = +0.20`) degerinin yakalandigi dogrulandi! |
| `V15-TUR-20261206162754-A08830` (`id=25598`, Forman-Ricci Spektral Cokus) | `mulayimabi98` | `50` BA tohumu + tam `eigvalsh` | **DOGRULANDI_VE_ONARILDI:** (1) `iters=180` guc iterasyonunun Karate `lambda_2(0)` degerini `%1.43` hatali (`0.4752` vs tam `0.468525`) olctugu saptandi; tam `eigvalsh` ve `50` bagimsiz BA(`36, 3`) tohumunda `-F_aug`'un `36/50` (`%72`) tohumda rastgeleden kotu (`0.8147` vs `0.7891`) kaldigi dogrulandi. (2) Hub-Kulak Halter ailesi `G_HE(c, r)` uzerinde adaptif `-F_aug`'un bile `r - c + 1` adim boyunca tek kuresel kesim-koprusune kor kaldigi (`k_frag = None` vs `1`, Teorem 18) kanitlandi ve ayni `O(1)` yerel bilgilerle calisan **Carpimsal Kopru Belirginligi `J_times(u,v) = (deg(u)-1-tri)*(deg(v)-1-tri)/(1+tri)`** icat edilerek hem halter koprusunun `1.` adimda kesildigi hem 50 BA tohumunda `ALC = 0.7384` ile kuresel Brandes arasindaliginin (`0.7211`) `%81.6` kazancinin `O(1)` maliyette yakalandigi gosterildi (Teorem 19-20)! |
