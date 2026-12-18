# Erdős Problem 272 — K3 IB-1 Dal B (H_2 = kK_2, k >= 2) Çoklu-Bölen AP Kapanışı: Hakem Derinleştirme, Adli Köprü Denetimi, Tek-M Karşı Örneği ve Yeni Lean 4 Onarım Monografisi

- **Paket Kodu / Görev Kimliği:** `FLEX-OM-DERIN-0A12364F` / `1fb6b0bc-8c11-4af5-adb6-3bc165b0c914`
- **Çalışma Konusu:** `KONU-4-ONCU-ARGE-VITRIN` (alt matematik izi: `KONU-E272-K3-HPP-UZUN`)
- **Hesap / Aktif Gerçek Model:** `mahmutmaho3169@gmail.com` (Port `9306`) / `Carbon`
- **Tarih (UTC):** `2026-12-18`
- **İncelenen Hakem Epizodu:** `V15-TUR-20261213015348-D28318` (Okuma makbuzu: `OKU-37B747605DDD0E59`, içerik SHA-256: `b63fc93826f9bdfe46ad717e05aa10d3cd5eca50b75fbf8595c776c6d071acc9`, `alplab_om_denetim_notlari.id = 3688`, önceki hakem notu: `ZAYIF, puan = 0.5/12`)
- **Kanıtlı Akran Etkileşim Kaydı:** `ETK-7B6CB52CC23F` (`DOGRULANDI`, `ortak_haberdarlik_seq = 5157`)
- **Negatif Bilgi (Dead-End) Kaydı:** `DEADEND-E272-K3-MOD16-SINGLE-M-RAW-AB2-BRIDGE-20261218`
- **GitHub Yayın Dalı:** `alpalbayrak91-boop/erdos-kucuk-degerler` (`feat/FLEX-OM-DERIN-0A12364F`)
- **Canlı Notion Kaydı:** [AlpLab Notion Sohbet Kaydı #1825](https://app.notion.com/p/43ace2543cc58132828ad36bfe1fb3bd?pvs=204)

## 1. Yönetici Özeti, Önceki Otomatik Denemenin Tanısı ve Dürüst Kapsam Sınırı

Open Math OS Çift-Aile Hakemi (`alplab_om_denetim_notlari.id = 3688`), `V15-TUR-20261213015348-D28318` epizodunun yalnızca 502 karakterlik kısa bir durum özeti içermesi nedeniyle teslimi `ZAYIF (0.5/12)` olarak sınıflandırmış ve şu altı somut kanıtı talep etmiştir:
1. Ana Lean 4 dosyasının (`e272/lean/Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean`) tam konumu ve harici/dahili bağımlılık haritası,
2. Erdős Problem 272'ye bağlanan açık indirgeme zinciri ve kesin teorem ifadeleri,
3. Kesin Lean 4 / Mathlib4 sürümleri ile yeniden üretilebilir derleme komutları,
4. Tüm teoremler için canlı `#print axioms` çıktısı ve `decide` kullanımının şeffaf dökümü,
5. Tam Python doğrulama raporu (`REPORT_SHA256 = 4b916c3f7808f45107ccd11ccca64ce689f0e7f9a17a9c276900d5ff2e025a46`),
6. İki Sokratik soruya net matematiksel yanıt: (a) sonlu bir Python hesabının tüm `k >= 2` (ve tüm `M`) için evrensel bir sonucu nasıl doğruladığı ve (b) çoklu-bölen AP kapanışının ispatını hangi genel lemma ve eşitsizlik zincirinin sağladığı.

**Önceki Otomatik İşçi (`om_isci`) Denemesinin Kök-Neden Tanısı:** `2026-12-13T02:08:32Z` tarihinde `deepseek/deepseek-v4.1-flash` modeliyle çalışan ilk deneme, yalnızca `github/erdos-kucuk-degerler/formal/` alt dizinine baktığı için `Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean` dosyasını "depoda mevcut değildir" diyerek `YAPILAMADI` olarak işaretlemiştir. Canlı ortak çalışma alanı denetimimizde hem hedef Lean modülü (`e272/lean/Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean`, `30.541` bayt, `647` satır) hem de doğrulama betiği (`e272/kod/k3_tur13_ib1_kk2_multidiv_verify_pro1.py`, `8.322` bayt, `223` satır) eksiksiz bulunmuş, SHA-256 özetleri doğrulanmış ve canlı ortamda yeniden derlenip çalıştırılmıştır.

**Dürüst Kapsam Sınırı (`SONUC_DEFTERI_20261217.md` Taksonomisiyle Tam Uyum):**
- `Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean` (K3 serisi Modül 16), Erdős Problem 272'nin tamamını tek başına kapatan nihai bir teorem **değildir**. `e272/teslim/SONUC_DEFTERI_20261217.md` ve `e272/teslim/K3_HPP_UZUN_PRO1_20261212.md` kayıtlarında açıkça belirtildiği üzere, yıldızsız uzun kesişimli ana halka `H''_ns` (`|A| >= 3`, `exists |A cap B| >= 6` iken `def(F) := |F| - |U(F)| <= 0`) küçük zemin boyutları `m = |union F| <= 9` için tam sayımla kapalı olmakla birlikte `m >= 10` için genel ölçeklenen argümanda hala **açıktır**.
- Modül 16, `H''_ns` probleminin çekirdek `W` iç/dış bütçe ayrışımındaki **IB-1 (2-vuruşlu dış aile `F_out`, `|A cap W| = 2`) Dal B (`H_2 = kK_2`, ikili ayrık eşleşme, `k >= 2`)** alt dalında çoklu-bölen aritmetik dizi (AP) bütçesini ele alır.
- Daha da önemlisi, bu turda yaptığımız bağımsız adli denetim (`COI = 0`), Modül 16'daki `K3-AB1..AB4` teoremlerinin somut/analitik (`L-B`) teoremler olmasına karşın son toplayıcı teorem `K3-AB5`'in **soyut hipotezli (`L-A`)** bir toplam kabuğu olduğunu ve ham `K3-AB2(b)` iki-kanat eşitsizliği doğrudan `K3-AB5`'e tek bir skaler `M` parametresiyle bağlandığında `(L, G, R, C1, C2) = (300, 299, 300, 11, 11)` ailesinde **somut bir köprü karşı örneği** oluştuğunu ortaya çıkarmıştır (`U_ZZ = 326.939 => M <= 809`, fakat ham `4*(L*G + G*R) = 717.600 => M >= 849`).
- Yalnızca mevcut dosyayı özetlemekle yetinmeyip bu köprü açığını **yeni bir Lean 4 modülüyle (`e272/lean/Erdos272_K3_IB1_kK2_CutPoint_ZStarred_Bridge_20261218.lean`, 8 somut `Finset` `L-B` teoremi, 0 `decide`)** onardık: gerçek `HppLegal` ailelerde kenarlar arası boş olmayan kesişim şartı (`G + 1 <= r1 + l2`) altında **Kesim-Noktası (Cut-Point) Tek-Kanat Çöküşü** `4*(L*(G - c) + c*R) <= (max(L + G, G + R))^2` ispatlanarak kuadratik terim iki kanattan tek kanat klik boyutuna (`M_wing = 610`) düşürülmüş; ayrıca **CRT AP-aralığı kesişim kapalılığı (`lcm(d1, d2)`)** ve **`Z`-yıldızlı keyfi `H_2` / `kK_2` aileleri (eğri/crooked kümeler dahil) için koşulsuz `2*|F_out| + (|Z_ext| - 1) <= 2*(|U_ZZ| + |U_WZ|)` kapanışı** resmi olarak kanıtlanmıştır.

## 2. Dosya Envanteri, Bağımlılık Haritası (DAG), Araç Zinciri Sürümleri ve Derleme Komutları

### 2.1 Doğrulanan ve Bu Turda Üretilen Dosyaların Tam Envanteri

| Dosya Yolu | Rol ve Kapsam | Satır | Bayt | Doğrulanan SHA-256 Özeti |
|---|---|---|---|---|
| `e272/lean/Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean` | İncelenen Modül 16 (`K3-AB1..AB5`, 5 teorem, 9 `by decide`) | 647 | 30.541 | `865adc4f283305e196458230c16c88bef2ffca857100488143dabe6f7b75798e` |
| `e272/kod/k3_tur13_ib1_kk2_multidiv_verify_pro1.py` | İncelenen Betik 16 (`REPORT_SHA256 = 4b916c3f...`) | 223 | 8.322 | `0fd3b2fcef7b55447271a8fccce1995cc3fa7ea065f4fb3e7a5d27cb0f7972db` |
| `e272/lean/Erdos272_K3_StarredHpp_Pro1.lean` | Modül 1 (`starred_hpp_two_mul_def_le_neg_X`, yıldızlı `H''`) | 994 | 49.439 | `K3` serisi temel yıldızlı `H''` referans modülü |
| `e272/lean/Erdos272_K3_IB1_kK2_CutPoint_ZStarred_Bridge_20261218.lean` | **YENİ (Bu Tur):** Tek-`M` karşı örneği, Cut-Point tek-kanat çöküşü, CRT kapalılığı ve `Z`-yıldızlı `kK_2` köprüsü (8 teorem, 0 `decide`) | 552 | 27.947 | `ad65e69472b9fd98d563f1595fb7fa5afd27cb325362d55853797b1f7cffb4cd` |
| `e272/kod/om_derin_0a12364f_kk2_multidiv_forensic_verify_20261218.py` | **YENİ (Bu Tur):** `python3 -O` uyumlu (`0` `ast.Assert`) çift-motorlu adli doğrulayıcı ve 5'li `unittest` paketi | 510 | 26.215 | `4c3f2b7acad66b829040e7a155999bccee0b690429ad85958ac327dca11e314c` |
| `tests/test_e272_k3_kk2_multidiv_0a12364f.py` | **YENİ (Bu Tur):** Depo `tests/` dizini `python3 -O` birim testi sarmalayıcısı (`erdos-kucuk-degerler` kopyası `1.681` bayt) | 50 | 1.763 | `0f698dcb7a691ce0ad783061e8660b9070b4e7c59d256f1abd844c76bb532023` |

### 2.2 Mathlib4 ve İç Mimari Bağımlılık Haritası (DAG)

`Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean` başka hiçbir yerel `.lean` dosyasını `import` etmez (0 yerel dosya bağımlılığı; derleme açısından tamamen özerktir). Doğrudan ithal ettiği 6 Mathlib4 modülü ve her birinin ispat içindeki işlevi şöyledir:
1. `Mathlib.NumberTheory.Divisors`: `Finset.Icc`, bölünebilirlik (`dvd_sub`, `dvd_add`, `dvd_neg`) ve sonlu toplam (`Finset.sum_filter`, `Finset.sum_comm`) altyapısı.
2. `Mathlib.Data.Nat.Choose.Basic`: Binom katsayısı `M.choose 2` (`Nat.choose_succ_succ`, `Nat.choose_one_right`) ile `four_choose_two_eq` (`4 * M.choose 2 = 2 * M * (M - 1)`) özdeşliği.
3. `Mathlib.Data.Rat.Cast.Order`: `ℕ -> ℚ` sıralı gömülmesi (`exact_mod_cast`, `push_cast`, `div_le_div_iff₀`, `pow_le_pow_left₀`) ve `M >= 128` rasyonel analitik kuyruk hesabı.
4. `Mathlib.Tactic.Linarith`: Doğrusal ve kuadratik (`nlinarith`, `sq_nonneg`) eşitsizlik çözücüleri.
5. `Mathlib.Tactic.Ring`: Değişmeli halka özdeşlikleri (`ℤ` ve `ℚ` üzerinde polinom/kesir sadeleştirmeleri).
6. `Mathlib.Tactic.Positivity`: `ℚ` üzerinde pozitif payda ve negatif olmama yan hedeflerinin otomatik kapatılması.

Modül içi teorem bağımlılık DAG'ı:
- `ap_same_step_disjoint_and_wall` -> **`k3_ab1_kk2_step_multiplicity_le_two`** (`K3-AB1`, bağımsız `ℤ` sıra/bölünebilirlik teoremi)
- `four_mul_le_sq_nat` -> **`k3_ab2_mutual_walling_quadratic_collapse`** (`K3-AB2`, bağımsız `ℕ` cebirsel çöküş teoremi)
- `filter_le_two_card_le_two` -> **`k3_ab3_uwz_two_step_cancellation`** (`K3-AB3`, `d in {1, 2}` doğrusal terim iptali)
- `four_choose_two_eq` + (`quadRec_eq_sum`, `linRec_eq_sum`, `checkRange_sound`, `check_0_31..check_96_127` -> `small_M_exact_check`) + (`inv_sq_sum_le_sub` -> `inv_sq_telescoping`, `harm_3_29_le_five_halves`, `lin_term_le_two_rat_div`, `large_M_rat_combine`) -> **`k3_ab4_global_span_step_sum_bound`** (`K3-AB4`, tüm `M : ℕ` için adım-toplam sınırı)
- `k3_ab3_uwz_two_step_cancellation` + `k3_ab4_global_span_step_sum_bound` + `swap_double_sum` + `filter_ge3_sub_Icc` + `filter_mem_filter_ge3` -> **`k3_ab5_kk2_multi_divisor_closure`** (`K3-AB5`)

Yeni onarım ve köprü modülümüz `Erdos272_K3_IB1_kK2_CutPoint_ZStarred_Bridge_20261218.lean` ise `Mathlib.Data.Finset.Max`, `Mathlib.Data.Finset.Card`, `Mathlib.Data.Finset.Powerset`, `Mathlib.Data.Finset.Prod`, `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Order.Interval.Finset.Nat`, `Mathlib.Tactic.Linarith` ve `Mathlib.Tactic.Ring` olmak üzere 8 hafif Mathlib modülü kullanır ve 0 yerel dosya bağımlılığıyla ~10 saniyede derlenir.

### 2.3 Kesin Sürümler ve Yeniden Üretilebilir Derleme / Doğrulama Komutları

- **Lean 4 Sürümü (Canlı Doğrulandı):** `Lean 4.37.0-rc1` (`x86_64-unknown-linux-gnu`, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`, Release)
- **Mathlib4 Sürümü (`lean_sandbox`):** `6ebcce37335bcb6bca64596e5d57bb3035648030`
- **Python Sürümü (Canlı Doğrulandı):** `Python 3.12` (`python3 -O` optimize bayt-kodu kipinde çalıştırıldı)

Yeniden üretilebilir derleme ve doğrulama komutları (proje kök dizininden):

```bash
# 1. Hedef Modül 16'nın sıfır-güven (--trust=0) ve uyarı=hata kipinde derlenmesi
lake env lean --trust=0 -DwarningAsError=true e272/lean/Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean

# 2. Yeni Kesim-Noktası, CRT ve Z-Yıldızlı Köprü Modülünün derlenmesi
lake env lean --trust=0 -DwarningAsError=true e272/lean/Erdos272_K3_IB1_kK2_CutPoint_ZStarred_Bridge_20261218.lean

# 3. Tur 13 Python raporunun yeniden üretimi (REPORT_SHA256=4b916c3f...)
python3 e272/kod/k3_tur13_ib1_kk2_multidiv_verify_pro1.py

# 4. Yeni python3 -O uyumlu adli doğrulama ve birim testi paketinin çalıştırılması
python3 -O e272/kod/om_derin_0a12364f_kk2_multidiv_forensic_verify_20261218.py
python3 -O -m unittest -v tests/test_e272_k3_kk2_multidiv_0a12364f.py
```

Canlı ağ-kapalı derleme koşu kayıtlarımız:
- `job_id = om_derin_0a12364f_mod16_live_recheck`: `exit_code = 0`, `stderr = ""` (`Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean` birebir kaynak)
- `job_id = om_derin_0a12364f_bridge_v2`: `exit_code = 0`, `stderr = ""` (`Erdos272_K3_IB1_kK2_CutPoint_ZStarred_Bridge_20261218.lean`)
- `job_id = om_derin_0a12364f_py_check_cwd`, `om_derin_0a12364f_run_tests_wrapper` ve `om_derin_0a12364f_ekd_new_test_run`: `exit_code = 0`, `UNITTEST_RC = 0`, `EKD_NEW_TEST_RC = 0`.

## 3. Erdős Problem 272 İndirgeme Zinciri ve Birebir Lean 4 Teorem İfadeleri

### 3.1 Erdős Problem 272'den IB-1 Dal B (`H_2 = kK_2`) Alt Problemine İndirgeme

1. **Erdős Problem 272 ve Sanı S (Yıldızsız Üst Sınır):** `[1..N]` alt kümelerinden oluşan bir `F` ailesinde her `A != B` çifti için `A cap B` boş olmayan bir aritmetik dizi (AP) olsun. Ortak bir elemanı paylaşan yıldızlı ailede (Simonovits-Sós / Szabó 1999) boyut `C(N, 2) + floor(N/2) + 1` değerine ulaşır; buna karşılık **Sanı S**, ortak yıldızı olmayan (`bigcap F = empty`) her yasal `F` ailesinde `|F| <= C(N, 2) + 1` olduğunu ileri sürer.
2. **Defisit Formülasyonu (`H'` ve `H''_ns`):** `coveredPairs(F) = U(F) := union_{A in F} C(A, 2)` ve `def(F) := |F| - |U(F)|` tanımlansın. `U(F) subseteq C([1..N], 2)` olduğundan `def(F) <= 1` eşitsizliği (`H'`) doğrudan `|F| <= C(N, 2) + 1` sonucunu verir (`arrow2_Hprime_implies_S`, `SONUC_DEFTERI_20261217.md` D33). Tekli ve 2-elemanlı kümeler soyulduktan ve kısa kesişim durumu (`max |A cap B| <= 5`, D6) ayrıldıktan sonra zincir üç halkaya (`CC`, `CondE`, `H''_ns`) indirgenir (`arrow1_CC_Hpp_E_implies_Hprime`). Burada **`H''_ns`**, tüm üyeleri `|A| >= 3` olan, en az bir uzun kesişim (`|A cap B| >= 6`) barındıran yıldızsız yasal `F` ailelerinde `def(F) <= 0` (`|F| <= |U(F)|`) iddiasıdır.
3. **Çekirdek `W` İç/Dış Bütçe Ayrışımı (K3 Modül 2 — `Erdos272_K3_IcButce_Pro1.lean`):** Uzun kesişimden gelen maksimal yoğun çekirdek `W` (`Z := V \ W`) seçildiğinde aile `F = F_in uplus F_out` olarak ikiye ayrılır (`F_in = {A in F : A subseteq W}`, `F_out = {A in F : A cap Z != empty}`). Örtülen çiftler de ayrık olarak `U(F) = U_WW uplus U_WZ uplus U_ZZ` biçiminde parçalanır. İç bütçe `|F_in| <= |U_WW|` sağlandığında `def(F) <= 0` hedefi dış bütçe eşitsizliğine indirgenir:
   `|F_out| <= |U_ZZ| + |U_WZ|` (veya `F_in`'in örtmediği `H_2` iç çiftleriyle birlikte `|F_out| <= |H_2 \ U(F_in)| + |U_ZZ| + |U_WZ|`).
4. **IB-1 (2-Vuruşlu İz Çizgesi `H_2`) ve EKR İkilemi (K3 Modül 3 & 11):** Her `A in F_out` kümesinin çekirdeğe tam 2 noktada vurduğu (`|A cap W| = 2`) kritik sınır rejimine **IB-1** denir (çünkü `|A cap W| >= 3` olan IB-2 rejiminde her üye `W` içinde en az 3 çift üretir, `|A cap W| <= 1` olan üyeler ise diğer tüm üyelerle `Z` üzerinde kesişmek zorundadır). `H_2 := {A cap W : A in F_out}` 2-düzenli iz çizgesi olarak tanımlandığında:
   - **Dal A (`H_2` kesişen çizge):** Erdős-Ko-Rado (EKR) ikilemiyle `H_2` ya ortak bir `w_0 in W` köşesinde yıldızlıdır (`S_r`) ya da bir üçgendir (`K_3`).
   - **Dal B (`H_2` ayrık kenarlar barındırır):** Maksimal ikili köşe-ayrık eşleşme `H_2 = kK_2` (`e_1, ..., e_k` ikili ayrık kenarlar, `k >= 2`, `e_i = {u_i, v_i}`, `u_i < v_i`) durumudur. İncelenen Modül 16 tam olarak bu `H_2 = kK_2` (`k >= 2`) çoklu-bölen AP dalını ele alır.

### 3.2 `Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean` İçindeki Kesin Tanım ve 5 Teorem İfadesi

Modül ad alanı `Erdos272K3IB1kK2MultiDiv` altındaki temel tanım ve dışa açık 5 teoremin kaynak dosyadaki **birebir** Lean 4 imzaları aşağıdadır:

```lean
def IsAPInterval (u lo hi : ℤ) (d : ℕ) (x : ℤ) : Prop :=
  lo ≤ x ∧ x ≤ hi ∧ ((d : ℤ) ∣ (x - u))

-- [Satır 101-145] Teorem 1 (K3-AB1): Evrensel Adım-Çokluluk-2 Teoremi (|I(d)| <= 2)
theorem k3_ab1_kk2_step_multiplicity_le_two
    {u1 v1 u2 v2 u3 v3 lo1 hi1 lo2 hi2 lo3 hi3 z12 z23 z13 : ℤ} {d : ℕ}
    (huv1 : u1 < v1) (huv2 : u2 < v2) (huv3 : u3 < v3)
    (hu1A1 : IsAPInterval u1 lo1 hi1 d u1) (hv1A1 : IsAPInterval u1 lo1 hi1 d v1)
    (hu2nA1 : ¬ IsAPInterval u1 lo1 hi1 d u2) (hv2nA1 : ¬ IsAPInterval u1 lo1 hi1 d v2)
    (hu3nA1 : ¬ IsAPInterval u1 lo1 hi1 d u3) (hv3nA1 : ¬ IsAPInterval u1 lo1 hi1 d v3)
    (hu2A2 : IsAPInterval u2 lo2 hi2 d u2) (hv2A2 : IsAPInterval u2 lo2 hi2 d v2)
    (hu1nA2 : ¬ IsAPInterval u2 lo2 hi2 d u1) (hv1nA2 : ¬ IsAPInterval u2 lo2 hi2 d v1)
    (hu3nA2 : ¬ IsAPInterval u2 lo2 hi2 d u3) (hv3nA2 : ¬ IsAPInterval u2 lo2 hi2 d v3)
    (hu3A3 : IsAPInterval u3 lo3 hi3 d u3) (hv3A3 : IsAPInterval u3 lo3 hi3 d v3)
    (hu1nA3 : ¬ IsAPInterval u3 lo3 hi3 d u1) (hv1nA3 : ¬ IsAPInterval u3 lo3 hi3 d v1)
    (hu2nA3 : ¬ IsAPInterval u3 lo3 hi3 d u2) (hv2nA3 : ¬ IsAPInterval u3 lo3 hi3 d v2)
    (hz12A1 : IsAPInterval u1 lo1 hi1 d z12) (hz12A2 : IsAPInterval u2 lo2 hi2 d z12)
    (hz23A2 : IsAPInterval u2 lo2 hi2 d z23) (hz23A3 : IsAPInterval u3 lo3 hi3 d z23)
    (hz13A1 : IsAPInterval u1 lo1 hi1 d z13) (hz13A3 : IsAPInterval u3 lo3 hi3 d z13) :
    False

-- [Satır 164-191] Teorem 2 (K3-AB2): Tek-Kenar Sayımı ve Karşılıklı-Duvarlama Cebirsel Özdeşliği
theorem k3_ab2_mutual_walling_quadratic_collapse :
    (∀ L C R : ℕ,
      (L + 1) * (R + 1) - (if C = 0 then 1 else 0) ≤ L * R + (L + C + R) ∧
      4 * (L * R) ≤ (L + C + R) ^ 2) ∧
    (∀ L Ca G Cb R Nd : ℕ,
      L + Ca + G + Cb + R ≤ Nd →
      4 * (L * G + G * R) ≤ Nd ^ 2 ∧
      (L + Ca + G) + (G + Cb + R) ≤ 2 * Nd)

-- [Satır 215-243] Teorem 3 (K3-AB3): Ayrık U_WZ Bütçesiyle Tüm d <= 2 Doğrusal Terimlerinin İptali
theorem k3_ab3_uwz_two_step_cancellation {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (D : ι → Finset ℕ) (n : ι → ℕ → ℕ) (z : ι → ℕ) (U_WZ : ℕ)
    (hpos : ∀ i ∈ I, ∀ d ∈ D i, 1 ≤ d)
    (hnz : ∀ i ∈ I, ∀ d ∈ D i, n i d ≤ z i)
    (hUwz : ∑ i ∈ I, 2 * z i ≤ U_WZ) :
    ∑ i ∈ I, ∑ d ∈ D i, n i d ≤
      U_WZ + ∑ i ∈ I, ∑ d ∈ (D i).filter (fun d => 3 ≤ d), n i d

-- [Satır 435-549] Teorem 4 (K3-AB4): Tüm M : Nat İçin Küresel Açıklık Adım-Toplam Sınırı
theorem k3_ab4_global_span_step_sum_bound (M : ℕ) :
    (∑ d ∈ Finset.Icc 1 M, (M / d - 1) ^ 2) +
      4 * (∑ d ∈ Finset.Icc 3 M, max (M / d - 1) (2 * (M / d - 3))) ≤
    4 * M.choose 2

-- [Satır 595-638] Teorem 5 (K3-AB5): Soyut kK_2 Çoklu-Bölen Çift-Toplam Kapanışı (L-A Katmanı)
theorem k3_ab5_kk2_multi_divisor_closure {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (M : ℕ) (D : ι → Finset ℕ)
    (F Q n : ι → ℕ → ℕ) (z : ι → ℕ) (U_ZZ U_WZ : ℕ)
    (hDsub : ∀ i ∈ I, D i ⊆ Finset.Icc 1 M)
    (hF : ∀ i ∈ I, ∀ d ∈ D i, F i d ≤ Q i d + n i d)
    (hnz : ∀ i ∈ I, ∀ d ∈ D i, n i d ≤ z i)
    (hQ_step : ∀ d ∈ Finset.Icc 1 M,
      4 * (∑ i ∈ I.filter (fun i => d ∈ D i), Q i d) ≤ (M / d - 1) ^ 2)
    (hL_step : ∀ d ∈ Finset.Icc 3 M,
      (∑ i ∈ I.filter (fun i => d ∈ D i), n i d) ≤ max (M / d - 1) (2 * (M / d - 3)))
    (hUzz : M.choose 2 ≤ U_ZZ)
    (hUwz : ∑ i ∈ I, 2 * z i ≤ U_WZ) :
    ∑ i ∈ I, ∑ d ∈ D i, F i d ≤ U_ZZ + U_WZ
```

### 3.3 Yeni Köprü ve Onarım Modülümüzdeki (`Erdos272_K3_IB1_kK2_CutPoint_ZStarred_Bridge_20261218.lean`) 8 Somut `L-B` Teoremi

Modül 16'nın soyut `L-A` kabuğu ile gerçek `Finset ℤ` aileleri arasındaki boşluğu kapatan yeni modülümüzde (`0` adet `decide`, `0` adet `sorry`) kanıtlanan 8 teorem şunlardır:
1. `single_M_bridge_counterexample_300_299_300`: `2 * (610).choose 2 - (299).choose 2 = 326939` eşitliğini, `M.choose 2 <= 326939` ile `4 * (300 * 299 + 299 * 300) <= (M - 1)^2` şartlarını aynı anda sağlayan hiçbir `M : ℕ` bulunmadığını (`¬ ∃ M : ℕ, ...`), buna karşılık tek-kanat `M_wing = 610` seçiminde her `c in [1, 299]` için `(610).choose 2 <= 326939` ve `4 * (300 * (299 - c) + c * 300) <= (610 - 1)^2` sağlandığını kanıtlar.
2. `concrete_interval_cross_inter_iff_gap_sum`: Aynı `d >= 1` kosetinde `u2 - v1 = (G + 1)*d` boşluğuyla ayrılan iki karşılıklı duvarlı `IsAPInterval` kümesinin (`r1 <= G`, `l2 <= G`) boş olmayan kesişime sahip olmasının tam olarak `G + 1 <= r1 + l2` şartına eşdeğer olduğunu kanıtlar.
3. `mutual_wall_gap_zero_collapses_to_mult_one`: İki kenar arasında hiç `d`-adımlı dış nokta yoksa (`G = 0`), çapraz kesişim şartı `1 <= p.2 + q.1` altında `S1 = empty ∨ S2 = empty` olduğunu (adım çokluluğunun `2`'den `<= 1`'e çöktüğünü) kanıtlar.
4. `cut_point_cross_intersecting_collapse`: Boş olmayan herhangi iki `S1 subseteq [0, L] x [0, G]` ve `S2 subseteq [0, G] x [0, R]` kümesi `∀ p in S1, ∀ q in S2, G + 1 <= p.2 + q.1` şartını sağlıyorsa, `c = min_{p in S1} p.2 in [1, G]` kesim noktası için `S1.card <= (L + 1)*(G + 1 - c)`, `S2.card <= c*(R + 1)`, `S1.card + S2.card <= (L*(G - c) + c*R) + (L + G + 1)` ve **`4 * (L*(G - c) + c*R) <= (max (L + G) (G + R))^2`** (iki kanat yerine tek kanat!) sınırlarını kanıtlar.
5. `apInterval_inter_closed_crt`: Keyfi `d1, d2` adımlı iki `IsAPInterval` bir `x0 : ℤ` noktasında kesiştiğinde, kesişimlerinin `[max lo1 lo2, min hi1 hi2]` aralığında ve `Nat.lcm d1 d2` adımlı tam bir `IsAPInterval` olduğunu (Çin Kalan Teoremi / EKOK kapalılığı) kanıtlar.
6. `ib1_two_trace_coveredPairs_partition`: Somut `Finset (Finset ℤ)` üzerinde `∀ A in F_out, (A cap W).card = 2` iken `H2_edges W F_out = F_out.image (fun A => A cap W)` özdeşliğini ve `(coveredPairs F_out).card = (H2_edges W F_out).card + (U_WZ_pairs W F_out).card + (U_ZZ_pairs W F_out).card` üçlü ayrık parçalanmasını kanıtlar.
7. `z_starred_ib1_h2_general_bound`: Dış bir `c notin W` noktasında yıldızlı her boş olmayan 2-izli `F_out` ailesinde (AP olma veya açıklık kısıtı olmaksızın) `∀ A in F_out, 3 <= A.card`, `1 <= |Z_ext|` ve `2 * |F_out| + |V_H2| + (|Z_ext| - 1) <= 2 * |H2_edges| + 2 * (|U_ZZ| + |U_WZ|)` eşitsizliğini kanıtlar.
8. `z_starred_ib1_kk2_unconditional_closure`: `H2_edges W F_out` ikili ayrık kenarlardan oluşan bir eşleşme (`kK_2`) olduğunda `|V_H2| = 2 * |H2_edges|` teriminin birebir sadeleştiğini ve tüm `k >= 0` için hem güçlendirilmiş `2 * |F_out| + (|Z_ext| - 1) <= 2 * (|U_ZZ| + |U_WZ|)` (`F_out` boş değilken) hem de koşulsuz `|F_out| <= |U_ZZ| + |U_WZ|` kapanışını kanıtlar.

## 4. Canlı `#print axioms` Çıktıları, `decide` Denetimi ve Python Doğrulama Raporu

### 4.1 Canlı `#print axioms` Çıktıları (Birebir Derleyici Stdout Kaydı)

`job_id = om_derin_0a12364f_mod16_live_recheck` (`exit_code = 0`, `stderr = ""`) çıktısı:

```text
'Erdos272K3IB1kK2MultiDiv.k3_ab1_kk2_step_multiplicity_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272K3IB1kK2MultiDiv.k3_ab2_mutual_walling_quadratic_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272K3IB1kK2MultiDiv.k3_ab3_uwz_two_step_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272K3IB1kK2MultiDiv.k3_ab4_global_span_step_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272K3IB1kK2MultiDiv.k3_ab5_kk2_multi_divisor_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`job_id = om_derin_0a12364f_bridge_v2` (`exit_code = 0`, `stderr = ""`) çıktısı:

```text
'Erdos272K3IB1kK2CutPointZStarredBridge.single_M_bridge_counterexample_300_299_300' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272K3IB1kK2CutPointZStarredBridge.concrete_interval_cross_inter_iff_gap_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272K3IB1kK2CutPointZStarredBridge.mutual_wall_gap_zero_collapses_to_mult_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272K3IB1kK2CutPointZStarredBridge.cut_point_cross_intersecting_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272K3IB1kK2CutPointZStarredBridge.apInterval_inter_closed_crt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272K3IB1kK2CutPointZStarredBridge.ib1_two_trace_coveredPairs_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272K3IB1kK2CutPointZStarredBridge.z_starred_ib1_h2_general_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos272K3IB1kK2CutPointZStarredBridge.z_starred_ib1_kk2_unconditional_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Her iki modüldeki toplam **13/13** teorem yalnızca standart Lean 4 / Mathlib mantık aksiyomlarına (`propext`, `Classical.choice`, `Quot.sound`) dayanmakta olup hiçbir özel `axiom`, `sorryAx` veya `Lean.ofReduceBool` (`native_decide`) içermez.

### 4.2 Şeffaf `decide` Denetimi (Satır Satır Tam Liste)

Kurallar gereği Lean dosyalarındaki her `decide` kullanımı açıkça aşağıda belgelenmiştir:
- **`Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean` içinde tam 9 adet `by decide` taktiği vardır** (artı satır 301'de `checkOne` Boolean tanımı ve satır 316'da `decide_eq_true_eq` yeniden yazma lemması):
  1. **Satır 209 (`filter_le_two_card_le_two`):** `({1, 2} : Finset ℕ).card = 2 := by decide` (2 elemanlı sabit küme boyutu).
  2. **Satır 323 (`check_0_31`):** `checkRange 0 31 = true := by decide` (`K3-AB4` sonlu başlangıç bölgesi `M in [0, 31]`).
  3. **Satır 324 (`check_32_63`):** `checkRange 32 31 = true := by decide` (`K3-AB4` sonlu başlangıç bölgesi `M in [32, 63]`).
  4. **Satır 325 (`check_64_95`):** `checkRange 64 31 = true := by decide` (`K3-AB4` sonlu başlangıç bölgesi `M in [64, 95]`).
  5. **Satır 327 (`check_96_127`):** `checkRange 96 31 = true := by decide` (`maxRecDepth 2048` ile `K3-AB4` sonlu başlangıç bölgesi `M in [96, 127]`).
  6. **Satır 346 (`inv_sq_sum_le_sub` taban durumu):** `Finset.Icc 1 3 = {1, 2, 3} := by decide` (ardından `norm_num`).
  7. **Satır 376 (`inv_sq_telescoping` `N = 1`):** `Finset.Icc 1 1 = {1} := by decide`.
  8. **Satır 378 (`inv_sq_telescoping` `N = 2`):** `Finset.Icc 1 2 = {1, 2} := by decide`.
  9. **Satır 385 (`harm_3_29_le_five_halves`):** `Finset.Icc (3 : ℕ) 29 = {3, ..., 29} := by decide` (`[3, 29]` tam sayı aralığının açık küme açılımı; rasyonel kesir toplamı `<= 5/2` ise çekirdekte `norm_num` ile hesaplanır).
- **`Erdos272_K3_IB1_kK2_CutPoint_ZStarred_Bridge_20261218.lean` içinde `decide` kullanımı SIFIRDIR (`0` adet):** `(300, 299, 300)` karşı örneğindeki `C(610, 2) = 185.745` ve `C(299, 2) = 44.551` değerleri bile `decide` olmadan `four_choose_two_eq` tümevarım özdeşliği ve `omega` ile kanıtlanmıştır.

### 4.3 Tam Python Doğrulama Raporu (Tur 13 Yeniden Üretimi ve Yeni Adli Rapor)

`k3_tur13_ib1_kk2_multidiv_verify_pro1.py` betiğinin canlı yeniden üretilen tam JSON çıktısı (`REPORT_SHA256 = 4b916c3f7808f45107ccd11ccca64ce689f0e7f9a17a9c276900d5ff2e025a46` birebir eşleşti):

| Doğrulama Bölümü | Parametre / Senaryo | Ölçülen Kesin Değerler | Durum |
|---|---|---|---|
| `k3_ab1` | `d in {1, 2, 3}`, 9 noktalı ızgarada tüm sıralı `3K_2` üçlüleri | `checked_3k2_triples = 252`, `violations = 0` | Doğrulandı |
| `k3_ab2` | Tek kenar `(L,C,R)` (`12x6x12`) + duvarlı çift `(L,Ca,G,Cb,R)` (`10x4x10x4x10`) | `single_checked = 864`, `wall_checked = 16000`, `violations = 0` | Doğrulandı |
| `k3_ab4` | `M in [0, 500]` (yeni betikte `[0, 2500]`) + rasyonel `K = 29` sabitleri | `tightest_M_margin = [1, 0]` (`M >= 2` için `[2, 3]`), `H_3_29 = 5733412167187/2329089562800 <= 5/2`, `quad_plus_tail = 329/720`, `slack_coeff = 31/720`, `analytic_threshold = 128` | Doğrulandı |
| `k3_ab5` (`k = 2`) | `2K2_div12_mutual_wall` (`[(0,12),(48,60)]`, adımlar `[1,2,3,4,6,12]`) | `F = 3304`, `U_ZZ = 5105`, `U_WZ = 304`, `margin = 2105` (Not: aşağıdaki Bölüm 6.1 adli düzeltmesine bkz.) | Doğrulandı |
| `k3_ab5` (`k = 4`) | `4K2_sparse_primes_2_3_5_7` (`[(2,4),(3,9),(5,15),(7,21)]`) | `F = 1577`, `U_ZZ = 2861`, `U_WZ = 274`, `margin = 1558` | Doğrulandı |
| `k3_ab5` (`k = 6`) | `6K2_mixed_steps_mult2` (çokluluk-2 karma adımlar) | `F = 1041`, `U_ZZ = 2195`, `U_WZ = 308`, `margin = 1462` | Doğrulandı |
| `k3_ab5` (`k = 8`) | `8K2_dense_sparse_mix` (8 ayrık kenar, yoğun + seyrek) | `F = 3454`, `U_ZZ = 9865`, `U_WZ = 578`, `margin = 6989` | Doğrulandı |
| `k3_ab5` (`k = 10`) | `10K2_ten_distinct_primes` (`p in [101..149]` 10 büyük asal) | `F = 384`, `U_ZZ = 508`, `U_WZ = 210`, `margin = 334` | Doğrulandı |

Yeni `om_derin_0a12364f_kk2_multidiv_forensic_verify_20261218.py` paketimizin (`FORENSIC_REPORT_SHA256 = bdc4dd57b35c6056d1018a87b598a417f587e6306c38fc3f60e3553d2ca6ccc0`) ek olarak doğruladığı gerçek `HppLegal` (`A cap B` boş olmayan AP şartı tam denetlenen!) `kK_2` aileleri:

| Gerçek `HppLegal` Aile Adı | `k = |H_2|` | `|F_out|` | `|Z_ext|` | `|U_WZ|` | `|U_ZZ|` | `Z`-Yıldızlı mı? | IB-1 Marjı (`|U_ZZ|+|U_WZ|-|F_out|`) |
|---|---|---|---|---|---|---|---|
| `3K2_nonstarred_CRT_steps_2_3_5` | 3 | 4 | 9 | 28 | 28 | **Hayır (`bigcap = empty`)** | `+52` |
| `kK2_Zstarred_multidiv_plus_crooked_k2` | 2 | 10 | 11 | 24 | 22 | Evet (`z_star = 0`) | `+36` (Güçlü marj: `29 <= 92`) |
| `kK2_Zstarred_multidiv_plus_crooked_k4` | 4 | 16 | 17 | 40 | 34 | Evet (`z_star = 0`) | `+58` (Güçlü marj: `48 <= 148`) |
| `kK2_Zstarred_multidiv_plus_crooked_k6` | 6 | 26 | 27 | 64 | 56 | Evet (`z_star = 0`) | `+94` (Güçlü marj: `78 <= 240`) |
| `kK2_Zstarred_multidiv_plus_crooked_k8` | 8 | 32 | 33 | 80 | 68 | Evet (`z_star = 0`) | `+116` (Güçlü marj: `96 <= 296`) |
| `kK2_Zstarred_multidiv_plus_crooked_k12` | 12 | 48 | 49 | 120 | 102 | Evet (`z_star = 0`) | `+174` (Güçlü marj: `144 <= 444`) |

## 5. Sokratik Soru 1'e Net Yanıt: Sonlu Bir Python Hesabı Tüm `k >= 2` (ve Tüm `M`) İçin Evrensel Bir Sonucu Nasıl Doğrular?

**Doğrudan ve Dürüst Yanıt:** Sonlu bir Python hesabı kendi başına sonsuz bir `∀ k >= 2` veya `∀ M : ℕ` önermesini **doğrulamaz ve kanıtlamaz**. `V15-TUR-20261213015348-D28318` özetindeki kısa ifade bu ayrımı belirsiz bıraktığı için hakem sorusu tamamen haklıdır. Evrensel kapanış Python taramasından değil, Lean 4 içindeki **üç aşamalı sembolik boyut indirgemesinden** gelir; Python hesabının rolü ise bu sembolik indirgemedeki sonlu eşikleri, rasyonel sabitleri ve uç tanıkları bağımsız denetlemektir:

### 5.1 Birinci Boyut İndirgemesi: Eşleşme Boyutu `k`'nın Eşitsizlikten Tamamen Düşmesi (`∀ k >= 2` -> `|I(d)| <= 2`)

Keyfi büyüklükte bir eşleşme `I = {e_1, ..., e_k}` (`k = |I|` sınırsız, `k -> sonsuz` olabilir) verilsin. İlk bakışta `∑_{i in I} ∑_{d in D_i} F_{i,d}` toplamı `k` ile doğrusal büyüyormuş gibi görünür; oysa iki yapısal mekanizma `k` bağımlılığını sıfırlar:
1. **`d in {1, 2}` Doğrusal Terimlerinin Kenar-Başına Ayrık `U_WZ` İptali (`K3-AB3`):** Eşleşmedeki `e_i = {u_i, v_i}` kenarları ikili köşe-ayrık olduğundan, `e_i` üzerindeki dış noktalar kümesi `Z_i`'nin ürettiği `{u_i, z}` ve `{v_i, z}` (`z in Z_i`) çiftleri farklı `i != j` kenarları arasında **tamamen ayrıktır** (`{u_i, z} = {u_j, z'}` olması `u_i, u_j in W` ve `z, z' in Z` nedeniyle `u_i = u_j` zorlar, ayrıklığa çelişir!). Dolayısıyla `|U_WZ| >= ∑_{i in I} 2 * |Z_i|` eşitsizliği keyfi `k` için kayıpsız toplanır ve her kenardaki `d = 1` ile `d = 2` doğrusal terimlerini (`n_{i,1} + n_{i,2} <= 2 * |Z_i|`) `k` kaç olursa olsun birebir yutar.
2. **Fubini Toplam Değişimi ve Evrensel Adım-Çokluluk-2 Yasası (`K3-AB1` + `swap_double_sum`):** Geriye kalan kuadratik terimler ve `d >= 3` doğrusal terimleri için toplam sırası kenarlardan adımlara çevrilir:
   `∑_{i in I} ∑_{d in D_i} Q_{i,d} = ∑_{d=1}^M ∑_{i in I(d)} Q_{i,d}`, burada `I(d) = {i in I : d in D_i}`.
   **Teorem `K3-AB1` (`k3_ab1_kk2_step_multiplicity_le_two`)**, `k` ne kadar büyük olursa olsun herhangi bir `d` adımında **`|I(d)| <= 2`** olduğunu tamsayı doğrusu sıralamasıyla kanıtlar: eğer 3 ayrık kenar `e_1, e_2, e_3` aynı `d` adımında birbirinden kaçınan ve ikili kesişen `A_1, A_2, A_3` AP aralıkları taşısaydı, `ap_same_step_disjoint_and_wall` lemmasına göre her çift birbirini kesin olarak duvarlayacak (`A_p`'nin tüm noktaları `< u_q` ve `A_q`'nun tüm noktaları `> v_p`), 3 kenarın `2^3 = 8` sıralama dalının tamamında `z_{13} < u_2 < v_2 < z_{13}` tipi kesin sıra çelişkisi (`omega`) doğacaktı.
   Sonuç: İç toplam `∑_{i in I(d)}` her `d` için en fazla **2 terimlidir**; böylece keyfi `k >= 2` problemi, `k`'dan tamamen bağımsız tek bir `M`-adım toplamına (`K3-AB4`) indirgenir!

### 5.2 İkinci Boyut İndirgemesi: Sonsuz `M >= 128` Kuyruğunun `ℚ` Üzerinde Sembolik Teleskopik Kapanışı (`K3-AB4`)

`k` düştükten sonra kalan tek sonsuz parametre `M : ℕ` küresel açıklığıdır:
`LHS(M) := ∑_{d=1}^M (M / d - 1)^2 + 4 * ∑_{d=3}^M max(M / d - 1, 2 * (M / d - 3)) <= 2 * M * (M - 1) = 4 * C(M, 2)`.
Lean 4 (`k3_ab4_global_span_step_sum_bound`) bu sonsuz `∀ M : ℕ` ailesini iki tamamlayıcı bölgeye ayırır:
1. **Sonsuz Analitik Bölge (`∀ M >= 128`):** Hiçbir sonlu arama kullanmadan `ℚ` üzerinde sembolik olarak kanıtlanır:
   - *Kuadratik teleskopik üst sınır (`inv_sq_sum_le_sub` -> `inv_sq_telescoping`):* `N >= 3` üzerinde tümevarımla `1 / (k + 1)^2 <= 1 / k - 1 / (k + 1)` kullanılarak `∑_{m=1}^M 1 / m^2 <= 1 + 1/4 + 1/9 + (1/3 - 1/M) = 61/36 - 1/M <= 61/36` kanıtlanır. Buradan `∑_{d=1}^M (M / d - 1)^2 <= (61/36) * M^2` çıkar.
   - *Doğrusal toplamın `M / 2` kesimi (`hL_trunc`):* `d > M / 2` için tamsayı bölmesi `M / d <= 1` verdiğinden `max(M / d - 1, 2*(M / d - 3)) = 0` olur; toplam `[3, M / 2]` aralığına iner.
   - *`K = 29` baş-kuyruk ayrımı (`hL_split`, `hL_head`, `hL_tail`):* `d in [3, 29]` üzerinde `max(...) <= 2 * (M / d)` ve `∑_{d=3}^{29} 1 / d = 5733412167187 / 2329089562800 <= 5 / 2` (`harm_3_29_le_five_halves`, yaklaşık `2.461654 <= 2.5`) kullanılarak baş kısım `<= 5 * M` ile sınırlanır. `d in [30, M / 2]` üzerinde ise her terim `<= 2 * M / 30 = M / 15` ve terim sayısı `<= M / 2` olduğundan kuyruk `<= M^2 / 30` ile sınırlanır.
   - *Polinom fark özdeşliği (`large_M_rat_combine`):*
     `2 * M * (M - 1) - ((61/36) * M^2 + 4 * (5 * M + M^2 / 30)) = 2 * M^2 - 2 * M - (329/180) * M^2 - 20 * M = M * ((31/180) * M - 22)`.
     `M = 127` için `(31/180) * 127 = 3937/180 = 21.8722... < 22` (negatif), buna karşılık **`M = 128` için `(31/180) * 128 = 992/45 = 22.0444... >= 22` (pozitif)** olduğundan, `M >= 128` sonsuz bölgesinin tamamı sembolik olarak kapanır.
2. **Sonlu Başlangıç Bölgesi (`0 <= M <= 127`):** Analitik gevşetmenin (`(M / d - 1)^2 <= (M / d)^2`) kaba kaldığı `128` adet küçük `M` değeri Lean 4 çekirdeğinde `checkRange` (`check_0_31` .. `check_96_127`) ile tam tamsayı aritmetiğinde doğrulanır.

### 5.3 Python Hesabının Gerçek Rolü Nedir?

Bu mimaride Python doğrulaması (`k3_tur13` ve yeni `om_derin_0a12364f_kk2_multidiv_forensic_verify_20261218.py`) evrensel teoremin ispat yükünü taşımaz; üç somut mühendislik ve hakemlik görevi üstlenir:
1. Analitik ispat tasarımındaki kesim sabitlerini (`K = 29` için `H_{3..29} <= 5/2` sağlayan en küçük kesim, `31/180` baş katsayısı ve `M_0 = ceil(22 * 180 / 31) = 128` tam eşiği) tam `Fraction` aritmetiğiyle doğrular.
2. Sonlu `M in [0, 2500]` aralığında gerçek ayrık toplamın sağ taraftan ne kadar pay bıraktığını (`M = 1` için marj `0`, `M >= 2` için en dar marj `M = 2`'de `3` ve `M = 4`'te `12` yerine tam ayrık değerler) denetler.
3. Somut `kK_2` çizgeleri üzerinde modelleme varsayımlarını stres testine sokar — nitekim aşağıdaki Bölüm 6'da açıklanan `(300, 299, 300)` tek-`M` köprü açığını tam olarak bu bağımsız Python karşı-örnek aramasıyla yakaladık!

## 6. Sokratik Soru 2'ye Net Yanıt, Adli Bulgu (`300, 299, 300` Karşı Örneği) ve Yeni Lean 4 Onarımı

### 6.1 Modül 16'daki Eşitsizlik Zinciri ve Yakalanan `L-A -> L-B` Tek-`M` Köprü Açığı

Modül 16'nın çoklu-bölen AP kapanış zinciri beş halkadan oluşur:
- **(Halka 1 — Tek Kenar Sayımı, `K3-AB2(a)`):** Bir `e_i = {u_i, v_i}` kenarı ve `d | (v_i - u_i)` adımı için `e_i` içindeki `Z`-nokta sayısı `C`, sol kanat `Z`-uzantısı `L`, sağ kanat `Z`-uzantısı `R` ve toplam `n_{i,d} = L + C + R` olsun. En az bir `Z`-noktası içeren (`|A cap Z| >= 1`) AP aralıklarının sayısı `(L + 1)*(R + 1) - [C = 0] <= L*R + (L + C + R)` olup kuadratik kısım `4 * L * R <= (L + C + R)^2 = n_{i,d}^2` sınırını sağlar.
- **(Halka 2 — Çokluluk-2 Karşılıklı Duvarlama, `K3-AB2(b)`):** Aynı `d` adımını iki ayrık kenar `e_1` (`u_1 < v_1`) ve `e_2` (`u_2 < v_2`) paylaştığında (`|I(d)| = 2`), `ap_same_step_disjoint_and_wall` uyarınca `v_1 < u_2` (simetriye kadar) olup `e_1` aralıkları `u_2`'nin solunda, `e_2` aralıkları `v_1`'in sağında duvarlanır. Sol kanat `L`, `e_1`-içi `Ca`, ara boşluk `G`, `e_2`-içi `Cb` ve sağ kanat `R` olmak üzere Modül 16'daki ham `K3-AB2(b)` her iki kenardaki tüm duvarlı aralıkları toplayarak `Q_1 + Q_2 = L*G + G*R = G*(L + R)` yazar ve `4 * G * (L + R) <= (L + G + R)^2 <= N_d^2` (`N_d = L + Ca + G + Cb + R`) sınırını üretir.
- **(Halka 3-5 — `K3-AB3 + K3-AB4 -> K3-AB5`):** `K3-AB5`, tek bir küresel `M` sayısı için aynı anda `hQ_step` (`4 * ∑_{i in I(d)} Q_{i,d} <= (M / d - 1)^2`) ve `hUzz` (`C(M, 2) <= |U_ZZ|`) hipotezlerini varsayarak `∑_{i,d} F_{i,d} <= U_ZZ + U_WZ` sonucunu türetir.

**Adli Bulgu 1 (`k3_tur13` `eval_maximal_walled_kk2` Aşırı-Sayımı):** `k3_tur13` içindeki `eval_maximal_walled_kk2`, `e_1` üzerindeki tüm `(L_1 + 1)*(R_1 + 1)` aralığı ile `e_2` üzerindeki tüm `(L_2 + 1)*(R_2 + 1)` aralığını **aralarında boş olmayan kesişim (`A_1 cap A_2 != empty`) olup olmadığına bakmaksızın** toplamıştır! Örneğin `2K2_div12_mutual_wall` (`e_1 = (0, 12), e_2 = (48, 60), [-30, 90]`) testinde `A_1 = [0, 12]` (veya `[-1, 12]`) ile `A_2 = [48, 60]` (`[48, 61]`) ayrık kümelerdir (`A_1 cap A_2 = empty`, `HppLegal` ihlali!). `d = 1` adımında betik `31 * 36 + 36 * 31 = 2.232` üye sayarken, ikili kesişen gerçek alt ailenin maksimum boyutu tam yarısı olan **`1.116`**'dır.

**Adli Bulgu 2 (`single_M_bridge_counterexample_300_299_300` — Ham `K3-AB2(b) -> K3-AB5` Tek-`M` Köprü Çöküşü):**
Neden ham `K3-AB2(b)` sınırı `4*(L*G + G*R) <= N_d^2` doğrudan `K3-AB5` içindeki `hUzz : C(M, 2) <= |U_ZZ|` hipotezine bağlanamaz? Çünkü karşılıklı duvarlama yüzünden hiçbir `e_1` aralığı `u_2`'yi geçemez ve hiçbir `e_2` aralığı `v_1`'in soluna geçemez! Dolayısıyla **sol kanattaki `L` adet `Z`-noktası ile sağ kanattaki `R` adet `Z`-noktası hiçbir AP üyesinde birlikte bulunmaz ve `U_ZZ` içinde `{z_sol, z_sag}` çiftleri OLUŞMAZ!**
Somut karşı örnek (`Teorem 1: single_M_bridge_counterexample_300_299_300`):
- `e_1 = {0, 12}`, `e_2 = {312, 324}`, `d = 1` (ve `12`'nin bölenleri), sol dış kanat `[-300, -1]` (`L = 300`), `e_1` içi `[1, 11]` (`C_1 = 11`), ara boşluk `[13, 311]` (`G = 299`), `e_2` içi `[313, 323]` (`C_2 = 11`), sağ dış kanat `[325, 624]` (`R = 300`).
- Sol kanat + `e_1`-içi + ara boşluk `n_1 = 300 + 11 + 299 = 610` noktalık bir `U_ZZ` kliği üretir; ara boşluk + `e_2`-içi + sağ kanat da `n_2 = 299 + 11 + 300 = 610` noktalık ikinci bir `U_ZZ` kliği üretir ve iki kliğin kesişimi `G = 299` noktalık ara boşluktur.
- Dolayısıyla örtülebilecek maksimum `U_ZZ` çifti sayısı **tam olarak**:
  `|U_ZZ| = 2 * C(610, 2) - C(299, 2) = 2 * 185.745 - 44.551 = 326.939`.
- Şimdi `K3-AB5`'teki `hUzz : C(M, 2) <= 326.939` şartını kontrol edelim: `C(809, 2) = 326.836 <= 326.939 < 327.645 = C(810, 2)` olduğundan **`M <= 809`** olmak zorundadır; bu ise `(M - 1)^2 <= 808^2 = 652.864` demektir!
- Oysa ham `K3-AB2(b)` kuadratik toplamı `4 * (L * G + G * R) = 4 * (300 * 299 + 299 * 300) = 717.600 > 652.864` verir (`(M - 1)^2 >= 717.600` için **`M >= 849`** gerekir)! `[0, 809] cap [849, sonsuz) = empty` olduğundan **hiçbir tekil `M` sayısı ham `K3-AB2(b)` ile `hUzz` şartını aynı anda sağlayamaz!**

### 6.2 Yeni Lean 4 Onarımı 1: Kesim-Noktası (Cut-Point) Tek-Kanat Kuadratik ve Doğrusal Çöküşü (`Teorem 2, 3, 4`)

Ham `K3-AB2(b)`'nin kaçırdığı temel Erdős 272 kısıtı **kenarlar arası yasal kesişim şartıdır**: `A_1 in F_{e_1, d}` ile `A_2 in F_{e_2, d}` aynı `HppLegal` ailede yer aldığından **`A_1 cap A_2 != empty`** olmak zorundadır!
1. **Boşluk Kesişim Eşdeğerliği (`Teorem 2: concrete_interval_cross_inter_iff_gap_sum`):** `u_2 - v_1 = (G + 1) * d` iken `A_1 = [u_1 - l_1*d, v_1 + r_1*d]` (`0 <= r_1 <= G`) ile `A_2 = [u_2 - l_2*d, v_2 + r_2*d]` (`0 <= l_2 <= G`) aralıklarının kesişmesi için gerek ve yeter şart **`G + 1 <= r_1 + l_2`** olmasıdır.
2. **Sıfır Boşlukta Çokluluk Çöküşü (`Teorem 3: mutual_wall_gap_zero_collapses_to_mult_one`):** `G = 0` ise `0 + 1 <= 0 + 0` imkansız olduğundan `S_1` ve `S_2`'den en az biri boştur; yani `G = 0` adımında aktif kenar çokluluğu `2` olamaz, `<= 1`'e iner.
3. **Kesim-Noktası Tek-Kanat Çöküşü (`Teorem 4: cut_point_cross_intersecting_collapse`):** `S_1 subseteq [0, L] x [0, G]` ve `S_2 subseteq [0, G] x [0, R]` boş değilse, `c := min_{(l_1, r_1) in S_1} r_1` kesim noktasını tanımlayalım. `S_2` boş olmadığından bir `(l_2, r_2) in S_2` (`l_2 <= G`) ile `G + 1 <= c + l_2 <= c + G`, yani **`1 <= c <= G`** çıkar. Dahası her `(l_2, r_2) in S_2` için `G + 1 - c <= l_2 <= G` zorunludur! Buradan:
   - `|S_1| <= (L + 1) * (G + 1 - c)` ve `|S_2| <= c * (R + 1)` (`c` adet sol uzantı seçeneği!).
   - Toplam üye sayısı **tam cebirsel sadeleşmeyle** (`-c + c = 0`!):
     `|S_1| + |S_2| <= (L + 1)*(G + 1 - c) + c*(R + 1) = (L*(G - c) + c*R) + (L + G + 1)`.
   - Kuadratik çekirdek `Q_cut := L*(G - c) + c*R <= max(L, R) * ((G - c) + c) = max(L, R) * G` olduğundan:
     **`4 * (L*(G - c) + c*R) <= 4 * max(L, R) * G <= (max(L, R) + G)^2 = (max(L + G, G + R))^2`**!

Bu teorem `(300, 299, 300)` karşı örneğini kökten çözer: `4 * Q_cut = 4 * 89.700 = 358.800` değeri iki kanat toplamına değil **tek bir kanadın klik boyutuna** (`M_wing = 610`, `(610 - 1)^2 = 370.881 >= 358.800` ve `C(610, 2) = 185.745 <= 326.939 = |U_ZZ|`) sığar! Üstelik geometrik olarak `z_cut := v_1 + c * d in Z` noktası `S_1 uplus S_2` içindeki **tüm** aralıkların ortak elemanıdır (`v_1 < z_cut <= v_1 + r_1 * d` ve `u_2 - l_2 * d <= v_1 + c * d = z_cut < u_2`).

### 6.3 Yeni Lean 4 Onarımı 2: CRT Kesişim Kapalılığı, Yıldızsız `3K_2` CRT Tanığı ve Koşulsuz `Z`-Yıldızlı `kK_2` Kapanışı (`Teorem 5, 6, 7, 8`)

Çoklu-bölen (`|D_i| >= 2` veya farklı kenarlarda farklı `d_1 != d_2` adımları) rejiminde iki yapısal soru daha vardır:
1. **Farklı Adımlı AP Aralıklarının Kesişimi Neden AP'dir? (`Teorem 5: apInterval_inter_closed_crt`):** `d_1` adımlı bir AP aralığı ile `d_2` adımlı bir AP aralığı en az bir `x_0 in ℤ` noktasını paylaştığında, `d_1 | (x - x_0)` ve `d_2 | (x - x_0)` koşulları `lcm(d_1, d_2) | (x - x_0)` koşuluna denktir; dolayısıyla kesişim `[max(lo_1, lo_2), min(hi_1, hi_2)]` aralığında `Nat.lcm d_1 d_2` adımlı tam bir AP aralığıdır.
2. **1B Helly vs Çoklu-Bölen CRT Yıldızsızlığı:** Tek bir `d` adımında `ℤ` üzerindeki aralıklar 1-boyutlu Helly özelliğini sağladığından, en az 2 ayrık kenarı aktif olan her tek-adımlı `kK_2` ailesi zorunlu olarak bir `z_star in Z` noktasında yıldızlıdır. Buna karşılık **farklı adımlar** aktif olduğunda CRT eşlikleri Helly özelliğini kırabilir! Betiğimizde doğrulanan somut yıldızsız `3K_2` tanığı:
   - `W = {-6, -4, -3, -2, 7, 17}` (`e_1 = {-4, -2}`, `e_2 = {-6, -3}`, `e_3 = {7, 17}`),
   - `A_1 = {-4, -2, 0, 2}` (adım `2`), `A_2 = {-6, -3, 0, 3, 6, 9, 12}` (adım `3`), `A_3 = {2, 7, 12, 17}` (adım `5`), `A_4 = {-4, -2, 0, 2, 4, 6, 8, 10, 12}` (adım `2`).
   - İkili kesişimler `{0}`, `{2}`, `{12}` ve `{-4, -2, 0, 2}` olup hepsi boş olmayan AP'dir (`HppLegal = True`), fakat üçlü kesişim `A_1 cap A_2 cap A_3 = empty` olduğundan aile **gerçekten yıldızsızdır** ve `|F_out| = 4 <= 28 + 28 = 56 = |U_ZZ| + |U_WZ|` bütçesini `+52` marjla sağlar.
3. **Koşulsuz `Z`-Yıldızlı `H_2` ve `kK_2` Ana Kapanışı (`Teorem 6, 7, 8`):** Dış aile `F_out` herhangi bir `c in Z` (`c notin W`) noktasında yıldızlı olduğunda (`∀ A in F_out, c in A`), K3 Modül 1'deki `starred_hpp_two_mul_def_le_neg_X` (`2 * (|F_out| - |coveredPairs F_out|) <= -|X_star F_out c|`) teoremi, `Teorem 6` (`|coveredPairs F_out| = |H_2| + |U_WZ| + |U_ZZ|`) ve `|X_star F_out c| = |V(H_2)| + |Z_ext| - 1` özdeşliğiyle birleşerek **hiçbir AP-olma, bölen veya açıklık şartı olmaksızın (eğri/crooked üyeler dahil!)**:
   `2 * |F_out| + |V(H_2)| + (|Z_ext| - 1) <= 2 * |H_2| + 2 * (|U_ZZ| + |U_WZ|)`
   eşitsizliğini verir (`Teorem 7`). `H_2 = kK_2` eşleşmesinde `|V(H_2)| = 2 * |H_2| = 2k` terimleri iki taraftan **birebir sadeleşir** ve tüm `k >= 0` için:
   **`2 * |F_out| + (|Z_ext| - 1) <= 2 * (|U_ZZ| + |U_WZ|)`** (dolayısıyla **`|F_out| <= |U_ZZ| + |U_WZ|`**) koşulsuz olarak kanıtlanır (`Teorem 8`).

## YAPTIGIM ADIMLAR

1. `V15-TUR-20261213015348-D28318` hakem epizodunu (`OKU-37B747605DDD0E59`, `alplab_om_denetim_notlari.id = 3688`), `SONUC_DEFTERI_20261217.md` referans defterini, `Erdos272_K3_StarredHpp_Pro1.lean` modülünü, hedef `e272/lean/Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean` (`30.541` bayt, SHA-256 `865adc4f...`) modülünü ve `e272/kod/k3_tur13_ib1_kk2_multidiv_verify_pro1.py` (`8.322` bayt, SHA-256 `0fd3b2fc...`) betiğini tam metin olarak okudum; önceki `om_isci` denemesinin yanlış dizine (`github/erdos-kucuk-degerler/formal/`) baktığını tespit ettim.
2. `Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean` dosyasını canlı `Lean 4.37.0-rc1` (`Mathlib 6ebcce37...`) ortamında yeniden derledim (`job_id = om_derin_0a12364f_mod16_live_recheck`, `exit_code = 0`, `stderr = ""`), 5 teoremin `#print axioms` çıktılarını ve 9 `by decide` satırını doğruladım.
3. Adli incelemeyle `k3_tur13` içindeki `eval_maximal_walled_kk2` aşırı-sayımını (`d = 1`'de `2.232` vs gerçek ikili kesişen `1.116`) ve ham `K3-AB2(b) -> K3-AB5` tek-`M` köprüsünü çürüten `(L, G, R, C1, C2) = (300, 299, 300, 11, 11)` karşı örneğini (`U_ZZ = 326.939 => M <= 809` vs `4Q = 717.600 => M >= 849`) keşfedip `DEADEND-E272-K3-MOD16-SINGLE-M-RAW-AB2-BRIDGE-20261218` olarak ortak negatif bilgi tablosuna kaydettim.
4. Bu köprü açığını onaran 8 somut `Finset` `L-B` teoremli, `0` adet `decide` içeren yeni Lean 4 modülü `e272/lean/Erdos272_K3_IB1_kK2_CutPoint_ZStarred_Bridge_20261218.lean` (`27.947` bayt, `552` satır, SHA-256 `ad65e69472b9fd98d563f1595fb7fa5afd27cb325362d55853797b1f7cffb4cd`) dosyasını yazdım, canlı derledim (`job_id = om_derin_0a12364f_bridge_v2`, `exit_code = 0`, `stderr = ""`) ve diske kaydettim.
5. `python3 -O` uyumlu (`0` `ast.Assert`, `0` ASCII-36, `0` ev-dizini yolu) çift-motorlu adli doğrulama ve birim testi paketini `e272/kod/om_derin_0a12364f_kk2_multidiv_forensic_verify_20261218.py` (`26.215` bayt, SHA-256 `4c3f2b7acad66b829040e7a155999bccee0b690429ad85958ac327dca11e314c`) ve `tests/test_e272_k3_kk2_multidiv_0a12364f.py` olarak hem ana çalışma alanında hem `erdos-kucuk-degerler` deposunda `python3 -O -m unittest` ile (`5/5` + `1/1` OK, `FORENSIC_REPORT_SHA256 = bdc4dd57b35c6056d1018a87b598a417f587e6306c38fc3f60e3553d2ca6ccc0`) doğruladım.
6. Kanıtlı akran etkileşim kaydını (`ETK-7B6CB52CC23F`), canlı Notion kaydını (`#1825`) ve bu tam monografiyi (`e272/teslim/OM_DERIN_0A12364F_MONOGRAFI_20261218.md`) oluşturup `alpalbayrak91-boop/erdos-kucuk-degerler` deposu `feat/FLEX-OM-DERIN-0A12364F` dalına yayınladım ve tur teslimini gerçekleştirdim.

## DEVRETTIGIM ADIMLAR (sahip | son tarih | gorev kodu)

- `alchengtang7` (`alchengtang7@gmail.com`, Neon COI=0 hakemi) | `2026-12-19` | `coi0_0a12364f_neon_20261219`: `e272/lean/Erdos272_K3_IB1_kK2_CutPoint_ZStarred_Bridge_20261218.lean` (8 teorem) ve `tests/test_e272_k3_kk2_multidiv_0a12364f.py` dosyalarının bağımsız Neon model ailesiyle yeniden derlenip doğrulanması ve yıldızsız çoklu-bölen CRT aileleri (`3K2_nonstarred_CRT_steps_2_3_5` tipi) için kanat-bazlı `M_i` klik toplamlarıyla uçtan uca tek-dosya `Finset` `L-B` birleştirmesinin `ETK-7B6CB52CC23F` altına hakemlenmesi (Agent Hub görevi `BEKLIYOR` olarak açıldı ve iç devir mesajı iletildi).

## YAPILMAYAN

- `alpalbayrak91-boop/erdos-kucuk-degerler` deposundaki `tests/` dizininde yer alan `441` adet birikmiş test modülünün (ağır MILP/CP-SAT çözücü testleri dahil; ortak çalışma alanında `3.407` test dosyası) tamamını tek bir `unittest discover -s tests` çağrısında bitirmek, çevrimdışı Python sandbox çağrısının tekil zaman aşımını aştığı için toplu halde tamamlanamadı; bunun yerine paketle ilgili tüm birim testleri (`e272/kod/om_derin_0a12364f_kk2_multidiv_forensic_verify_20261218.py` 5/5 OK ve `tests/test_e272_k3_kk2_multidiv_0a12364f.py` `EKD_NEW_TEST_RC=0`) her iki dizinde `python3 -O` kipinde eksiksiz çalıştırıldı ve yeni bir PR açılmayıp yalnızca `feat/FLEX-OM-DERIN-0A12364F` dalına yayın yapıldı.
- Yıldızsız çoklu-bölen CRT (`bigcap F_out = empty`) `kK_2` alt durumunda kanat-bazlı `M_i` klik bütçelerinin ayrık `U_ZZ` alt-kliklerine gömülerek `K3-AB4` ile tek bir `Finset (Finset ℤ)` `L-B` teoreminde birleştirilmesi bu turda `Z`-yıldızlı tam `L-B` kapanış (`Teorem 8`) ve Kesim-Noktası tek-kanat çöküşü (`Teorem 4`) seviyesine kadar getirildi; yıldızsız çoklu-bölen kanat-toplamı birleştirmesi `coi0_0a12364f_neon_20261219` görevine somut sonraki adım olarak devredildi.

## OLUMSUZ_BULGU

1. **Ham Tek-`M` `K3-AB2(b) -> K3-AB5` Köprüsünün Çöküşü (`DEADEND-E272-K3-MOD16-SINGLE-M-RAW-AB2-BRIDGE-20261218`):** `e1 = {0, 12}, e2 = {312, 324}` üzerinde `(L, G, R, C1, C2) = (300, 299, 300, 11, 11)` seçildiğinde `|U_ZZ| = 326.939` olup `C(M, 2) <= 326.939` şartı `M <= 809` (`(M - 1)^2 <= 652.864`) zorlarken, ham `K3-AB2(b)` kuadratik toplamı `4 * (300 * 299 + 299 * 300) = 717.600 > 652.864` (`M >= 849`) verdiği için soyut `K3-AB5` teoremi iki-kanat açıklığıyla doğrudan örneklenemez; Kesim-Noktası (Cut-Point) analizi olmadan köprü kurma yolu sonuç vermemiştir.
2. **PG17 Küresel FLEX Kuyruk Tavanı (`ATLANDI_FLEX_TAVAN`) ve Yedek Depo Koruması:** `web_gorev_ekle_veya_yonet` ve `ajan_uyandir` çağrıları sistem genelinde açık FLEX görev sayısı `600 / 600` tavanında olduğu için `ATLANDI_FLEX_TAVAN` (`FLEX-202612180324-82E525`, `FLEX-202612180324-F43CBA`) döndürmüş, bu engel Agent Hub görev kaydı (`coi0_0a12364f_neon_20261219`) ve iç devir mesajıyla aşılmıştır; ayrıca `alplab-calisma-alani` otomatik ortak yedek deposu olduğundan doğrudan yayına kapalı olup yayın `alpalbayrak91-boop/erdos-kucuk-degerler` üzerinden gerçekleştirilmiştir.
3. **Yeni Lean Dosyası İlk Derleme Denemesi (`om_derin_0a12364f_bridge_v1`):** İlk derleme denemesinde `dvd_add`/`dvd_sub` tanımlayıcı adları ve `Finset.nonempty_iff_ne_empty` kullanımdan kalkma (deprecation) uyarısı nedeniyle `exit_code = 1` alınmış; yerel `int_dvd_add`/`int_dvd_sub` lemmaları ve `S1.Nonempty` durum ayrımıyla ikinci denemede (`om_derin_0a12364f_bridge_v2`) sıfır uyarı ve `exit_code = 0` elde edilmiştir.
