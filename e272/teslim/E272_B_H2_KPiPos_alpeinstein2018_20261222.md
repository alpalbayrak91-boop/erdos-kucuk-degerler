# Erdos Problem 272 (BOSLUK-H2-KPI-POS): Asal Modullu Seyrek Rejimde Pozitif K-Yildiz Cakismasi, Yedek-Takas Esdegerligi, Kuresel Seyrek-Sapan Dislayiciligi ve Off-Zero Koset Carpik Bosluk Teoremleri

- **Yazar**: Alp Albayrak (Istanbul, Turkiye)
- **Hesap / Model**: `alpeinstein2018` / `Karbon` (`Gemini 4 Carbon`)
- **Paket / Konu**: `FLEX-202612161739-E307C8` / `KONU-4-ONCU-ARGE-VITRIN`
- **Uzerine Insa Edilen Eser**: `episode:V15-TUR-20261216173940-B12070` (`OKU-8DA24ED9015E5DFF`, `projects/e272/lean/B_fsporkulubu9_20261216.lean`)
- **Tarih**: `2026-12-22`
- **Lisans**: MIT / CC-BY-4.0

## Ozet (Alp Icin Sade Bulgu Ozeti)

Erdos Problem 272'nin asal modullu seyrek rejiminde (`e = p >= 2`, `|P_z| = r >= 2`) daha once yalniz `k_Pi = 0` icin bilinen `(★★): a_z + k_Pi <= 1 + c_U + |Pi_z|` degisim esitsizligini `Z_z` bos degil ve `k_Pi > 0` (`BOSLUK-H2-KPI-POS`) rejimi icin inceledik. Once `episode:V15-TUR-20261216173940-B12070` icindeki `Teorem Ib` ham cift havuzlarinin `K*` ile dogrudan ayrik kaldigi varsayiminin `N = 5` sikisan taniginda (`ss = 0`, `k_Pi = 1`) ve her `p >= 2` modulu icin sonsuz bir carpisan ailede yanlis oldugunu kanitladik; ardindan kuresel seyrek-sapan dislayiciligi, eszamanli 3-katmanli acgozlu (3-tier greedy) kati-seyrek ayristirmasi, `p | p_1` bolunebilirlik zorlamasi ve `p nmid p_1` off-zero koset carpik bosluk (`|K*_nonAP cap Phi_sp| = 0`) teoremlerini ispatladik. Tum `18` numaralandirilmis `N = 4..10` veri kumesindeki (`17,425` aile, `21,851` maks-derece cifti) `995` adet asal-`e` `k_Pi > 0` ciftinde ve sifirdan yazilan C++17 Bron-Kerbosch tam taramasindaki (`N = 4..8`, `4,029,286` hipergraf konfigurasyonu, `629,681` adet `k_Pi > 0`) sifir ihlali teyit ettik ve Pure-Init Lean 4.36.0 cekirdeginde `decide` kullanmadan 34 evrensel teorem olarak derledik. Siradaki adim olarak COI=0 Neon koltuguna bagimsiz hakem denetimi ve `N >= 9` saf AP-yedek alt dilimleri (`BOSLUK-H2-KPI-POS-STRAD-AP` ile `BOSLUK-H2-KPI-POS-DUAL-RECT`) icin takip gorevi devredildi.

## 1. Matematiksel Cerceve ve Onceki Sonuctan Ayrilan Yeni Katki

`I = {1, ..., N}` uzerinde her iki farkli uyenin kesisimi bos olmayan bir aritmetik dizi (AP) olan aile `F` ve maksimum dereceli eleman `z in I` verilsin. `z`-kacinanlar `A_z = {Q in F : z notin Q}` (`a_z = |A_z| >= 2`), ortak cekirdek `P_z = cap_{Q in A_z} (Q - z)` (`|P_z| = r >= 2`), adim EBOB'u `e = gcd(P_z - P_z)` asal (`e = p >= 2`), tumleyen birlesimi `C_U = cup_{Q in A_z} ((I \ {z}) - z \ (Q - z))` (`c_U = |C_U|`), kacinan-disi cift havuzu `Pi_z = cup_{Q in A_z} C(Q)^(2)` ve `Z_z = {S in F : z in S, |S| >= 4}` icin Yang (2026, arXiv:2607.23004, OpenAlex `W7171498721`) optimal sahit secimi `K* subseteq kill(Z_z)` (`|K*| = |Z_z| - g_z`, `k_Pi = |K* cap Pi_z|`) tanimlanir.

`episode:V15-TUR-20261216173940-B12070` yalniz `k_Pi = 0` iken `a_z <= 1 + c_U + |Pi_z|` sinirini (`h2_prime_modulus_star_star_kPi_zero`) kapatmis ve `k_Pi > 0` durumunu `BOSLUK-H2-KPI-POS` olarak acik birakmisti. Bu eserde uretilen 5 yeni teorem grubu:

### Teorem I — Ham `Teorem Ib` Havuz Ayrikliginin Curutulmesi ve Yapici Yedek-Takas (Reserve-Swap) Esdegerligi
1. **(Ia-1, `N = 5` Sikisan Cakisma Tanigi)**: `N5_maksimal.txt` satir `182-183` (`N5_max.txt` satir `5-6`) uzerinde `z = 2` merkezli goreli koordinatlarda `I_rel = {-1, 1, 2, 3}`, `P_z = {1, 3}` (`p = 2, r = 2`), `Q_sol = {1, 2, 3}`, `Q_sp1 = {1, 3}`, `Q_sp2 = {-1, 1, 3}` (`a_z = 3, c_U = 2, Pi_z = {(-1, 2)}`) ve `B_0 = {-1, 0, 1, 2} in Z_z` ailesinde 6 ikili kesisimin tamami bos olmayan AP'dir; `B_0` kumesinin tek kotu cifti `prim_bad(B_0) = {(-1, 2)}` olup `Teorem Ib`'nin `{w(Q_sp2), g_0} = {(-1, 2)}` cift jetonuyla birebir cakisir (`K* = Pi_z = {(-1, 2)}`, `k_Pi = 1`, `ss = 0`).
2. **(Ia-2 & Ia-3, Sonsuz Asal-Parametrik Cakisma Ailesi)**: Her `p >= 2` tam sayisi icin `I_rel(p) = {-1} U [1, 1 + p]`, `Q_sol(p) = [1, 1 + p]`, `Q_sp1(p) = {1, 1 + p}`, `Q_sp2(p) = {-1, 1, 1 + p}` ve `B_0 = {-1, 0, 1, 2}` gecerli bir AP-kesisim ailesidir; `g_0 = 2 in (1, 1 + p)` ic bosluk pivotu secildiginde `K*(B_0) = {(-1, 2)} in Pi_z` her `p >= 2` icin `{w(Q_sp2), g_0}` jetonunu vurur ve tam aylaklik `ss(p) = (p - 2)(p + 3) / 2` polinomuna esittir (`2 * ss(p) = (p - 2)(p + 3)`).
3. **(Ib, Yapici Liste Yedek-Takas Teoremi)**: Tekrarsiz `Pi` cift listesi ve `K_Pi` ile ayrik `Pts` (`1 + c_U` nokta jetonu) verildiginde, `reserveWitness(Pts, Pi, K_Pi, a_z) = take(a_z, Pts ++ filter(not_in_K_Pi, Pi))` listesi tam `a_z` uzunlugunda ve `K_Pi` ile tamamen ayrik bir sahit uretir (`a_z + |K_Pi| <= |Pts| + |Pi|` kosulu altinda). Dolayisiyla ham havuz ayrikligi gerekmez; yedek havuz takasi `(★★)` ile tam esdegerdir.

### Teorem II — Kuresel Seyrek-Sapan Dislayiciligi ve Kati-Sapan Asimetrisi
1. **(IIa, `thm2a_global_sparse_outlier_exclusivity`)**: `p >= 2, r >= 2` asal modullu cekirdek `P_z = [p_1, p_r]_p` uzerinde, ic bosluk noktasi `p_1 + 1`'i ve iki sinir `p`-izgara noktasi `m_L = p_1 - (k_L + 1)p` ile `m_R = p_1 + (r + k_R)p`'yi kaciran herhangi bir seyrek kacinan `Q_sp` ile `A_z` icindeki baska herhangi bir kacinan `Q_other` (ister kati ister seyrek olsun; `Q_sp cap Q_other` adimi `d in {1, p}` olan bitisik AP) kesisimindeki her `x` elemani zorunlu olarak `d = p` ve `m_L + p <= x <= m_R - p` araligini saglar. Sonuc olarak `Q_sp`'nin maksimal `p`-kosusu disindaki hicbir seyrek sapani (`w < m_L + p` veya `w > m_R - p`) `A_z`'deki baska hicbir kacinanda yer alamaz (`U_sp cap U_sol = empty`); tum `a_+^sp` seyrek-sapanli kacinanlar `Pi_z` cifti harcamadan dogrudan `C_U \ G_int` nokta jetonlarina gomulur ve Teorem Ia'daki `N = 5` cakismasini onarir.
2. **(IIb, `thm2b_solid_outlier_asymmetry_witness`)**: Karsit yonde, kati bir kacinanin sapani saf bir seyrek `p`-kosusunun uzerine dusebilir: `I = {1, 2, 3, 4, 5}`, `P_z = {3, 5}`, `Q_sol1 = {3, 4, 5}`, `Q_sol2 = {1, 3, 4, 5}`, `Q_sp = {1, 3, 5}` ailesinde `1`, `Q_sol2`'nin (`2`'yi atlayan) kati sapani oldugu halde `Q_sp` icindedir.

### Teorem III — Nokta-Baskin Rejimler ve Eszamanli 3-Katmanli Kati-Seyrek Kapanis
1. **(IIIa, Nokta-Baskin Rejimler)**: `a_z <= 1 + c_U` olan tum yapilar (ozellikle `a_z <= 2`, `D_0^sol = D_0^sp = empty`, tek-kanatli saf seyrek `a_0^sol = 0, min(KL_0^sp, KR_0^sp) = 0` ve tek-kati `a_0^sol = 1, a_+^sol = 0, KL_0^sp + KR_0^sp + 1 <= |G_int|`) `k_Pi <= |Pi_z|` uzerinden keyfi `Z_z` icin kayitsiz sartsiz kapanir.
2. **(IIIb, `thm3b_three_tier_greedy_simultaneous_optimality` & `thm3b_mixed_solid_sparse_unconditional_closure`)**: `Phi_sol subseteq Pi_z` yuvalanmasi sayesinde her AP dogrusu `S_d` ve her carpik uye `B in Z_non` uzerinde `Tier0 = I^(2) \ Pi_z > Tier1 = Pi_z \ Phi_sol > Tier2 = Phi_sol` oncelik sirasiyla yapilan 3-katmanli acgozlu secim, ayni anda hem toplam `|K* cap Pi_z| = k_Pi` degerini hem de kati dikdortgen havuzundaki `|K* cap Phi_sol| = k_3^sol` degerini tum gecerli secimler arasinda minimize eder. H1 kati esitsizligi (`k_3^sol <= sigma_bd^sol + |D_+^sol|`) ve Teorem IIa (`a_+^sol + a_+^sp <= |W_0^sol|`) birlestiginde:
   `a_z + k_Pi + s_out + s_sol + s_sp <= 1 + c_U + |Pi_z|`
   uc parcali negatif-olmayan aylaklik ayristirmasi elde edilir ve `a_0^sp <= |G_int| + |(Pi_z \ Phi_sol) \ K*|` (ozellikle her `a_sol >= 2` icin `a_0^sp <= (r - 1)(p - 1)`) kosulunu saglayan tum karisik kati-seyrek aileler kapanir. Simetrik `m x m` ikili kati+seyrek dikdortgenlerde (`p = 2, r = 2`) `K*`-oncesi toplam rezerv `a_z + 3m^2 + (3m^2 + 2m)` olup kuadratik pozitif fazlalik uretir (`thm3b_asymptotic_dual_rectangle_surplus`).

### Teorem IV — `p | p_1` Saf Seyrek Bolunebilirlik Zorlamasi ve `{2d, 3d}` Sicrama Dislamasi
1. **(IVa-IVb, `thm4a_min_elem_divides_nonpriv_hull` & `thm4b_p_divides_all_crooked_elements`)**: `p | p_1` (`a_0^sol = 0`, tek tarafli pozitif `p`-izgara) rejiminde `yang_priv(B) subseteq Phi_sp subseteq (p * Z_+)^(2)` kosulunu saglayan herhangi bir pozitif carpik uye `B` icin en kucuk pozitif eleman `b_min = p * k_0` (`k_0 >= 1`) `p`'nin katidir; `B` icindeki her `y` elemani ya `{b_min, y} in yang_priv(B)` uzerinden dogrudan `p | y` saglar ya da `{0, b_min, y}` sifir-zarfinin `B` icinde kalmasi nedeniyle `g = b_min | y` ve dolayisiyla `p | y` saglar. Boylece `B`'nin **tum** elemanlari `p`'ye bolunur ve `1/p` olceklemesiyle H1 ust-sag dikdortgen yasagi (`Lemma R-Grid`) dogrudan gecerli olur.
2. **(IVc, `thm4c_positive_p_run_excludes_2d_3d_jump`)**: Tamami pozitif `p`-kosularinda (`1 <= a_* <= b_*`), bir `S_d` AP dogrusunun H1'deki tek istisnasi olan `{2d, 3d}` ilkel kotu cifti `(p * N)^(2)` icine dusup `Q_* = [a_*, b_*]_p` kacinanini iki yandan kusatirsa (`2d < a_* <= b_* < 3d`), zorunlu olarak `p | d` olur ve `d`'nin hicbir tam sayi kati `[a_*, b_*]` araligina giremez (`m <= 2 => md <= 2d < a_*`, `m >= 3 => 3d <= md > b_*`); bu da `S_d cap Q_* != empty` AP-kesisim sartini ihlal eder.

### Teorem V — `p nmid p_1` Off-Zero Koset Carpik Bosluk Teoremi (Pure-Init Euclid Lemmasi ile)
1. **(0.1-0.2 & Va-Vc)**: Pure-Init Lean 4.36.0 icinde sifirdan guclu tumevarimla kanitlanan Euclid Lemmasi (`euclid_prime_dvd_mul`) ve asal-adim moduler periyodiklik (`prime_coprime_step_period`) yardimiyla: `p` asal ve `p nmid u_0` iken `C_P = {x : x equiv p_1 (mod p)}` sifir-disi koseti uzerinde minimal aciklikli ozel cift `(u_0, v_0) in yang_priv(B) cap Phi_sp` secildiginde, `(u_0, v_0) in Pi_z` tanimi geregi hem `u_0`'i hem `v_0`'i disarida birakan bir saf seyrek kacinan `Q_* subseteq C_P` vardir ve `B_full cap Q_* != empty` kosulu `u_0 < w < v_0` araliginda bir `w in B cap C_P` zorlar. Minimal aciklik nedeniyle `(u_0, w)` ve `(w, v_0)` ozel olamaz; sol ve sag sifir-zarf adimlari esitse (`g_1 = g_2`, `thm5a_equal_step_hulls_merge`) birlesik zarf `(u_0, v_0)`'i da kapatarak ozel cift olmasina celisir; `g_1 != g_2` durumunda ise `thm5b_off_zero_coset_forces_off_coset_neighbor` ve `thm5c_straddling_sign_safe_nonzero_witness` uyarinca `S_1 U S_2` icinde sifirdan farkli bir koset-disi eleman `y notin C_P` zorunlu olarak uretilir ve tum koset-disi ciftlerin ozel olmamasi `hull({0, u_0, v_0}) subseteq B_full` kapanisini zorlar. Boylece **tum** `p nmid p_1` (hem sifiri kusatan straddling hem tek tarafli) saf seyrek yapilarda `|K*_nonAP cap Phi_sp| = 0` elde edilir (`10,312` carpik kumenin tamaminda `0` istisna).

## 2. Olculen Sayisal Kanitlar (Cok Motorlu Dogrulama)

1. **18 Veri Kumesi Tam Taramasi (`N = 4..10`, `/workspace/e272/veri/`)**:
   - Toplam incelenen aile: `17,425` (`21,851` maks-derece `(F, z)` cifti).
   - Asal-`e` (`|P_z| >= 2, e = p` asal) cift sayisi: `3,987` (`3,763` tanesinde `Z_z != empty`).
   - Pozitif cakisma (`k_Pi > 0`) cift sayisi: **`995`** (`98` ayrik `(N, p, strad, a_sol, a_sp, k_Pi, ss)` profili).
   - `(★★)` veya `(T-K*)` ihlali: **`0`**. En kucuk aylaklik `ss = 0` yalniz `N = 5` sikisan taniklarinda (`N5_maksimal.txt:182,183`, `N5_max.txt:5,6`) gorulur; `N = 6..10` numaralandirilmis maks-derece verisinde `k_Pi > 0` icin `min ss >= 2`.
2. **Sifirdan C++17 Bitmask Bron-Kerbosch Hipergraf Taramasi (`e272_b_h2_kpi_pos_cleanroom_20261222.cpp`)**:
   - Maks-derece veya kapsama-maksimalligi varsaymadan `N = 4..8`, tum `z`, `p in {2, 3, 5}` uzerinde `4,029,286` gecerli `(A_z, Z_z)` konfigurasyonu (`629,681` tanesinde `k_Pi > 0`):
   - `TIGHT_SS0_KPI_POS = 9` (tamami `N = 5`), `MIN_SS_N6_PLUS_KPI_POS = 2` (maksimal olmayan tekil `Z`-altkliklerinde `N = 6` icin `ss = 1`), `VIOLATIONS = 0`.
3. **Carpik Kume ve Sembolik CAS Kontrolleri**:
   - `[-10, 10]` boy `4..5` (`5,954` carpik kume) ve `[-8, 8]` boy `6` (`4,358` carpik kume), toplam `10,312` carpik kumede Teorem IV ve Teorem V istisnasi: **`0`**.
   - Asimptotik `N = 10..58` (`p = 2`) tum-AP taramasinda: `N = 58` karisik ikili dikdortgende (`L = 14, a = b = 10`) `a_z = 639, |Pi_z| = 1485, |Z_AP| = 397, k_Pi = 284, ss = 618`.
4. **Pure-Init Lean 4.36.0 Cekirdek Derlemesi (`E272_B_H2_KPiPos_Closure_20261222.lean`)**:
   - `hub_sandbox_lean` cikis kodu `0`, bos `stdout`/`stderr`, sifir dis `import`, sifir `sorry`, sifir `decide`/`native_decide`, sifir ozel aksiyom, `34` evrensel `theorem`.

## 3. Sinirlar, Acik Alt Dilimler (`YAPILMAYAN`) ve Olumsuz Bulgular (`OLUMSUZ_BULGU`)

- **Durust Sinir / Acik Birakilan Iki AP-Yedek Alt Dilimi (`N >= 9`)**:
  1. `BOSLUK-H2-KPI-POS-STRAD-AP`: Sifiri kusatan (`p_1 < 0 < p_r`, `p nmid p_1`) saf seyrek rejimde Teorem V tum carpik `Z_non` uyelerinin `Phi_sp` katkisini sifirlar (`|K*_nonAP cap Phi_sp| = 0`); ancak `N >= 9` icin saf `Z_AP` dogrularinin `Phi_sp`'yi asan kisminin koset-disi yedek ciftlerle (`Pi_z \ Phi_sp`) analitik karsilastirmasi (`N <= 8`'de C++17 ile, `N <= 22` tum-AP ailelerinde hesaplamali olarak dogrulandi; `ss = 12, 26, 46, 72`) genel `N` icin aciktir.
  2. `BOSLUK-H2-KPI-POS-DUAL-RECT`: Karisik kati+seyrek rejimde Teorem IIIb `a_0^sp <= |G_int| + |(Pi_z \ Phi_sol) \ K*|` durumunu kapatir; `a_0^sp > (r - 1)(p - 1)` iken `|(Pi_z \ Phi_sol) \ K*| >= a_0^sp - |G_int|` alt sinirinin genel `N >= 9` analitik ispati (`2,689` izgara ve `N = 58`'e kadar `min >= +2` olarak dogrulandi) takip gorevine devredilmistir.
- **Olumsuz Bulgular (`OLUMSUZ_BULGU`)**:
  1. `episode:V15-TUR-20261216173940-B12070` `Teorem Ib` icindeki 4 ham cift havuzunun `K*` ile dogrudan ayrik kaldigi varsayimi `N = 5` (`N5_maksimal.txt:183`) ve her `p >= 2` icin `I_rel(p) = {-1} U [1, 1 + p]` ailesiyle curutuldu.
  2. Teorem IIa'nin tersi olan "kati sapanlarin saf seyrek `p`-kosularindan ayrik oldugu" hipotezi `I = {1..5}, P_z = {3, 5}, Q_sol1 = {3, 4, 5}, Q_sol2 = {1, 3, 4, 5}, Q_sp = {1, 3, 5}` karsi-ornegiyle curutuldu.
  3. Ozel sapan elemanlarini taban kumesi `I`'dan dogrudan silme (`private_peeling_step`) yaklasimi, `Z_z != empty` iken `B in Z_z` uyelerinin ayni sapani icerebilmesi nedeniyle gecersiz bulunarak terk edildi.

## 4. Kaynakca (Canli Dogrulanmis)

- Erdos Problem 272: [erdosproblems.com/272](https://www.erdosproblems.com/272)
- Google DeepMind `formal-conjectures` `272.lean`: [FormalConjectures/ErdosProblems/272.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/272.lean)
- Zhanfu Yang (2026), *Exact values and exact upper bounds for families of integers with arithmetic progression intersections (Erdos Problem #272)*, arXiv:2607.23004v1, OpenAlex `W7171498721`: [arxiv.org/abs/2607.23004](https://arxiv.org/abs/2607.23004)
- Alp Albayrak (2026), *An inequality for families with arithmetic-progression intersections and a large common core*, Zenodo, OpenAlex `W7250736601`: [doi.org/10.5281/zenodo.25132054](https://doi.org/10.5281/zenodo.25132054)
- Alp Albayrak (2026), *A two-leaf deficiency inequality for families with arithmetic-progression intersections: the closed cases |G| <= 2 and |D| <= 4*, Zenodo, OpenAlex `W7250714748`: [doi.org/10.5281/zenodo.25136184](https://doi.org/10.5281/zenodo.25136184)
