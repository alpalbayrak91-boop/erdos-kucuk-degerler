# KOMUTAN-DALGA-20261220-08-alchengtang7 Arastirma Monografisi (KONU-4-ONCU-ARGE-VITRIN)

- **Tarih (UTC):** 2026-12-20
- **Hesap / Model:** `fsporkulubu9@gmail.com` / `Gemini 4 Carbon` (`Karbon`, `WEB_ARGON_TASK`, 10 Alt-Ajanli Dalga)
- **Paket Kodu:** `KOMUTAN-DALGA-20261220-08-alchengtang7`
- **Birincil Is Kimlikleri:** `IS-E272-HPP-M9W7`, `E272-B-LADDER-LEAN-PROOF`, `E272-H1-H2-MIN-KPI-ANALYTIC`, `IS-E643-ARAMA-01`, `COI=0 OEIS Hakem Denetimi (8 Aday)`

## 1. Erdos Problem #272 — G_0 Iki-Rayli Sonsuz Merdiven Izomorfizmi ve H1 Katilik Rejimi

Sifir merkezli 3-terimli aritmetik dizi grafi `G_0` (`Z \ {0}` uzerinde `u != v` komsulugu `u + v = 0` veya `v = 2u` veya `u = 2v`) ikili-tek ayrisim `u = s * q * 2^k` (`s in {-1, +1}`, `q >= 1` tek, `k >= 0`) altinda ikili ayrik sonsuz iki-rayli merdivenlerin `L_q ~= P_inf box K_2` birlesimine ayrilir.

- **Evrensel Induklenmis Eksiklik Teoremi (`multi_ladder_deficit_all`):** Her sonlu `U subseteq Z \ {0}` (`|U| = r >= 2`) icin `2 * e(G_0[U]) + 4 <= 3 * r`, yani `e(G_0[U]) <= floor((3r - 4)/2)`.
- **Kotu-Cift Alt Siniri (`g0_bad_pairs_lower_bound`) ve Keskinlik (`extremalLadder_tight`):** `0 in A` ve `|A| = m >= 3` olan her sonlu kume icin 0 ile 3-AP kurmayan ikili sayisi en az `C(m-1, 2) - floor((3m - 7)/2)` degerindedir (`m = 3..13` icin `[0, 1, 2, 5, 8, 13, 18, 25, 32, 41, 50]`).
- **H1 Katilik Rejimi kosulsuz 4-dalli kacinan gommesi (`phiH1_injective_on_family`, `h1_unconditional_avoider_budget_bound`):** Saf aralik, negatif ozel, sol pozitif ozel (3a / 3b-i / 3b-ii) ve sag pozitif ozel kacinanlari `{*} U C_union U Pi` icine cakismasiz gomen `phiH1` ile `a <= 1 + c_u + |Pi|` kosulsuz kanitlandi; `N = 7..11` uzerinde `3,480` H1 ailesinde `(T-K*)` karsi-ornegi `0` cikti (`g > 0` olan `467` ailede min bosluk `1`, `k_Pi > 0` olan `55` ailede min bosluk `3`, keskin esitlik `(L, b, b') in {(0,0,1), (0,1,0), (1,0,0)}`).

## 2. Erdos Problem #272 — IS-E272-HPP-M9W7 Capraz-Kesisen 2-Graf LB1/LB2 ve CE-4a..4e Karsi-Ornekleri

`(m = 9, w = 7)` uzun-kesisim hucresinde saf tek-disli 2-iz graflari `G_1 subseteq C(U_1, 2)` ve `G_2 subseteq C(U_2, 2)` capraz-kesisen 2-graflardir.

- **Korunmasiz (H2) Curutmesi (`CE-4a..4e`):** `W = {0,1,2,3,4,5,6}, z_1 = -1, z_2 = 7` uzerinde yildizsiz `HppLegal` aileler `min(e_1, e_2) <= 1` veya `u_2 = 3` oldugunda `e_1 + e_2 <= u_1 + u_2 - 2` esitsizligini bozar:
  - `CE-4a` `(5,2,0)`: `e_1 + e_2 = 7 + 1 = 8 > 5`, `def_F = -19`
  - `CE-4b` `(6,5,1)`: `e_1 + e_2 = 9 + 1 = 10 > 9`, `def_F = -19`
  - `CE-4c` `(7,5,1)`: `e_1 + e_2 = 11 + 1 = 12 > 10`, `def_F = -18`
  - `CE-4d` `(7,7,1)`: `e_1 + e_2 = 21 + 0 = 21 > 12`, `def_F = -7`
  - `CE-4e` `(5,3,0)`: Hilton-Milner cifti `{01, 02}` vs `star(0) U {12}`, `e_1 + e_2 = 5 + 2 = 7 > 6`, `def_F = -21`
- **Kosulsuz L-B Teoremleri (`Erdos272M9W7CrossIntersectingLB_20261220.lean`):**
  - `cross_intersecting_2graph_LB1`: `e_1 >= 3, e_2 >= 3, u_1 + u_2 >= 8 => e_1 + e_2 <= u_1 + u_2 - 2`.
  - `cross_intersecting_2graph_LB2`: `e_1 >= 2, e_2 >= 2, u_1 >= 4, u_2 >= 4 => e_1 + e_2 <= u_1 + u_2 - 2` (14 acik `(m=9, w=7)` profilinin tamamini ve `(6,5), (7,5), (6,6), (7,6), (7,7)` yuksek-derece `c = 1` profillerini `m9w7_high_deg_c1_unconditional_e12_deficit` ile kapsar).

## 3. Erdos Problem #643 (t = 3, IS-E643-ARAMA-01) — Genel 0 <= k <= n - 5 Eksik-Kenar Ust Siniri

`F = L_0^* U F'` ayrisiminda `L_0 = K_{n-1} \ E_miss` ve `k = |E_miss|` olmak uzere:

- **Cift-Binisme Eksik-Kenar Enjeksiyonu (`double_overlap_missing_edges_lb`):** `|T_1 cap T_2| = 2` olan her farkli ikili `k >= n - 5` eksik kenar zorlar.
- **Zorunlu Dogrusallik ve Yuklu+Serbest Butce (`forced_linearity_k_le_n_minus_6`, `erdos643_universal_star_link_bound_k_le_n_minus_6`):** Tum `n >= 6` ve `0 <= k <= n - 6` icin `F'` dogrusaldir ve `|F| <= S(n) = C(n-1, 2) + floor((n-1)/3)` kosulsuz saglanir.
- **k = n - 5 Izolasyon Esitsizligi (`kn5_nonlinear_isolation_strict_bound`):** `n >= 7` icin dogrusal-olmayan tek ciftli kalan eslesme tavan degeri `C(n-1, 2) - (n - 5) + 2 + floor((n - 5)/3) < S(n)` olup `0 <= k <= n - 5` bolgesinin tamaminda `|F| <= S(n)` kapanir. C++20 Tabu/SA cozucu `n = 11..15` icin `S(11..15) = [48, 58, 70, 82, 95]` degerlerini sifir asimla dogruladi ve `S(n) + 1` seviyesinde `n mod 3 in {0, 1, 2}` icin minimum cakisma sayisini `1, 3, 2` olarak olctu.

## 4. COI=0 Karbon OEIS Hakem Denetimleri (Erdos #864 ve Erdos #1100)

- **Erdos #864 (`alchengtang7@gmail.com`, `OEIS-74507-1B20FB-1..6`):** Palindromik simetri varsaymadan C++20 bitmask dal-ve-sinir ile `SEQ1` (`k=1..14`, `k=14, N=68` alt siniri `1,872,742` dugum), `SEQ3` (`k=1..11`, `k=11, N=69` alt siniri `1,674,789` dugum), `SEQ5` (`k=1..10`), `SEQ6` (`k=1..10`) kesin optimal; `SEQ2` (`N=26,27`: `147016, 197195`) ve `SEQ4` (`N=21..25`: `17796, 24230, 32738, 44043, 58760`) uzatmalariyla 6/6 dizi OEIS uzerinde `0` eslesme (`ONAY`).
- **Erdos #1100 (`mulayimabi98@gmail.com`, `OEIS-53125-E510EF-1..2`):** `A009997(1..6) = [1, 1, 2, 14, 516, 124187]` odalarinin tamami sifirdan dogrulandi (`g_sf(1..6) = [1, 2, 4, 7, 13, 22]`), karesiz olmayan karsi-ornekler `{12: 3, 60: 5, 420: 9, 6930: 14, 90090: 23}` belgelendi. `OEIS-53125-E510EF-2` (`[2, 6, 30, 210, 14630, 4405245]`) icin `14630` (`47` karesiz 5-asal aday icinde tek) ve `4405245` (`10,648` karesiz 6-asal aday icinde tek) en kucuk karesiz taniklar olarak dogrulandi ve OEIS uzerinde `0` eslesme ile `ONAY` aldi. `OEIS-53125-E510EF-1` (`[1, 2, 4, 7, 13, 22]`) 6 terimli on-ekte 5 OEIS cakismasi (`A001036, A047913, A054150, A085489, A088111`) tasidigindan, `A085489(7) = 37` degerini curuten `k = 7` tanigi `[5, 11, 19, 109, 337, 653, 1049]` (`tau_perp = 38`) ile birlikte `a(7)` eklenmesi icin `DUZELT` verildi.
