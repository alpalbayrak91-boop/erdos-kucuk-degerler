# Erdos Problem #272 — STRAT-549A7564FE: c=6 (3+3) Analitik Kapanis, CROSS-ORBIT (Lemma 5b-ii) Saf Cebirsel Lean 4.36.0 Lemmasi ve N=33 Global MILP Kaniti

- **Paket / Konu / Hesap:** `STRAT-549A7564FE` | `KONU-4-ONCU-ARGE-VITRIN` | `veira8897`
- **Tarih (UTC):** `2026-12-03` | **Maliyet:** `0.0000 USD` (izole sandbox VM; `alp-bulut` CPU kullanilmadi)
- **Uretilen Dosyalar (`alpalbayrak91-boop/erdos-kucuk-degerler`, dal `feat/STRAT-549A7564FE`):**
  - `formal/Erdos272CrossOrbitLemma5biiAndC6.lean` (saf cebirsel Lean 4.36.0 Init cekirdegi, `exit_code=0`, yalniz standart `[propext, Classical.choice, Quot.sound]` aksiyomlari)
  - `data/erdos272_strat549_n33_global_milp_cert.json` (N=33 tum 20,991 aday / 17,053 `confs>=5` kayipsiz `|U_strict|<=4` dal-kesme global MILP sertifikasi)
  - `tests/test_erdos272_strat549_cross_orbit_and_c6.py` (4/4 bagimsiz birim testi)

## 1. Genel `c >= 5, R != empty` Durumu ve `c = 6 (3+3)` Analitik Kapanisi (Lemma 7)
Onceki `STRAT-511D1F951A` tesliminde `c = 5` iki tek-kisimli `C = {-6, -4, 2, 6, 8}` (`N = 25, |G| = 298 = C(25,2) - 2`) karsi-ornegi ile genel `c = 5` siniri curutulmus, `Delta >= 3`, `Delta = 1 (c >= 5)`, tek tek-kisimli `Delta = 2 (c >= 5)` ve iki tek-kisimli `max(c_1, c_2) >= 4` alt-durumlari kapatilmisti. Acik kalan tek ozel durum olan **`c = 6 (3+3)`** bu turda evrensel olarak kapatilmistir:

- **Kurulum:** `C = C_1 U C_2`, `C_1 = {d_1, -2d_1, 4d_1}`, `C_2 = {s_2 d_2, -2s_2 d_2, 4s_2 d_2}`, `gcd(d_1, d_2) = 1`, `1 <= d_1 < d_2`, `d_2 >= 3`, `odd_part(d_1) != odd_part(d_2)`, `s_2 in {+1, -1}`.
- **Lemma 7a (`d_1` tek):** `p = {d_1, 4 s_2 d_2}` icin `gcd(d_1, 4d_2) = 1`.
  - `s_2 = +1`: `4d_2 - 2, 4d_2 - 1 in Q`, `{1, 2}` icinden en az biri `Q`'da, ancak `4d_1 in C` ic deliktir -> `p not in P_1` (`c6_33_odd_d1_not_in_Pd`).
  - `s_2 = -1`: `-4d_2 + 1, -4d_2 + 2, -1 in Q`, ancak `-2d_1 in C` ic deliktir -> `p not in P_1`.
- **Lemma 7b (`d_1` cift, `d_2` tek):** `p = {4d_1, s_2 d_2}` icin `gcd(4d_1, d_2) = 1`.
  - `s_2 = +1`: `1 in Q`, `d_1 in C` ic delik ve `[4d_1-3, 4d_1-1]` (veya `[d_2-2, d_2-1]`) icinde ardisik iki `Q` noktasi vardir -> `p not in P_1` (`c6_33_even_d1_not_in_Pd`).
  - `s_2 = -1`: `-1 in Q`, `0 not in Q` ic delik ve `[4d_1-4, 4d_1-1]` icinde ardisik iki `Q` noktasi vardir -> `p not in P_1`.
- **Lemma 7c (Sporadik `(d_1, d_2, s_2) = (2, 3, +1)`, `C = {-6, -4, 2, 3, 8, 12}`):** Lemma 2 kapanisi altinda `{8, 3}` kurtarilabilir olsa da `p = {-4, 3}` hem `P_1` disindadir (`-3, -2, 1 in Q`, `0 not in Q`; `c6_33_sporadic_2_3_blocked_pair`) hem de hicbir `x in Q` ile kurtarilamaz.

## 2. CROSS-ORBIT (Lemma 5b-ii) Saf Cebirsel Lean 4.36.0 Lemmasi
`formal/Erdos272CrossOrbitLemma5biiAndC6.lean` icinde **tum `d_1 > 0`, `c_1 >= 4`, tek `m_1 != m_2` ve keyfi `C_2 subseteq InOddOrbit m_2`** icin su teoremler saf cebirsel olarak (sifir `sorry`, sifir `decide`, sifir `native_decide`) kanitlanmistir:
1. `two_pow_mul_odd_unique` ve `inOddOrbit_disjoint`: Farkli tek-kisim yorungeleri ayriktir.
2. `cross_orbit_step6_not_in_Pd`: `p_1 = {d_1, -8d_1} not in P_{d_1}` (`-4d_1, -d_1` yorunge `m_1`'de oldugundan `Q`'dadir; `-3d_1 not in C_2` ise `{-4, -3, -1}*d_1` ile `-2d_1` deligi, `-3d_1 in C_2` ise `m_2 = 3m_1 => -5d_1 not in C_2` ile `{-5, -4, -1}*d_1` ve `-2d_1` deligi celiski verir).
3. `cross_orbit_rescue_pair_not_in_Pd`: Lemma 2 kapanisiyla (`-3d_1 in C_2, x = -4d_1` veya `-6d_1 in C_2, x = 2d_1`) zorlanan `{-8d_1, -d_1}` cifti de ayni evrensel `cross_orbit_neg5_to_neg1_not_AP` engeliyle `P_{d_1}` disindadir.
4. `c6_33_odd_d1_not_in_Pd`, `c6_33_even_d1_not_in_Pd`, `c6_33_sporadic_2_3_blocked_pair` ve `cross_orbit_deficit_ge_3`.

## 3. N = 33 (`confs >= 5`, 17,053 Aday) Global MILP Kaniti
SciPy 1.15.2 / HiGHS ile tum `20,991` buyuk aday (`3,938` `confs <= 4` + `17,053` `confs >= 5`) uzerinde kayipsiz `|U_strict(B)| <= 4` budamasi (`3,370` AP-olmayan, `1,346` tanesi `confs >= 5` + `32` AP; `3,856` ikili degisken, `754` taban kisit, `8` catisma kesmesi) ile **2 yinelemede** kesin global optimum sertifikalanmistir:
- **Iter 1:** `status = 0 (Optimal)`, `|Z| - |R| = 15.0`, `|G| = 528.0`, `mip_gap = 0.0`, `8` catisma (`3.8672s`)
- **Iter 2:** `status = 0 (Optimal)`, **`|Z| - |R| = 11.0`**, **`|G| = 524 = C(33, 2) - 4`**, **`mip_gap = 0.0` (0.000000%)**, **`0` catisma** (`3.8522s`)
- **Toplam sure:** `8.3435s` | **Ikili AP dogrulamasi:** `137,026 / 137,026` basarili.
