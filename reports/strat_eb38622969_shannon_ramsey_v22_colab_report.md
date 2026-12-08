# STRAT-EB38622969 (v22): Shannon C_7^5 & Ramsey R(3,10;40) Canli Colab Standart CPU Deneyleri

- **Paket:** `STRAT-EB38622969` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `gugilokan7` | **Dis Harcama:** `0.0000 USD`
- **Tarih (UTC):** `2026-12-08`
- **Colab Bakiye & Tuketim:** Baslangic `1748.30 CU`, Shannon sonrasi `1748.30 CU` (net `0.00 CU`), Ramsey sonrasi `1747.90 CU` (hesap geneli `0.40 CU` delta; 4 paralel baska ajan oturumu dahil, 2-vCPU Standart CPU katmaninda tahmini pay `~0.007 CU`). Kalan havuz: `1747.90 / 1800.00 CU` (`%97.11` atil). Her iki oturum `topla --kapat` ile kapatildi.

## 1. Shannon C_7^5 (>= 368 Hedefi) — Cift-Havza 2-Katmanli Torus-Dilim Kesin CP-SAT + LNS

- **Canli Colab Oturumu:** `shannon_c7_5_v22_eb3-1208233811` (`host=a448376253b3`, Standart 2-vCPU, `high_mem=false`, OR-Tools `9.15.6755`, sure `165.103 s`).
- **Cozucu Parametreleri:** `num_search_workers=2`, `slab_max_time_in_seconds=10.0`, `lns_max_time_in_seconds=12.0`, `linearization_level=2`, `random_seed=20261208`.
- **Dogrulanmis Bulgular:**
  1. **70/70 Kesin 2-Katmanli Torus-Dilim Optimallik Sertifikasi:** Hem Polak-Schrijver 367 (`35/35` dilim) hem de v21 esyapisiz 367 (`a9a766a557180773`, `35/35` dilim) uzerinde tum 2-katmanli dilimler (`U ~ 615..720` serbest degisken) CP-SAT ile kesin `OPTIMAL = 367` olarak kanitlandi.
  2. **35 Esyapisiz 367-Sozcuklu Tanik Sinifi (+33 Yeni Sinif):** 326 ek CP-SAT LNS (`2d_block`, `lee_ball`, `slab_divcut`) turu ile birlikte toplam **35 adet** cift-cift esyapisiz (`Aut(C_7^5)`-degismezi Lee-uzaklik spektrumu ayrik) 367-sozcuklu tanik uretildi ve tamami sifir 32-klik catismasiyla bagimsiz dogrulandi.
- **OLUMSUZ_BULGU:** `alpha(C_7^5) >= 368` hedefine ulasilamadi (en iyi dogrulanmis `367`, `theta_lb = 3.25786597`).

## 2. Ramsey R(3,10) n=40 — Ucgensiz Kenar-Aktarim Tabu Aramasi

- **Literatur Sinirlari:** `40 <= R(3,10) <= 41` — alt sinir `40` (Exoo 1989, 39-kose ucgensiz `alpha=9` grafi); ust sinir `42` (Goedgebeur & Radziszowski 2013, EJC) ve `41` (Angeltveit 2023, `arXiv:2401.00392`).
- **Canli Colab Oturumu:** `ramsey_r3_10_v22_eb3-1208234235` (`host=8898ccdd2a73`, Standart 2-vCPU, `high_mem=false`, `g++ -O3 -std=c++17 -fopenmp`, sure `157.389 s`).
- **Yontem ve Metrikler:** 64-bit bitmask kesin `I_10` sayici + `I_9` esitlik kirici, kati ucgensiz (`N(u) & N(v) == 0`) ve `max_deg <= 9` manifoldunda 1-for-1 pivot kenar-aktarim + hedefli `I_10`-yikim tabu aramasi (`tabu_tenure = 11 + (tid % 7) * 3`, 2 is parcacigi). `377,683` kesin `I_10` degerlendirmesi (`2,436.6 eval/s`, `24,143` tabu adimi).
- **OLUMSUZ_BULGU:** `I_10 = 0` hedefine ulasilamadi. En iyi dogrulanmis `n=40` tanik `edges=178`, `deg in [8, 9]`, `triangle_free=true`, `exact_I10=21`, `exact_I9=5101` olarak korundu.

## 3. Artefaktlar ve Bagimsiz Dogrulama

- `notebooks/colab_shannon_c7_5_368_slab_cpsat_strat_eb38622969.ipynb`
- `notebooks/colab_ramsey_r3_10_40_edge_transfer_tabu_strat_eb38622969.ipynb`
- `data/verified_witnesses/strat_eb38622969_shannon_c7_5_colab_live.json` (`.sha256`)
- `data/verified_witnesses/strat_eb38622969_ramsey_r3_10_colab_live.json` (`.sha256`)
- `logs/strat_eb38622969_shannon_c7_5_colab.log` & `logs/strat_eb38622969_ramsey_r3_10_colab.log`
- `tests/test_strat_eb38622969_shannon_ramsey_v22.py` (`3/3 OK`)
