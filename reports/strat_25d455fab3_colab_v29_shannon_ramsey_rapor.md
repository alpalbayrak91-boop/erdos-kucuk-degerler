# STRAT-25D455FAB3 (v29) — Colab Pro/Ultra High-RAM (8 vCPU) Shannon C7^5 (>=368) ve Ramsey R(3,10; 40) Canli Kosusu ve Bagimsiz Dogrulama

- **Paket / Konu / Hesap:** `STRAT-25D455FAB3` | `KONU-4-ONCU-ARGE-VITRIN` | `veira8897`
- **Tarih:** `2026-12-14`
- **Ortam:** 2 paralel Google Colab Pro/Ultra High-RAM (`--high-mem`, 8 vCPU, Python 3.13.18, OR-Tools 9.15.6755)
- **Dis Harcama / CU:** `0.0000 USD` | `0.0000 CU` (`1744.42 -> 1744.42 CU`, `1800.00 CU` havuzun `%96.91` atil; kendi oturumlarimiz `shannon_v29_25d4` ve `ramsey_v29_25d4` temiz sonlandirildi)

## 1. Shannon C7^5 (>=368 Hedefi) — v29 Sonuclari
- **Hedef Durumu:** `DOGRULANMADI` (dogrulanmis en iyi tanik boyutu `367`, `0` catisma, `0/16807` 32-klik ihlali, `theta_lb = 3.25786597`, `codewords_sha256 = eaf379f4e4eb9b7fb98f1cf2c656d156d10b6e75ca41e4a59e22f6097650c00f`).
- **Asama 1 (v28 Acik Kume `[5,3,2,3,5]`, K=95 Kapanisi):** 8 iscili CP-SAT ile **`0.330 s`** icinde kesin **`INFEASIBLE`** kanitlandi (`809` aday, `3,750` aktif 32-klik, hedef `96`). v28'deki tek `UNKNOWN` kume kapatildi.
- **Asama 2 (8-Is Parcaci C++17 OpenMP Paralel Tavlama + Kesin 1-for-2 / 2-for-3 / 3-for-4 Cikarma Zincirleri):** `47.782 s`, `5,418,752` PT adimi, `5,418,752` kesin 1-for-2, `169,336` kesin 2-for-3 ve `42,332` kesin 3-for-4 B&B MIS denetimi; **`38` farkli 367 Lee-spektrumu** kesfedildi (`12` cesitli 367-kodu hasat edildi).
- **Asama 3a (2B Torus-Penceresi Izdusum Dilimi CP-SAT, 12/49 lif):** `1.868 s`, **6/6 kesin `INFEASIBLE`** (`0` zaman asimi; `89..92` serbest sozcuk, `988..1,174` aday, `3,537..3,851` aktif 32-klik).
- **Asama 3b (Capraz-Havza Simetrik-Fark + Halo LNS CP-SAT):** `1.401 s`, **4/4 kesin `INFEASIBLE`** (`0` zaman asimi; `95..105` serbest sozcuk, `809..842` aday, `3,683..3,909` aktif 32-klik).
- **Canli JSON:** `data/verified_witnesses/strat_25d455fab3_shannon_c7_5_v29_colab_live.json` (`26,465 B`, `sha256=85422135b3234a6c76a20b5277d49c0b3fae6b6be475c10fcc4773090426b9df`).

## 2. Ramsey R(3,10; 40) (Ucgensiz, I10=0 Hedefi) — v29 Sonuclari
- **Matematiksel Baglam:** Kasim 2025'te (Electronic Journal of Combinatorics 32(4)) `R(3,10) <= 41` kanitlandigindan `R(3,10) in {40, 41}`. Herhangi bir `(3,10;40)` taniginda `4 <= deg(v) <= 9` zorunludur (`R(3,9)=36` ve ucgensizlikte komsuluk bagimsiz kumedir).
- **Hedef Durumu:** `DOGRULANMADI`.
- **Asama 0 (100-Cevirme Oz-Testi):** `self_test_100_i10_tri_passed = true` (artimli `delta_I10` ve `delta_triangles` tam DFS ile birebir eslesti).
- **Asama 1 (8-Is Parcaci C++17 OpenMP Paralel Tavlama + Ucgen-Gevsetmeli Tunelleme + Duzeltilmis Yik-ve-Yeniden-Kur):** `57.563 s`, **`46,168,712` degerlendirme**, **`3,468` yik-ve-yeniden-kur dongusu** (v28'deki `0` dongu hatasi giderildi), **`29,118` gecici ucgen tunelleme adimi (`T <= 2`)**, **`25,768` 1-ucgen onarimi**.
  - `deg <= 9`: `176` kenar, `min_deg=8`, `max_deg=9`, `triangles=0`, `exact_I10=20`, `adj_sha256=64907c7ec99068c34a34b20869202e40a47f961c28e43be0807da6b061c9483c`.
  - Serbest: `175` kenar, `min_deg=8`, `max_deg=10`, `triangles=0`, `exact_I10=17`, `adj_sha256=85b3a983685bdff8e9b6f08d032168a09feacda834ce7c073e6a940559038a21`.
- **Asama 2 (4-Kose Yuksek-Katilimli Cekirdek Hard-CEGAR CP-SAT, `4 <= deg <= 9`):** `0.125 s`, **4/4 cekirdek `INFEASIBLE_FIXED_I10`** (aktif `I10=20` hipergrafinin kesen sayisi `tau > 4` oldugu icin herhangi 4 kosenin kenarlarini serbest birakmak kalan 36 kose icinde sabitlenmis `I10` birakir).
- **Canli JSON:** `data/verified_witnesses/strat_25d455fab3_ramsey_r3_10_v29_colab_live.json` (`4,659 B`, `sha256=46039573c48fc19149151b127e7e6477b48bba5135ec696d28fdc09dab9ae17f`).

## 3. OEIS ve Bagimsiz Dogrulama
- **Yerel OEIS (Ocak 2026, 392,167 dizi):**
  - `1,3,6,9,14,18,23,28,36` -> **A000791** (`Ramsey numbers R(3,n)`).
  - `3,10,33,108,367` -> `0` eslesme (`alpha(C_7^d)` d=5 kesin degeri acik).
- **Bagimsiz Sifir-Guven Dogrulayici (`verify_shannon_ramsey_strat_25d455fab3.py --self-test --verify`):** `SELF_TEST_4_OF_4_OK`, `all_checks_passed = true`.
- **Birim Testleri (`python3 -m unittest tests/test_shannon_ramsey_strat_25d455fab3.py -v`):** `5/5 OK` (`0.144 s`).
