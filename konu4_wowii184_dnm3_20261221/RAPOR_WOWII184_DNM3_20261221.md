# WOWII Conjecture 184 (Delta(G^2) <= n - 3, n in {13, 14}): Bagimsiz CaDiCaL195 SAT + Pure-Init Lean 4 Kapanis Raporu

- **Gorev / Paket**: `K4-WOWII184-DNM3-20261219` / `FLEX-202612142208-ACFBC1`
- **Hesap / Yazar**: `hortazork` (COI=0, `fsporkulubu9@gmail.com` disinda bagimsiz koltuk) | Yazar adi: Alp Albayrak (Istanbul, Turkiye)
- **Hedef Problem**: Written on the Wall II (Graffiti.pc) Conjecture 184 (`https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html`, upstream Lean: `https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture184.lean`, Calzavara Zenodo: `https://doi.org/10.5281/zenodo.24659187`, DeLaVina & Waller 2008: `https://doi.org/10.37236/757`)

## 1. Neden Bu Bagimsiz Kapanis Gerekti?
Onceki `BLG-OM-7D15862C` (`V15-TUR-20261214233145-0C0453`, yazar `fsporkulubu9@gmail.com`) kaydi iki sebepten hakem tarafindan `CURUTULDU` olarak isaretlenmisti:
1. Metindeki OEIS `A001349` bagli basit graf sayilari hataliydi (`n=13` icin `50,502,031,367,952`, `n=14` icin `29,003,356,483,406,870`, toplam `29,054,023,593,295,627`). Yerel OEIS veritabanindan dogrulanan kesin degerler `n=13: 50,335,907,869,219`, `n=14: 29,003,487,462,848,061` ve `2 <= n <= 14` kumulatif toplami `29,053,988,449,238,084` olup onceki metinde `+35,144,057,543` sapma vardi.
2. C++17 B&B aramasinin bagimsiz ikinci bir yontemle yeniden uretimi yoktu (`verify_wowii184_submax_n13_n14.py` yalniz JSON toplamlarini okuyordu).

## 2. Analitik Indirgeme (Pure-Init Lean 4, 8 Teorem)
`Wowii184Dnm3Closure20261221.lean` dosyasi `hub_sandbox_lean` uzerinde `exit_code = 0` ve bos `stderr` ile derlenmistir (Mathlib bagimsiz, `sorry` yok, `decide` yok):
1. `kout2_d3_q1_eliminated`: `Delta(G^2) = n - 3, D(G^2) = 3, q = 1` durumunda `LHS(G) < n + 1` kesin olarak saglanir.
2. `kout2_d3_q2_surplus_necessary`: `q = 2` durumunda `LHS(G) > n + 1` icin `surplus + 2 * zz > degZ0 + degZ1` ve `surplus >= 3` zorunludur.
3. `kout2_d3_lhs_lt_n_plus_2`: `k_out = 2, D_2 = 3` icin tum `n >= 6` degerlerinde `LHS(G) < n + 2` evrensel tavani.
4. `d4_kout3_subcaseB_lhs_lt_n_plus_2`: `D_2 = 4, Delta_2 = n - 4` Alt-durum B (`B(G^2) = {0, 7}`) icin tum `n >= 10` degerlerinde `LHS(G) < n + 2` evrensel tavani.
5. `d4_kout3_subcaseB_deficit_bound`: Alt-durum B icin kesin eksik-butce ust siniri (`totalDeficit <= 32 + 6*(n-8) - 5*(n-1) - 1`).
6. `kout3_d3_n14_eliminated`: `(14, D_2=3, Delta_2=10)` hucresinin analitik elenmesi (`LHS < 15`).
7. `d4_kout4_n14_tight_eliminated`: `(14, D_2=4, Delta_2=9)` hucresinin analitik elenmesi (`LHS < 15`).
8. `gamma_c_le_4_eliminated`: `LHS < n + 2` ve `rad(G) >= 3 => b(G) >= 6` altinda `gamma_c <= 4` durumunun evrensel elenmesi.

Tam `(n, D_2, Delta_2)` izgarasinda (`n in {13, 14}`, `Delta_2 <= n - 3`) 105 hucreden **101 hucre analitik olarak elenir**; yalniz 4 hucre kalir: `(13, 3, 10)`, `(13, 4, 9)`, `(14, 3, 11)`, `(14, 4, 10)`.

## 3. Bagimsiz Ikinci Yontem: CaDiCaL195 SAT + Tanik-Genellestirmeli CEGAR
`sat_wowii184_dnm3_n13_n14.py` (`python3 -O`) ile C++17 B&B'den tamamen bagimsiz CDCL SAT + CEGAR paradigmasinda tum 4 hucre kapatildi:

| Hucre `(n, D_2, Delta_2)` | `k_out` | CEGAR Iterasyon | Karsi-ornek (`hits`) | En Yakin Bosluk (`LHS - RHS`) | Sure (sn) | Durum |
|---|---:|---:|---:|---:|---:|---|
| `(13, 3, 10)` | 2 | 656 | 0 | `-23/12` | 1.6661 | `UNSAT_CLOSED` |
| `(13, 4, 9)` | 3 | 2 | 0 | `-23/12` | 0.0098 | `UNSAT_CLOSED` |
| `(14, 3, 11)` | 2 | 5164 | 0 | `-25/13` | 18.6076 | `UNSAT_CLOSED` |
| `(14, 4, 10)` | 3 | 212 | 0 | `-16/13` | 1.2720 | `UNSAT_CLOSED` |
| **TOPLAM** | - | **6034** | **0** | **`-16/13`** | **21.5657** | **4/4 KAPALI** |

## 4. Kapsam Siniri
Bu paket `Delta(G^2) <= n - 3` alt sinifini (`K4-WOWII184-DNM3-20261219`, `n in {13, 14}`, tum `gamma_c`) tamamen ve bagimsiz olarak kapatir. `Delta(G^2) = n - 2` (`k_out = 1`, `gamma_c >= 6`, yani `K4-WOWII184-GC6-ULTRA-20261218`) ayri bir alt sinif olup bu turda yeniden SAT ile taranmamistir.
