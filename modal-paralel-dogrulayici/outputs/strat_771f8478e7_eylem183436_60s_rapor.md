# STRAT-771F8478E7 — EYLEM-183436 3-Kose CP-SAT 60s ve 6-Dal + e(T)=0 Kapanis Raporu

- **Gorev / Paket**: `STRAT-771F8478E7` (`92e1d7bb-0161-4589-a7bd-0770e5c1a129`, `EYLEM-183436`)
- **Hesap / Model**: `mulayimabi98` | `Gemini 4 Carbon`
- **Modal App ID**: `ap-ntnXEGy3UabZ9xQ6MNYE03`
- **Baslangic / Bitis (UTC)**: `2026-12-18T20:47:32Z` -> `2026-12-18T20:51:32Z`
- **Maliyet / Faturalanan Dis Harcama**: `0.125401 USD` ucretsiz Modal havuz tuketimi (`0.00 USD` net faturalanan dis harcama)
- **alp-bulut Istemci CPU Yuku**: `%0.62` (`1.4994 s` / `240.538 s`)

## 1. EYLEM-183436 (`v25_deg9_I10_20`, 16 Sifir-Kalanli Uclu): 18s vs 60s Monolitik vs 6-Dal + e(T)=0 Karsilastirma Tablosu

| # | Uclu T | e_G(T) | 18s Durum | 18s [LB, UB] | 60s Monolitik Durum | 60s [LB, UB] | 6-Dal Kanal Durum | 6-Dal [LB, UB] | Birlesik Kanitli [LB, UB] | Birlesik Durum | e(T)=0 I10=0 (Dual-SAT) | e(T)=0 I10<=19 (CP-SAT) | 40-Kose Tanik SHA-256 (Ilk 16) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | `[22, 27, 29]` | 0 | OPTIMAL | [81, 81] | OPTIMAL | [81, 81] | FEASIBLE_BOUNDED | [45, 81] | **[81, 81]** | **OPTIMAL** | UNSAT/UNSAT | UNKNOWN | `604cc9af627f49bb` |
| 2 | `[22, 27, 36]` | 0 | FEASIBLE | [0, 81] | OPTIMAL | [81, 81] | FEASIBLE_BOUNDED | [0, 83] | **[81, 81]** | **OPTIMAL** | UNSAT/UNSAT | UNKNOWN | `0c5f850004735416` |
| 3 | `[20, 22, 29]` | 0 | FEASIBLE | [0, 137] | FEASIBLE | [94, 126] | FEASIBLE_BOUNDED | [0, 376] | **[126, 126]** | **OPTIMAL** | UNSAT/UNSAT | UNKNOWN | `926264ade96b0514` |
| 4 | `[27, 29, 36]` | 0 | FEASIBLE | [0, 83] | OPTIMAL | [83, 83] | FEASIBLE_BOUNDED | [0, 195] | **[83, 83]** | **OPTIMAL** | UNSAT/UNSAT | UNKNOWN | `ce422f18726bc822` |
| 5 | `[0, 22, 27]` | 0 | FEASIBLE | [1, 81] | OPTIMAL | [81, 81] | FEASIBLE_BOUNDED | [0, 81] | **[81, 81]** | **OPTIMAL** | UNSAT/UNSAT | UNKNOWN | `c16ce33fb636c9b5` |
| 6 | `[0, 20, 22]` | 1 | OPTIMAL | [20, 20] | OPTIMAL | [20, 20] | FEASIBLE_BOUNDED | [0, 20] | **[20, 20]** | **OPTIMAL** | UNSAT/UNSAT | INFEASIBLE | `64907c7ec99068c3` |
| 7 | `[0, 27, 29]` | 0 | FEASIBLE | [0, 89] | OPTIMAL | [89, 89] | FEASIBLE_BOUNDED | [2, 157] | **[89, 89]** | **OPTIMAL** | UNSAT/UNSAT | UNKNOWN | `388b9b567dc4b20d` |
| 8 | `[0, 20, 29]` | 1 | OPTIMAL | [20, 20] | OPTIMAL | [20, 20] | FEASIBLE_BOUNDED | [0, 20] | **[20, 20]** | **OPTIMAL** | UNSAT/UNSAT | UNKNOWN | `64907c7ec99068c3` |
| 9 | `[9, 22, 27]` | 0 | FEASIBLE | [0, 81] | OPTIMAL | [81, 81] | FEASIBLE_BOUNDED | [73, 81] | **[81, 81]** | **OPTIMAL** | UNSAT/UNSAT | UNKNOWN | `2309abe52b95c10d` |
| 10 | `[4, 22, 29]` | 1 | OPTIMAL | [20, 20] | OPTIMAL | [20, 20] | FEASIBLE_BOUNDED | [0, 363] | **[20, 20]** | **OPTIMAL** | UNSAT/UNSAT | INFEASIBLE | `64907c7ec99068c3` |
| 11 | `[9, 27, 29]` | 0 | FEASIBLE | [0, 89] | OPTIMAL | [89, 89] | FEASIBLE_BOUNDED | [0, 320] | **[89, 89]** | **OPTIMAL** | UNSAT/UNSAT | UNKNOWN | `d02deb1083dcaead` |
| 12 | `[6, 22, 29]` | 1 | FEASIBLE | [0, 20] | OPTIMAL | [20, 20] | OPTIMAL | [20, 20] | **[20, 20]** | **OPTIMAL** | UNSAT/UNSAT | INFEASIBLE | `64907c7ec99068c3` |
| 13 | `[15, 22, 27]` | 0 | FEASIBLE | [0, 81] | OPTIMAL | [81, 81] | FEASIBLE_BOUNDED | [37, 81] | **[81, 81]** | **OPTIMAL** | UNSAT/UNSAT | INFEASIBLE | `3c83aaca3ae9b333` |
| 14 | `[9, 20, 22]` | 1 | FEASIBLE | [0, 20] | OPTIMAL | [20, 20] | OPTIMAL | [20, 20] | **[20, 20]** | **OPTIMAL** | UNSAT/UNSAT | INFEASIBLE | `b9f0cb8a37e53206` |
| 15 | `[15, 27, 29]` | 0 | FEASIBLE | [0, 96] | OPTIMAL | [89, 89] | FEASIBLE_BOUNDED | [22, 89] | **[89, 89]** | **OPTIMAL** | UNSAT/UNSAT | UNKNOWN | `9bb54f919429ab82` |
| 16 | `[9, 20, 29]` | 1 | FEASIBLE | [1, 20] | OPTIMAL | [20, 20] | FEASIBLE_BOUNDED | [0, 20] | **[20, 20]** | **OPTIMAL** | UNSAT/UNSAT | UNKNOWN | `b9f0cb8a37e53206` |

## 2. STRAT-F04365F0EB v6 (`v25_unrestricted_I10_17` -> `deg<=9` Tamiri) Kalan 3 FEASIBLE Uclunun Kapanisi

| # | Uclu T | i10_base_37 | 20s Durum | 20s [LB, UB] | 60s Monolitik [LB, UB] (Durum) | 6-Dal Kanal [LB, UB] (Durum) | Birlesik Kanitli [LB, UB] | Birlesik Durum | e(T)=0 I10<=19 |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `[0, 17, 37]` | 1 | FEASIBLE | [1, 122] | [122, 122] (OPTIMAL) | [1, 492] (FEASIBLE_BOUNDED) | **[122, 122]** | **OPTIMAL** | UNKNOWN |
| 2 | `[0, 14, 20]` | 0 | FEASIBLE | [0, 26] | [26, 26] (OPTIMAL) | [0, 152] (FEASIBLE_BOUNDED) | **[26, 26]** | **OPTIMAL** | UNKNOWN |
| 3 | `[0, 17, 23]` | 0 | FEASIBLE | [0, 26] | [26, 26] (OPTIMAL) | [0, 26] (FEASIBLE_BOUNDED) | **[26, 26]** | **OPTIMAL** | UNKNOWN |
