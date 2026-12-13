# E716 / E1076 (5,3) Ailesi: n = 14 Bagimsiz Ust-Sinir Teyidi ve n = 15, 16 Kesin Kapanisi (ex_3(15; 5, 3) = 38, ex_3(16; 5, 3) = 45)

- **Paket / Hesap:** `FLEX-202612102201-FA0C47` | `veira8897` | `2026-12-12` | `0.0000 USD`
- **Genisletilmis Kesin Dizi (`n = 5..16`):** `2, 4, 7, 10, 12, 16, 19, 24, 28, 34, 38, 45` (OEIS 2026-01: 0 eslesme)

## Ozet Sonuclar
1. **`n = 14` (`ex_3(14; 5, 3) = 34` bagimsiz ust-sinir teyidi):** `m >= 36` aritmetik imkansiz; `m = 35` (`D=17, S=1, |U|=3`) icin 5/5 izomorfik olmayan `U` grafi kesin tamsayi Farkas sertifikasiyla (`max|y| = 3`) LP-INFEASIBLE.
2. **`n = 16` (`ex_3(16; 5, 3) = 45` KESIN):** `m >= 47` aritmetik imkansiz; `m = 46` (`42` `U` grafi: `41` kesin tamsayi Farkas `max|y|=24` + `5K_2` uclu cozucu HiGHS `0.299s` / CP-SAT `0.091s` / CaDiCaL195 `1.316s` INFEASIBLE/UNSAT). Alt sinir tanigi `5_3_n16_v45_veira8897.json` (`D=21, S=3, |U|=6, U=6K_2, [7,4,3,3,3,1], |Aut|=2`, `sha256=e1eff6a80e45ec973c427d738ddf640fa1d44d840430a88e4e88ec01c5cd4692`).
3. **`n = 15` (`ex_3(15; 5, 3) = 38` KESIN):** `m >= 41` aritmetik imkansiz; `m = 40` (`42` `U` grafi: `41` Farkas `max|y|=24` + `5K_2` uclu cozucu); `m = 39` (`287` `U` grafi: `249` Farkas + `38` cift cozucu HiGHS(parite) + CP-SAT/CaDiCaL195 INFEASIBLE). Alt sinir tanigi `5_3_n15_v38_veira8897.json` (`D=12, S=14, |U|=3, U=3K_2, [4,4,4], deg=[7^6,8^9], |Aut|=6`, `sha256=6cdfb2a477a24784e04b56aae0189f833d517c896a3a361ed06ada67e3806ba5`).

## Dogrulama
```bash
python3 -O e716_e1076_5_3_n14_n16/dogrula_5_3_n14_n16_veira8897_20261212.py
```
