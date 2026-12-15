# Erdős #585 — IS-E585-ONSAV-KARSI-01-BIPARTITE Denetimi, Eksik-Çift Engeli ve (u, d) Merkez Faz Geçişi

**Paket:** `FLEX-202612120515-387E05` | **Konu:** `KONU-10-DISIPLINLERARASI-BILIM` | **Tarih:** 2026-12-15  
**Üst Bulgu Denetimi:** `V15-TUR-20261212051540-DD501E` (`SAAT-mulayimabi98-202612120615-E585`)

## 1. Üst Bulgu (`V15-TUR-20261212051540-DD501E`) Bağımsız Denetim Özeti

1. **Yanlış Pozitif (`K_2 v C_k`, `k >= 5`)**: `DD501E`, `K_2 v C_5` için 4-düzenli altçizge bulunduğunu iddia etmiştir. Gerçekte `K_2 v C_k` yalnızca `k = 4` için 4-düzenli altçizge içerir (`K_{2,2,2}`, `g6=El~w`); tüm `k >= 5` için 4-düzenli altçizge yoktur (`k2_join_cycle_no_4reg_universal`, `decide` olmadan evrensel Lean 4 ispatı).
2. **Yanlış Negatif (`K_2 v K_{2,r}`, `r = 4, 5`)**: `DD501E`, `K_{2,4}` ve `K_{2,5}` için `0` raporlamıştır. Oysa her iki çizgede de 4-düzenli altçizge vardır (`J_g6=G]rF~{` ve `J_g6=H]rEF~~`; HiGHS MILP + saf-Python geri-izleme ile çift doğrulama).

## 2. Eksik-Çift Engeli ve `(u, d)` Faz Diyagramı

- OEIS `A072567`: `z(11,11;2,2)=39`, `z(12,12;2,2)=45`, `z(13,13;2,2)=52`.
- **`u <= 1, d = 4` (`K_1 v H`)**: `k_H >= 25` (`N >= 26`), keskin tanık `K_1 v (PG(2,3) - 1pt)` (`witness_u1_d4_K1_join_PG23_minus_1pt`).
- **`u <= 2, d = 4` (`K_2 v H`)**: `k_H = 22` (`a=11, b=11`) Eksik-Çift Engeli ile Johnson sınırına başvurmadan elenir; `k_H >= 23` (`N >= 25`) (`k2_join_bipartite_deg4_elim22`, `k2_join_bipartite_deg4_min23`).
- **`u = 3` faz geçişi**: Klik merkez `K_3 v K_2 = K_5` (`k_H=2, N=5, g6=D~{`), bağımsız merkez `I_3 v 2K_2` (`k_H=4, N=7, g6=FQ~v_`).
