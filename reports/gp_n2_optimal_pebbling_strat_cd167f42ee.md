# GP(n, 2) Optimal Pebbling Sayisi pi*(GP(n, 2)): Tam Sayili CP-SAT/MILP/DRAT Kapatma ve OEIS On-Kontrolu (STRAT-CD167F42EE)

- **Kunye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Paket / Hesap:** `STRAT-CD167F42EE` | `mahokardas1@gmail.com` | **Tamamlanan Yarim Is:** `dorg5525@gmail.com` (`8f43b109ba77abde` / `IS-KESIF-GP-PEBBLING-N8-UNSAT`)

## 1. Duzeltilen Taslak Hatalari (`dorg5525` YARIM_KIRIK)
1. **Petersen cizgesi `GP(5,2)` hatasi:** `dorg5525` taslaginda `pi*(GP(5,2)) = 5` yazilmisti. Literaturler (`arXiv:2308.11028`, Example 2.4) `5` degerinin **2-kisitli optimal pebbling** sayisi `pi*_2(GP(5,2)) = 5` oldugunu gosterir. Kisitsiz optimal pebbling sayisi `pi*(GP(5,2)) = 4`'tur (`p(u_0) = 4`, cap `2`; `K=3` hem OR-Tools CP-SAT, hem SciPy HiGHS MILP hem de CaDiCaL195 DRAT ile UNSAT olarak kanitlandi).
2. **`GP(6,2)` cap hatasi:** `dorg5525` tablosunda `diam(GP(6,2)) = 3` yazilmisti; BFS dogrulamasi `diam(GP(6,2)) = 4` verir.

## 2. Tam Sayili OR-Tools CP-SAT, HiGHS MILP ve CaDiCaL195 DRAT Sonuclari

| $n$ | $|V|=2n$ | Cap | Kesin/Aralik $\pi^*(GP(n,2))$ | Alt Sinir Kaniti (CP-SAT / DRAT) | Dogrulanmis Tanik Dagilimi |
|---:|---:|---:|---|---|---|
| 5 | 10 | 2 | **4 (KESIN)** | K=3 UNSAT: CP-SAT 0.132s, HiGHS MILP, CaDiCaL195 DRAT (6,507 adim, 0.028s) | `[(0, 4)]` |
| 6 | 12 | 4 | **6 (KESIN)** | K=5 UNSAT: CP-SAT 0.854s, CaDiCaL195 DRAT (198,145 adim, 1.144s) | `[(0, 2), (2, 2), (3, 1), (4, 1)]` |
| 7 | 14 | 3 | **6 (KESIN)** | K=5 UNSAT: CP-SAT 2.980s, CaDiCaL195 DRAT (463,683 adim, 3.198s) | `[(7, 4), (10, 1), (11, 1)]` |
| 8 | 16 | 4 | **8 (KESIN)** | K=6 UNSAT (1.314s), K=7 UNSAT (7.801s) — OR-Tools CP-SAT | `[(2, 4), (7, 4)]` |
| 9 | 18 | 4 | **8 (KESIN)** | K=6 UNSAT (1.420s), K=7 UNSAT (11.379s) — OR-Tools CP-SAT | `[(1, 4), (5, 4)]` |
| 10 | 20 | 5 | **8 (KESIN)** | K=6 UNSAT (1.628s), K=7 UNSAT (11.894s) — OR-Tools CP-SAT | `[(0, 4), (5, 4)]` |
| 11 | 22 | 5 | **$[9, 10]$** | K=7 UNSAT (9.505s); **K=8 UNSAT** (14/14 $D_{11}$ max-pebble vakasi CP-SAT ile kapandi); K=9 `max_p >= 3` tamamen kapandi (yalniz `max_p=2, num_twos in {2,3,4}` acik -> Colab `gugilokan7`) | `[(0, 4), (5, 4), (19, 2)]` |
| 12..14 | 24..28 | 6..7 | UB: 10, 11, 12 | Tum ust sinir taniklari `verify_pebbling_witness` ile %100 dogrulandi | JSON dosyasinda |

## 3. Coklu-Ofset ve Anahtar Kelime OEIS Taramasi
- Yerel OEIS (Ocak 2026, 392,167 dizi): `4,6,6,8,8,8` (ofset $n=5$, 10 eslesme), `4,6,6,8,8,8,10` (5 eslesme), `4,6,6,8,8,8,9` (2 eslesme), `6,6,8,8,8` (ofset $n=6$, 10 eslesme) — hicbiri cizge cakilamasiyla ilgili degil.
- Canli OEIS (`site:oeis.org`): `"optimal pebbling"` -> `A046699` (`arXiv:2109.07328`); `"pebbling number"` -> `A135318` (dongu cizgeleri $C_{n+1}$ standart cakilama sayisi). `GP(n,2)` optimal cakilama sayisi OEIS'te kayitli degildir.
