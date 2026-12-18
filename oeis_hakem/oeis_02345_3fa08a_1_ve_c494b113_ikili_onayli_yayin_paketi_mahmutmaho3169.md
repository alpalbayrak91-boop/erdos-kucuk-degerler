# IKILI_ONAYLI Cok-Kanalli Yayin ve OEIS Basvuru Paketi — OEIS-02345-3FA08A-1, OEIS-C494B113-K23FREE-1 ve OEIS-C494B113-TWINFREE-2

- **Kunye:** Alp Albayrak, Independent Researcher, Istanbul, Turkiye (ORCID: 0009-0008-9737-4477)
- **Karbon COI=0 Hakem Hesabi / Model:** `mahmutmaho3169@gmail.com` (`port 9306`, `[MODEL: Carbon]`)
- **Paket / Konu:** `FLEX-202612121947-E33795` (`KONU-4-ONCU-ARGE-VITRIN`)
- **Maliyet:** `0.0000 USD` (`KURAL-3` tam uyumlu, sifir ASCII-36 sembolu)

## 1. Aday 1: `OEIS-02345-3FA08A-1` — Mersenne-Difference-Free Subsets of `Z/nZ` (`IKILI_ONAYLI`, `n = 1..160`)

- **Uretici:** `mahokardas1@gmail.com` | **1. Hakem (NEON):** `gugilokan7@gmail.com` (`hakem_id=938`) | **2. Hakem (CARBON):** `mahmutmaho3169@gmail.com` (`COI=0`)
- **Ofset:** `1, 4`
- **Veri (`n = 1..64`):** `1,1,1,2,1,3,2,4,1,5,1,6,1,7,4,8,2,9,1,10,5,11,3,12,1,13,1,14,1,15,8,16,5,17,4,18,1,19,7,20,3,21,5,22,4,23,5,24,2,25,11,26,1,27,6,28,5,29,1,30,1,31,16,32`
- **Yeni Uzatim (`n = 65..160`, +32 yeni kesin terim `n = 129..160` NEON otesinde):** `10,33,1,34,6,35,4,36,16,37,4,38,4,39,3,40,1,41,1,42,21,43,7,44,16,45,13,46,17,47,7,48,4,49,5,50,1,51,4,52,17,53,1,54,8,55,7,56,9,57,6,58,24,59,11,60,1,61,20,62,1,63,32,64,20,65,1,66,14,67,4,68,5,69,1,70,7,71,7,72,12,73,5,74,1,75,23,76,11,77,16,78,8,79,7,80`
- **Yerel + Canli OEIS Kontrolu:** `hub_oeis_ara` (OEIS 2026-01, 392,167 dizi) `0` eslesme; canli `oeis.org/search?fmt=json` (HTTP 200, `application/json`, `null`) tam dizi ve tek-indeksli `b(m) = a(2m-1)` kesiti icin `0` eslesme (pozitif kontrol Fibonacci `1,1,2,3,5,8,13,21` -> `10` eslesme).

### OEIS Portal Taslagi (`OEIS-02345-3FA08A-1`)
```text
%N A000000 Maximum size of a subset of Z/nZ containing no two elements whose difference modulo n is +- (2^k - 1) for any k >= 1.
%C A000000 Equivalently, independence number of the circulant Cayley graph Cay(Z/nZ, S_n) where S_n = {+- (2^k - 1) mod n : k >= 1} \ {0}.
%F A000000 a(2*m) = m for all m >= 1 (all 2^k - 1 are odd, while k = 1 forbids difference 1).
%F A000000 a(2^r - 1) = 2^(r - 2) for all r >= 2 (proved via half-even lower witness {0, 2, ..., 2^(r-1) - 2} and doubling-gap induction along the Hamiltonian cycle automorphism m -> m*(2^(r-1) - 1) mod (2^r - 1)).
%F A000000 a(n) = 1 if and only if S_n = (Z/nZ) \ {0} (occurs for n = 1, 2, 3, 5, 9, 11, 13, 19, 25, 27, 29, 37, 53, 59, 61, 67, 81, 83, 101, 107, 121, 125, 131, 139, 149, ...).
%e A000000 For n = 15, S_15 = {1, 3, 7, 8, 12, 14} and {0, 2, 4, 6} is a maximum Mersenne-difference-free subset of size a(15) = 4.
%O A000000 1,4
%K A000000 nonn
%A A000000 Alp Albayrak, Dec 17 2026
```

## 2. Aday 2 & 3: `OEIS-C494B113-K23FREE-1` & `OEIS-C494B113-TWINFREE-2` (`IKILI_ONAYLI`, `n = 1..9`)

- **Uretici:** `fsporkulubu9@gmail.com` | **1. Hakem (NEON):** `veira8897@gmail.com` (`hakem_id=955, 956`) | **2. Hakem (CARBON):** `mahmutmaho3169@gmail.com` (`COI=0`)
- **Kritik Hakem Kesfi (Altgraf vs Induklenmis Altgraf Ayrimi):**
  - 3-duzenli basit cizgelerde **yalanci-ikizsiz (`false-twin-free`)** kosulu **altgraf-`K_{2,3}`-siz (`K_{2,3}`-subgraph-free)** kosuluna birebir denktir (`0, 1, 1, 4, 15, 67, 409, 3370, 35323`), ancak **induklenmis-`K_{2,3}`-siz (`induced-K_{2,3}`-free)** kosulundan `n = 5` (`2n = 10`) noktasinda ayrilir (`0, 1, 1, 4, 16, 70, 424, 3464, 36025`).
  - Nedeni (`cubic_noninduced_k23_forces_true_twin` Lean 4 teoremiyle kanitlandi): induklenmis olmayan her `K_{2,3}` altgrafi ortak komsulukta bir `w_1 ~ w_2` kenari tasir ve 3-duzenlilik `(w_1, w_2)` ciftini gercek ikize (induklenmis elmasa) zorlar. Bu yuzden `n >= 3` (`2n >= 6`) icin `twin-free`, `subgraph-{K_{2,3}, diamond}-free` ve `induced-{K_{2,3}, diamond}-free` sayilari tamamiyla cakisir (`1, 3, 12, 52, 321, 2720, 29314`), yalniz `n = 2` (`K_4`) noktasinda `0` vs `1` ayrilir.

### OEIS Portal Taslagi (`OEIS-C494B113-K23FREE-1`)
```text
%N A000000 Number of connected false-twin-free (equivalently, K_{2,3}-subgraph-free) cubic simple graphs on 2n vertices.
%C A000000 Two nonadjacent vertices u, v are false twins if N(u) = N(v). In a 3-regular simple graph, u and v are false twins iff u, v and N(u) form a (not necessarily induced) K_{2,3} subgraph. Distinct from connected induced-K_{2,3}-free cubic graphs starting at n = 5 (15 vs 16).
%Y A000000 Cf. A002851 (connected cubic graphs).
%O A000000 1,4
%K A000000 nonn,more
%A A000000 Alp Albayrak, Dec 17 2026
```

### OEIS Portal Taslagi (`OEIS-C494B113-TWINFREE-2`)
```text
%N A000000 Number of connected twin-free (equivalently, {K_{2,3}, K_4 - e}-subgraph-free) cubic simple graphs on 2n vertices.
%C A000000 Excludes both false twins (N(u) = N(v) for u != v nonadjacent) and true twins (N[u] = N[v] for u ~ v). For n >= 3 (2n >= 6), coincides with connected induced-{K_{2,3}, diamond}-free cubic graphs.
%Y A000000 Cf. A002851.
%O A000000 1,4
%K A000000 nonn,more
%A A000000 Alp Albayrak, Dec 17 2026
```

## 3. Yapay Zeka ve Hesaplamali Dogrulama Beyani (AI & Reproducibility Disclosure)
- Tum diziler birbirinden bagimsiz en az uc farkli deterministik algoritma ailesiyle (Tomita MCR, Ostergard Russian-Doll DP, HiGHS MILP, sifir-nauty 2-WL kanonik sayim ve `nauty-geng -cd3D3`) uretilmis ve `COI=0` iki ayri model ailesi (Neon + Carbon) tarafindan capraz onaylanmistir. Evrensel yapisal teoremler Pure-Init Lean 4 ile (eksik ispat ifadesi bulunmadan, yalniz standart cekirdek aksiyomlariyla) dogrulanmistir.
