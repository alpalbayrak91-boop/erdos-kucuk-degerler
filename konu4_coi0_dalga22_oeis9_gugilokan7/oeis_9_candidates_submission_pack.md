# OEIS Submission Package: 9 Dual-Verified (Carbon + Neon COI=0) Sequences

- **Author:** Alp Albayrak (Istanbul, Turkiye)
- **Verification Gate:** Independent dual verification by Carbon (`fsporkulubu9@gmail.com`, `KOMUTAN-DALGA-20261214-22-fsporkulubu9`, commit `b40d68d18443`) and Neon (`gugilokan7@gmail.com`, `FLEX-202612150040-D1272F`, cleanroom C / C++17 / PySAT CaDiCaL195 / `nauty-geng`, 2026-12-21).
- **OEIS Duplication Audit:** 0 matches across all 9 sequences in local OEIS 2026-01 snapshot (392,167 sequences) and live `oeis.org` web search on 2026-12-21. Related Dec 2026 entries (`A400627`/`A400628` for Erdos #614 k=3; `A393153`/`A394695`/`A394696` for labeled Friendship Paradox graphs) are distinct and listed in CROSSREFS.
- **AI Assistance Disclosure (per OEIS policy):** Computational verification scripts and sequence enumeration were assisted by AI tools (Gemini) under human supervision and audited independently across distinct implementations (Python/SageMath/nauty-geng/C/C++17/PySAT CaDiCaL195).

---

## Group 1: Friendship Paradox Trichotomy & Inversion on Unlabeled Connected Simple Graphs (n = 1..10)

For a connected simple graph G on n >= 2 vertices with degrees k(u) >= 1, define:
- Local neighbor-degree mean: knn(u) = (1/k(u)) * sum_{v in N(u)} k(v).
- Node-level mean: knn_node(G) = (1/n) * sum_{u in V(G)} knn(u).
- Edge-level mean: knn_edge(G) = (sum_{u} k(u)^2) / (sum_{u} k(u)).
- Paradox vertex counts: |FP+(G)| = #{u : knn(u) > k(u)}, |FP-(G)| = #{u : knn(u) < k(u)}.

Cross-references for all 5 sequences: `A001349` (all connected graphs), `A005177` (regular connected graphs), `A393153`, `A394695`, `A394696` (labeled Friendship Paradox counts). Partition identity: `A001349(n) = A005177(n) + A_strict(n) + E_irreg(n) + D_strict(n)`.

### Candidate 1: A_strict (Assortative Friendship Paradox Gap)
- **NAME:** Number of unlabeled connected simple graphs on n vertices with edge-level mean neighbor degree strictly exceeding node-level mean neighbor degree (knn_edge(G) > knn_node(G)).
- **OFFSET:** 1,6
- **DATA:** `0, 0, 0, 0, 0, 5, 74, 1169, 28420, 1261704`
- **COMMENTS:** Smallest examples occur at n = 6 (5 graphs, graph6: `EQj_`, `EQjg`, `EQzg`, `EUZO`, `E]yw`). For every n >= 6, K_{n-2} with a pendant path of length 2 lies in this class.
- **CODE:** `konu4_coi0_dalga22_oeis9_gugilokan7/fp_coi0_verifier.c` (via `nauty-geng -c -q n`, exact 128-bit integer LCM arithmetic).

### Candidate 2: E_irreg (Irregular Mean-Balanced Graphs)
- **NAME:** Number of unlabeled irregular connected simple graphs on n vertices with equal edge-level and node-level mean neighbor degrees (knn_edge(G) = knn_node(G)).
- **OFFSET:** 1,5
- **DATA:** `0, 0, 0, 0, 1, 4, 27, 137, 1309, 33458`
- **COMMENTS:** Unique smallest example at n = 5 is the pan/banner-tree graph `DQw` with degree sequence (3,2,2,2,1) and common mean 11/5.
- **CODE:** `konu4_coi0_dalga22_oeis9_gugilokan7/fp_coi0_verifier.c`

### Candidate 3: D_strict (Disassortative Friendship Paradox Gap)
- **NAME:** Number of unlabeled connected simple graphs on n vertices with edge-level mean neighbor degree strictly less than node-level mean neighbor degree (knn_edge(G) < knn_node(G)).
- **OFFSET:** 1,3
- **DATA:** `0, 0, 1, 4, 18, 98, 748, 9794, 231329, 10421242`
- **COMMENTS:** Equals A001349(n) - A005177(n) - A_strict(n) - E_irreg(n). Dominates connected graphs for small n (88.94% at n = 10).
- **CODE:** `konu4_coi0_dalga22_oeis9_gugilokan7/fp_coi0_verifier.c`

### Candidate 4: U_fp1 (Unique-Paradox-Vertex Connected Graphs)
- **NAME:** Number of unlabeled connected simple graphs on n vertices in which exactly one vertex has strictly smaller degree than the average degree of its neighbors (|FP+(G)| = 1).
- **OFFSET:** 1,5
- **DATA:** `0, 0, 0, 0, 1, 2, 10, 20, 120, 496`
- **COMMENTS:** For every irregular connected graph, |FP+| >= 1; for n in {3,4}, |FP+| >= 2. Smallest example at n = 5 is `D]w` (K_5 minus K_2 union K_{1,2}, degree sequence (3,3,3,3,2)). Generalized family K_n minus (K_2 disjoint union K_{1,n-3}) has |FP+| = 1 for all n >= 5.
- **CODE:** `konu4_coi0_dalga22_oeis9_gugilokan7/fp_coi0_verifier.c`

### Candidate 5: M_maj (Majority Paradox-Inversion Connected Graphs)
- **NAME:** Number of unlabeled connected simple graphs on n vertices in which strictly more than half of the vertices have degree strictly greater than the average degree of their neighbors (2 * |FP-(G)| > n).
- **OFFSET:** 1,5
- **DATA:** `0, 0, 0, 0, 2, 7, 79, 307, 20007, 286295`
- **COMMENTS:** Contrast with A394696 (labeled graphs where a majority satisfies knn(u) > k(u)). K_n minus one edge lies in this class for all n >= 5 (with |FP-| = n - 2).
- **CODE:** `konu4_coi0_dalga22_oeis9_gugilokan7/fp_coi0_verifier.c`

---

## Group 2: Erdos Problem #614 (k = 4) — Extended to Exact n = 15 Closure!

### Candidate 6: g(n, 4) = ex(n, F_4) (Dual Maximum Edges, n = 1..15)
- **NAME:** Maximum number of edges in an n-vertex simple graph in which every 6-vertex induced subgraph has minimum degree at most 1 (equivalently, Turan number ex(n, F_4) for F_4 = {2K_3, C_6, B(3,4), Theta(2,2,3), K_{2,4}}; complement of f(n, 4) in Erdos Problem 614).
- **OFFSET:** 1,2
- **DATA:** `0, 1, 3, 6, 10, 11, 12, 13, 15, 17, 18, 20, 22, 24, 25`
- **COMMENTS:** Equals floor((7*n - 2)/4) for all 8 <= n <= 15 via the Multi-Bridged K_5 + K_{2,3}-Windmill construction (which yields lower bound floor((7*n - 2)/4) for 8 <= n <= 26). Exact value a(15) = 25 closed by exhaustive SAT/combinatorial elimination of m = 26 across all Delta(H) in {4..14}.
- **CROSSREFS:** Cf. `A400627` (f(n,3)), `A400628` (g(n,3)), `A000217`.
- **CODE:** `konu4_coi0_dalga22_oeis9_gugilokan7/erdos614_complete_sat.py` and `erdos614_n15_case3.cpp`.

### Candidate 7: f(n, 4) (Primal Minimum Edges in Erdos Problem #614, n = 6..15)
- **NAME:** Minimum number of edges in an n-vertex simple graph such that every induced subgraph on 6 vertices has maximum degree at least 4 (f(n, 4) in Erdos Problem 614; offset n = 6, or prepend 0,0,0,0,0 for n = 1..5).
- **OFFSET:** 6,1 (or 1,6 with five leading zeros)
- **DATA (n = 6..15):** `4, 9, 15, 21, 28, 37, 46, 56, 67, 80`
- **FORMULA:** `a(n) = binomial(n, 2) - g(n, 4)`.
- **CROSSREFS:** Cf. `A400627` (f(n,3)), `A400628` (g(n,3)).
- **CODE:** `konu4_coi0_dalga22_oeis9_gugilokan7/erdos614_complete_sat.py` and `erdos614_n15_case3.cpp`.

### Candidate 8: g_tf(n, 4) (Triangle-Free F_4-Free Maximum Edges, n = 0..14)
- **NAME:** Maximum number of edges in a triangle-free simple graph on n vertices in which every 6-vertex induced subgraph has minimum degree at most 1 (equivalently, ex(n, {K_3, C_6, Theta(2,2,3), K_{2,4}})).
- **OFFSET:** 0,3
- **DATA (n = 0..14):** `0, 0, 1, 2, 4, 6, 7, 8, 10, 12, 13, 15, 17, 19, 21`
- **COMMENTS:** Terms n = 0..12 verified by Carbon (fsporkulubu9) and Neon (veira8897, gugilokan7); terms n = 13..14 (19, 21) independently verified by Neon (veira8897 and gugilokan7). Double counting from g_tf(14,4) = 21 yields g_tf(15,4) <= 24.
- **CODE:** `konu4_coi0_dalga22_oeis9_gugilokan7/erdos614_complete_sat.py` (`gtf_0_14`).

---

## Group 3: Erdos Problem #361 at c = 1/2 (n = 1..90)

### Candidate 9: a(n) for Erdos Problem #361 at c = 1/2
- **NAME:** Maximum size of a subset A of {1, ..., floor(n/2)} such that no subset of A sums to n (Erdos Problem 361 at c = 1/2).
- **OFFSET:** 1,4
- **DATA (n = 1..90):** `0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 7, 8, 7, 9, 8, 9, 8, 10, 8, 10, 9, 11, 9, 11, 9, 12, 10, 12, 10, 13, 10, 13, 11, 14, 11, 14, 11, 15, 12, 15, 12, 16, 12, 16, 13, 17, 13, 17, 13, 18, 14, 18, 14, 19, 14, 19, 15, 20, 15, 20, 15, 21, 16, 21, 16, 22, 16`
- **FORMULA / COMMENTS:** Matches A003056(n-1) for 1 <= n <= 32, then diverges at n = 33 (8 vs 7). For all 1 <= n <= 90, equals identically `max(L_tri(n), odd_evens(n), U_opt(n))`, where `L_tri(n) = max{k <= floor(n/2) : k(k+1)/2 < n}`, `odd_evens(n) = floor(n/4)` for odd n (0 for even n), and `U_opt(n) = floor(n/2) - floor(n/3) + 1` for n >= 4 (1 for n=2,3; 0 for n=1). Asymptotic limit points for a(n)/n are {1/6, 1/4} (Matijasevick, arXiv:2611.17205v1; Zhuang-Li-Cai-Yang, arXiv:2612.28414v1).
- **CROSSREFS:** Cf. `A003056`.
- **CODE:** `konu4_coi0_dalga22_oeis9_gugilokan7/erdos361_coi0_verifier.cpp` (128-bit bitmask exact B&B, 0.296s).
