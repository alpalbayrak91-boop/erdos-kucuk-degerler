# Erdős #600, r = 2: what is proved

Notation: G locally linear (every edge in exactly one triangle) on n vertices; its triangles form a linear, triangle-free triple system H with T triples. d_v = number of triples at v, so deg_G(v) = 2 d_v.

## Proposition 1 (upper bound, elementary; proved)
T(n) ≤ ⌊ n·⌊(n+3)/2⌋ / 9 ⌋.

Proof. Let xyz be a triangle. The sets N(x)\{y,z}, N(y)\{x,z}, N(z)\{x,y} avoid x,y,z and are pairwise disjoint: a common neighbour w of x and y (w ≠ z) would put edge xy in two triangles. Hence (2d_x−2)+(2d_y−2)+(2d_z−2) ≤ n−3, i.e. d_x+d_y+d_z ≤ ⌊(n+3)/2⌋. Summing over the T triples, Σ_v d_v² ≤ T·⌊(n+3)/2⌋. By Cauchy–Schwarz, Σ_v d_v² ≥ (Σ d_v)²/n = 9T²/n. So T ≤ n⌊(n+3)/2⌋/9. ∎
(Without the integer rounding this is the classical m ≤ n(n+3)/6 edge bound for locally linear graphs, Math. Slovaca 39 (1989); the rounding step is what gives T(14) ≤ 12.)

Data: the bound is attained for every n ≤ 14 except n = 11 (bound 8, true 7) and n = 13 (bound 11, true 10). It explains the plateaus T(3)=T(4), T(5)=T(6), T(9)=T(10): there the bound itself does not increase. It cannot stay tight: it is ~n²/18, while T(n) = o(n²) (Ruzsa–Szemerédi).

## Proposition 2 (constructions; proved)
(a) T is nondecreasing (add an isolated vertex).
(b) T(a+b) ≥ T(a)+T(b) (disjoint union) and T(a+b−1) ≥ T(a)+T(b) (identify one vertex: no new triangle, since a triangle through the glued vertex would need an edge between the two parts).
(c) Windmill: T(n) ≥ ⌊(n−1)/2⌋. Loose cycle of k ≥ 4 triangles: T(2k) ≥ k.
(d) K3×K3 (rook graph, 9 vertices, 6 triangles, extremal at n = 9); gluing k copies in a chain gives T(8k+1) ≥ 6k.
(e) Ruzsa–Szemerédi/Behrend: for odd m and A ⊆ Z_m with no non-trivial solution of a+b = 2c, triples {(x,0),(x+a,1),(x+2a,2)} give T(3m) ≥ m|A| (A = {0,1}, m = 3 gives the 9-vertex extremal example). With Behrend sets this yields T(n) ≥ n²/exp(O(√log n)).

Combining (a),(b),(d) gives only 8 at n = 13, 14, while the truth is 10, 12, so the optimal graphs for n ≥ 11 are NOT these simple gluings (witness degree sequences have several degree-3 vertices).

## Observations (conjectural)
- C1 (confidence high for small n, false for large n): T(n) = U(n) holds "most of the time" for small n. It must fail infinitely often because U(n) ≍ n² and T(n) = o(n²).
- C2 (resolved positively, Dec 2026): T(15) = 15 = U(15) (attained by GQ(2, 2), complement of KG(6, 2); see Propositions 4 and 5).
- e(n,2) = n + T(n) is FALSE (n = 9: 19 vs 15).

## Known asymptotics (references)
- Ruzsa & Szemerédi (1978): e(n,r) = o(n²) for fixed r; Behrend-type lower bound n^{2−o(1)}.
- Fox (removal lemma): ≤ n²/exp(Ω(log* n)) (see Wikipedia "Ruzsa–Szemerédi problem").
- Mathlib: `ruzsaSzemerediNumberNat` (formal definition and the Behrend lower bound).

## Proposition 3 (Closed-neighborhood union domination & Independent-Set Amalgamation; proved, Dec 2026)
(a) **Closed-neighborhood union identity:** For every triangle {x, y, z} of a locally linear graph G,
  |N_G[x] U N_G[y] U N_G[z]| = 3 + 2*(d_x - 1) + 2*(d_y - 1) + 2*(d_z - 1) = 2*(d_x + d_y + d_z) - 3 <= n_pos,
where n_pos <= n is the number of vertices with d_v > 0. During backtrack search, every placed triangle {a, b, c} must satisfy |{a, b, c} U N_partial(a..c) U Compat(a..c)| >= 2*(d_a + d_b + d_c) - 3.

(b) **Independent-Set Amalgamation Theorem:** Let G_1 (on n_1 vertices with T_1 triangles and independence number alpha_1) and G_2 (on n_2 vertices with T_2 triangles and independence number alpha_2) be locally linear graphs. For any 0 <= m <= min(alpha_1, alpha_2), identifying an m-vertex independent set S_1 of G_1 with an m-vertex independent set S_2 of G_2 (as S = S_1 = S_2, with V(G_1) \ S and V(G_2) \ S disjoint) yields a locally linear graph G = G_1 U_S G_2 on n_1 + n_2 - m vertices with T_1 + T_2 triangles; hence
  T(n_1 + n_2 - m) >= T_1 + T_2.
Proof. Since S is independent in both G_1 and G_2, E(G_1) and E(G_2) are disjoint and every edge e of G has an endpoint x outside S. If e in E(G_1) with x in e \ S, then N_G(x) = N_{G_1}(x) subset V(G_1) and G[V(G_1)] = G_1, so e lies in the unique triangle of G_1 containing e and in no other triangle of G.

## Proposition 4 (Historical Dec 27, 2026 Milestone: Provenance of n = 0..25, Exact T(26..28), and Initial n = 29..35 Bounds — superseded at n = 29..35 by Proposition 5)
- **n = 0..14:** 0, 0, 0, 1, 1, 2, 2, 3, 4, 6, 6, 7, 9, 10, 12 (initial OEIS A400028 table, Alp Albayrak, Nov 2026).
- **n = 15..25:** 15, 15, 17, 18, 21, 22, 25, 27, 30, 32, 36 (published in OEIS A400028 rev 13 by Seiichi Manyama, Dec 17 2026; T(15) = T(16) = 15 also established in Nov 2026 via GQ(2, 2) = complement of KG(6, 2), settling C2 positively). Dual independent C11 solvers (`e600_ll_shard.c` and static-order `e600_verify_cleanroom.c`) independently re-prove exactness through n = 20 (`T(20) = 22`), and `a400028_exact_and_witnesses_20261226.json` supplies explicit machine-verified extremal witnesses attaining all 26 published values n = 0..25.
- **New exact values beyond OEIS A400028 rev 13 (n = 26, 27, 28):** The collinearity graph of the 27-point generalized quadrangle GQ(2, 4) (complement of the 27-vertex Schlafli graph) has 27 vertices, 135 edges, and 45 lines of size 3, attaining U(27) = 45 with equality and proving **T(27) = 45, e(27, 2) = 136**. Deleting one vertex removes 5 lines and attains U(26) = 40 with equality, proving **T(26) = 40, e(26, 2) = 121**. At n = 28, exhaustive 32-shard search across all 277,729 depth-15 subtrees of the 3 feasible degree partitions of (28, 46) traversed 16,997,838,640 nodes with zero solutions (`e600/certificates/wave1_gitlab_3250802981_full96_20261226.json`), proving (28, 46) UNSAT and establishing the post-GQ(2, 4) plateau **T(28) = 45, e(28, 2) = 136**.
- **Post-GQ(2, 4) frontier bounds (n = 28..35):** Using a 6-vertex independent set of GQ(2, 4) (half of a Schlafli double-six, alpha(GQ(2, 4)) = 6) with Proposition 3(b), together with Proposition 3(a) UNSAT certificates on (29, 51), (30, 53), (31, 58), (32, 60) and Higman's generalized-quadrangle bound t <= s^2 = 4 ruling out GQ(2, 5) at (33, 66):
  - T(28) = 45  (e(28, 2) = 136; U(28) = 46, (28, 46) UNSAT in 16,997,838,640 nodes)
  - 46 <= T(29) <= 48  (139 <= e(29, 2) <= 145; U(29) = 51, (29, 51), (29, 50), and (29, 49) UNSAT)
  - 47 <= T(30) <= 51  (142 <= e(30, 2) <= 154; U(30) = 53, (30, 53) and (30, 52) UNSAT)
  - 49 <= T(31) <= 57  (148 <= e(31, 2) <= 172; U(31) = 58)
  - 51 <= T(32) <= 59  (154 <= e(32, 2) <= 178; U(32) = 60)
  - 52 <= T(33) <= 65  (157 <= e(33, 2) <= 196; U(33) = 66, Higman 1975)
  - 54 <= T(34) <= 68  (163 <= e(34, 2) <= 205; U(34) = 68)
  - 57 <= T(35) <= 73  (172 <= e(35, 2) <= 220; U(35) = 73)

## Proposition 5 (Complete Dual-Solver Closure of n = 0..29, Post-GQ(2, 4) Lower-Bound Witnesses, and N(u)-R(u) Exact Integer Upper Bounds; Jan 1, 2027)

1. **Complete 30/30 Dual-or-Analytic Exact Closure of n = 0..29 (`OEIS A400028`):**
   - **n = 21..25 Dual Independent C11 Closure:** `(21, 26)`, `(22, 28)`, `(23, 31)`, `(24, 33)`, and `(25, 37)` are all proved `UNSAT` independently by both zero-shared-code C11 solvers (`e600_ll_shard.c` and `e600_verify_cleanroom.c`, certificates `e600/certificates/primary_dual_unsat_21_25_20270101.json` and `e600/certificates/cleanroom_dual_unsat_28_29_31_20261227.json`).
   - **n = 29 (`T(29) = 47`, `e(29, 2) = 142`) Full `64/64` Dual Independent C11 Closure:** Alongside the explicit 47-triangle `GQ(2, 4)` 4-line excision witness (141 edges, 0 extra triangles) and primary `e600_ll_shard.c` `48/48`-shard `UNSAT` certificate (`98,316 / 98,316` subtrees, `1,106,336,583,884` nodes), the zero-shared-code stateless 2-hop bitmask solver `e600_verify_cleanroom.c` completed all `64/64` shards of `(29, 48)` (`416,107 / 416,107` `split_depth=5` frontier subtrees, `13,042,234,409,903` nodes, `frontier_fnv1a64 = f433a47adc3e7423`, `0` SAT; GitLab pipelines `3251808206`, `3252364570`, `3271906554`). Every single term `a(0..29)` (`30/30`) is now either `ANALYTIC` or `DUAL_INDEPENDENT_C11_UNSAT` (`0` single-solver terms).

2. **Improved Post-GQ(2, 4) Lower-Bound Witnesses (`n = 33, 34, 35`):**
   Explicit locally linear graphs found via bitmask LNS/orbit search (`a400028_exact_and_witnesses_20261226.json`) establish:
   - **T(33) >= 60** (`e(33, 2) >= 181`, degree distribution `6^15 5^18`)
   - **T(34) >= 62** (`e(34, 2) >= 187`, degree distribution `6^17 5^16 4^1`)
   - **T(35) >= 67** (`e(35, 2) >= 202`, degree distribution `7^1 6^24 5^10`)

3. **N(u)-R(u) Coupled Link-Flow Exact Integer Upper-Bound Theorem (`e600/verify_nr_exact_z3_bounds.py`):**
   For any vertex `u` of triangle-degree `d_u` in a locally linear graph `G`, `G[N(u)]` is an induced matching of `d_u` edges (`d_u K_2`), so zero non-`u` triangles have 2 or 3 vertices in `N(u)`. Letting `R_+(u) = V_+ \ ({u} U N(u))` (`m_+ = n_pos - 1 - 2*d_u`) and `L(u) = sum_{x in N(u)} (d_x - 1)`, the induced subgraph `H = G[R_+(u)]` has `T_R = T - d_u - L(u) >= 0` triangles and `e_R = 3*(T - d_u) - 2*L(u) <= m_+*(m_+ - 1)/2` edges, satisfies Rademacher's threshold (`e_R > floor(m_+^2 / 4) => T_R >= floor(m_+ / 2)`), and each `z in R_+(u)` of triangle-degree `k` and `N(u)`-cross-degree `0 <= a_z <= min(k, d_u)` has `deg_H(z) = 2*k - a_z <= m_+ - 1`, `sum a_z = 2*L(u)`, and Goodman/Moon-Moser `sum (2*k - a_z)^2 <= m_+*e_R + 3*T_R`. Coupling per-degree `[L_min(k), L_max(k)]` bounds with global integer triangle-type variables `y_{a,b,c} in Z_{>= 0}` (`a + b + c <= floor((n_pos + 3)/2)`) in exact integer Z3 (`z3-5.5.0`, verified `36/36` SAT on all real witnesses) proves zero surviving degree sequences for `(30, 51)`, `(31, 56)`, and `(35, 73..71)`, establishing:
   - **48 <= T(30) <= 50** (`145 <= e(30, 2) <= 151`; only 6 degree multisets `6^k 5^(30-2k) 4^k`, `k in {0,4,5,6,7,8}`, survive at `T = 50`)
   - **51 <= T(31) <= 55** (`154 <= e(31, 2) <= 166`; only `6^10 5^21` survives at `T = 55`)
   - **55 <= T(32) <= 59** (`166 <= e(32, 2) <= 178`)
   - **60 <= T(33) <= 65** (`181 <= e(33, 2) <= 196`)
   - **62 <= T(34) <= 68** (`187 <= e(34, 2) <= 205`)
   - **67 <= T(35) <= 70** (`202 <= e(35, 2) <= 211`)

4. **Second-Order Configuration-Coupled N(u)-R(u) Integer Z3 Refinement (`e600/verify_nr_second_order_z3_bounds.py`):**
   Introducing degree-typed cross-triangle variables `c_{d,(k1,k2)}` (`d + k1 + k2 <= s_max`), internal `R_+(u)`-triangle
   variables `h_{k1,k2,k3}` (`k1 + k2 + k3 <= s_max`), exact internal-triangle incidence balance
   `sum_a (k - a)*r_{k,a} == sum_t m_k(t)*h_t`, matching-pair cross-capacities `pairs_with_d * r_k`, and global
   vertex-configuration coupling `w_{du,c} <-> y_{t1,t2,t3}` (0% false pruning across all 36 entries `n = 0..35`)
   eliminates `6^19 5^11 4^2` on `(32, 59)`, leaving `6^18 5^13 4^1` as the unique surviving degree partition at `T = 59`.
