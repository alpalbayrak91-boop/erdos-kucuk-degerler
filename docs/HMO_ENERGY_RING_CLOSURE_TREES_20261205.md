# Hückel Molecular Orbital (HMO) Graph Energy Ring-Closure Paradox on Unlabeled Trees ($n = 3 \dots 16$)

- **Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Date:** 2026-12-05
- **Package / Topic:** `SAAT-hortazork-202612051305` | `KONU-10-DISIPLINLERARASI-BILIM` | `is_id=IS-KESIF-01`
- **Cost:** 0.0000 USD

## 1. Interdisciplinary Problem & Mechanism
In Hückel Molecular Orbital (HMO) theory (Gutman 1978), the total $\pi$-electron energy of a conjugated hydrocarbon graph $G$ is the graph energy $E(G) = \sum_{i=1}^n |\lambda_i(A(G))|$. Adding a single chord $e = uv \notin E(T)$ to an acyclic tree $T$ models intramolecular cyclization into a monocyclic graph $T + e$. Counterintuitively (Day & So, *ELA* 16, 2007; *LAA* 428, 2008; *MATCH* 93(3), 2025, pp. 725–734), adding a bond can strictly **decrease** total $\pi$-electron energy ($E(T+e) < E(T)$), the graph-theoretic signature of anti-aromatic destabilization (starting at $P_4 \to C_4$, cyclobutadiene: $E(C_4) = 4 < 2\sqrt{5} = E(P_4)$).

## 2. Exact Census on All 32,506 Unlabeled Trees ($n = 3 \dots 16$)

| $n$ | $T(n)$ (A000055) | $P_{\text{HMO}}(n)$ | $M_{\text{HMO}}(n)$ | $C_{\text{HMO}}(n)$ | $P^{\Delta\le 3}(n)/T^{\Delta\le 3}(n)$ | $P^{\Delta\le 4}(n)/T^{\Delta\le 4}(n)$ | $\min|\Delta E|$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 0 | 1 | 0 | 0/1 | 0/1 | 1.17e+00 |
| 4 | 2 | 1 | 1 | 1 | 1/2 | 1/2 | 4.72e-01 |
| 5 | 3 | 0 | 3 | 0 | 0/2 | 0/3 | 1.32e-01 |
| 6 | 6 | 2 | 4 | 4 | 2/4 | 2/5 | 1.69e-01 |
| 7 | 11 | 2 | 9 | 2 | 2/6 | 2/9 | 6.53e-02 |
| 8 | 23 | 7 | 16 | 17 | 4/11 | 7/18 | 9.47e-02 |
| 9 | 47 | 13 | 34 | 20 | 8/18 | 11/35 | 1.83e-02 |
| 10 | 106 | 38 | 68 | 90 | 18/37 | 33/75 | 1.29e-03 |
| 11 | 235 | 88 | 147 | 166 | 36/66 | 70/159 | 4.40e-03 |
| 12 | 551 | 225 | 326 | 529 | 71/135 | 172/355 | 2.06e-04 |
| 13 | 1301 | 566 | 735 | 1211 | 160/265 | 403/802 | 1.19e-04 |
| 14 | 3159 | 1470 | 1689 | 3523 | 341/552 | 1009/1858 | 2.47e-04 |
| 15 | 7741 | 3801 | 3940 | 8877 | 729/1132 | 2458/4347 | 6.68e-05 |
| 16 | 19320 | 10015 | 9305 | 24749 | 1657/2410 | 6169/10359 | 2.43e-06 |

### Key Structural Findings
1. **100% $L = 4$ Exclusivity ($n \le 16$):** Across all 32,506 unlabeled trees ($n = 3 \dots 16$) and all 39,189 energy-decreasing chords, **every single one has cycle length $L = 4$** (0 cases for $L = 3, 5, 6, 7, 8, \dots, 16$). By Coulson-Sachs, $L \not\equiv 0 \pmod 4$ is strictly impossible for all trees.
2. **50% Phase Transitions:** Anti-aromatic trees cross 50% of all trees at **$n = 16$** ($10015/19320 = 51.84\%$), of $\text{sp}^2$ conjugated hydrocarbon trees ($\Delta \le 3$) at **$n = 11$** ($36/66 = 54.55\%$), and of alkane trees ($\Delta \le 4$) at **$n = 13$** ($403/802 = 50.25\%$). 
3. **50-Digit Certification:** All 10 chords with $|\Delta E| < 10^{-4}$ across $n = 3 \dots 16$ were audited to 50 decimal digits via `mpmath.eigsy` (closest positive `+2.426971308896623e-6`, closest negative `-1.03746938487145e-5`; **0 sign flips**).
4. **Topological Pre-Filter Gate:** Combined Coulson-Sachs ($L \not\equiv 0 \pmod 4$) + MATCH-2025 Theorem 2 (internal pendant on the $u$–$v$ path) prunes **653,741 / 877,349 (74.51%)** of all $4k$-chords in $O(n)$ pure integer topology with **0 violations** out of 39,189 paradoxical chords.

## 3. Lean 4 Formal Proofs (`formal/HmoEnergyRingClosureSoundness.lean`)
Compiled with Lean 4 + Mathlib (`exit_code=0`, 8 theorems, standard axioms `[propext, Classical.choice, Quot.sound]` only, zero `sorry`):
- `star_cubic_eval_at_barrier`, `star_cubic_barrier_pos`, `star_energy_strictly_increases_all_n`, `star_n3_triangle_energy_increases`: Infinite-family proof that EVERY star $K_{1, n-1}$ ($n \ge 3$) strictly increases graph energy under any chord addition.
- `cyclobutadiene_antiaromatic_energy_drop`: $E(C_4) = 4 < 2\sqrt{5} = E(P_4)$.
- `coulson_aromatic_4k2_strict_increase`, `coulson_odd_cycle_quadrature_strict_increase`, `coulson_negative_requires_4k_sign`: Pointwise Coulson-Sachs positivity for all $(4k+2)$-cycles and odd cycles.

## 4. Negative Findings
1. **Odd-Path Monotonicity Breaks at $P_{11}$:** Although $P_3, P_5, P_7, P_9$ are all energy-monotone, $P_{11} + (0, 3)$ yields $\Delta E = -0.004403 < 0$ (and $P_{13}, P_{15}$ also admit 2 paradoxical $L=4$ chords).
2. **$L = 8$ Destabilization Not Found:** Even on $P_8$ augmented with $k = 40$ $P_2$-bouquets at both endpoints (168 vertices), $\Delta E$ remains strictly positive ($+0.036908 > 0$).

## 5. OEIS Candidate Drafts (0 hits in OEIS 2026-01 dump & web search, 2026-12-05)
- `OEIS_ADAY: 0,1,0,2,2,7,13,38,88,225,566,1470,3801,10015 | Number of unlabeled trees on n >= 3 vertices admitting a single-chord ring closure that strictly decreases graph energy E(T+e) < E(T) | erdos-kucuk-degerler/tools/hmo_energy_ring_closure_trees.py`
- `OEIS_ADAY: 1,1,3,4,9,16,34,68,147,326,735,1689,3940,9305 | Number of unlabeled trees on n >= 3 vertices that are graph-energy-monotone under all single-chord additions E(T+e) >= E(T) | erdos-kucuk-degerler/tools/hmo_energy_ring_closure_trees.py`
- `OEIS_ADAY: 0,1,0,4,2,17,20,90,166,529,1211,3523,8877,24749 | Total number of energy-decreasing single-chord ring closures summed over all unlabeled trees on n >= 3 vertices | erdos-kucuk-degerler/tools/hmo_energy_ring_closure_trees.py`
- `OEIS_ADAY: 0,1,0,2,2,4,8,18,36,71,160,341,729,1657 | Number of unlabeled conjugated hydrocarbon trees (max degree <= 3) on n >= 3 vertices admitting an energy-decreasing single-chord ring closure | erdos-kucuk-degerler/tools/hmo_energy_ring_closure_trees.py`

## 6. References
- J. Day, W. So, *Singular value inequality and graph energy change*, Electron. J. Linear Algebra 16 (2007), 291–299.
- J. Day, W. So, *Graph energy change due to edge deletion*, Linear Algebra Appl. 428 (2008), 2070–2078.
- *Energy Change of Graphs Due to Edge Addition*, MATCH Commun. Math. Comput. Chem. 93(3) (2025), 725–734. https://match.pmf.kg.ac.rs/electronic_versions/Match93/n3/match93n3_725-734.pdf
- K. Afrasyab, *Edge-addition monotonicity of positive p-energy fails for every p >= 1*, arXiv:2609.13476v1 (11 Sep 2026). https://arxiv.org/html/2609.13476v1
- *A Proof of a Conjecture on Positive and Negative Square Energies of Unicyclic Graphs*, arXiv:2605.24668v1 (23 May 2026). https://arxiv.org/html/2605.24668v1
