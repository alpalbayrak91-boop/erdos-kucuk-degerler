# Erdos Problem #614 — Exact k = 4 Slice, Literature Synthesis & Near-Diagonal Regime

## Problem Definition & Tang–Ma Finite-Family Turan Reduction

For Erdos Problem #614 ([erdosproblems.com/614](https://www.erdosproblems.com/614), Faudree, Rousseau, & Schelp 1997; Google DeepMind [`FormalConjectures/ErdosProblems/614.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/614.lean), blob `da12fd2af74564a28d6c29e535af2203557c049c`), `f(n, k)` is the minimum number of edges in an `n`-vertex simple graph `G` such that every induced subgraph on `k + 2` vertices has maximum degree at least `k`.

For `k = 4` (6-vertex subsets `S`), complement degree duality gives:

`Delta(G[S]) + delta(G_bar[S]) = 5`

Therefore `Delta(G[S]) >= 4` holds for every 6-subset `S` if and only if `delta(G_bar[S]) <= 1` for every 6-subset `S`. As formulated in general by **Quanyu Tang and Jie Ma** (7 Jan 2026 note on the `erdosproblems.com/614` discussion thread; independently cross-checked in [`erdosproblemaday.com/day/614-induced-min-degree-turan`](https://erdosproblemaday.com/day/614-induced-min-degree-turan) on 27 Jul 2026), because the forbidden induced subgraphs in `H = G_bar` have order `k + 2 = 6` matching the window size, avoiding induced `6`-vertex subgraphs with `delta >= 2` is equivalent to avoiding ordinary (non-induced) copies of the finite edge-minimal family `F_4`:

`f(n, 4) = C(n, 2) - g(n, 4)`, where `g(n, 4) = ex(n, F_4)`.

## Prior Art: Fixed-k Asymptotics vs. ERSS (1996) / Pikhurko–Thomason (2002) Near-Diagonal Regime

1. **Fixed-`k` Asymptotic Order (`k = 4`)**: Because `C_6` belongs to `F_4`, the Bondy–Simonovits even-cycle theorem gives `g(n, 4) = O(n^{4/3})`, while bipartite incidence graphs of generalized quadrangles (girth `8 > 6`) avoid every member of `F_4` simultaneously (`2K_3` and `C_3 vee_1 C_4` have triangles; `C_6`, `Theta(2,2,3)`, and `K_{2,4}` have girth `<= 6`), pinning the exact asymptotic order `f(n, 4) = C(n, 2) - Theta(n^{4/3})`.
2. **Near-Diagonal Split-Graph Regime (`ERSS 1996` and `Pikhurko–Thomason 2002`)**: Setting `l = n - k - 2`, `f(n, k) = q(k; 2; l)` was studied by **Erdos, Reid, Schelp, and Staton** (*Discrete Mathematics* 158, 1996), who established the split-graph upper bound `F_0(n, k) = (l + 1)*k + C(l + 1, 2)` via `G_0 = (K_{l+1} vee K_bar_k) U K_1` (complement `H_0 = K_{k+1} + (l + 1)` leaves) and conjectured global equality for `k >= l + 2`. **Pikhurko and Thomason** (*Discrete Mathematics* 248, 2002, pp. 125–141, *"Disjoint subgraphs of large maximum degree"*) disproved the ERSS conjecture for `n > 2k + 2` and extended exact equality `f(n, k) = F_0(n, k)` to `11k >= 8n - 14`.
3. **Exact Crossover at `k = 4`**: For `k = 4`, the Pikhurko–Thomason guarantee `8n <= 58` covers `n in {6, 7}`; `f(8, 4) = F_0(8, 4) = 15` still holds at `n = 8 = 2k`, and the split graph strictly fails starting at `n = 9 = 2k + 1`, where `K_5 --bridge-- C_4` (`15` complement edges) beats `K_5 + 4` leaves (`14` edges) to achieve `f(9, 4) = 21 < F_0(9, 4) = 22`.

## Exhaustive Classification of the Minimal Forbidden Family `F_4`

Across all `2^15 = 32,768` labeled 6-vertex graphs, `12,068` satisfy `delta >= 2` and `445` are edge-minimal (satisfying the universal criterion that every edge has at least one degree-2 endpoint across all `12,068` cases), forming **5 isomorphism classes**:

| Class | Edges | Degree Sequence | Connected | Labeled Copies |
| --- | ---: | --- | --- | ---: |
| `2K_3` | 6 | `[2,2,2,2,2,2]` | No | 10 |
| `C_6` | 6 | `[2,2,2,2,2,2]` | Yes | 60 |
| `C_3 vee_1 C_4` | 7 | `[2,2,2,2,2,4]` | Yes | 180 |
| `Theta(2,2,3)` | 7 | `[2,2,2,2,3,3]` | Yes | 180 |
| `K_{2,4}` | 8 | `[2,2,2,2,4,4]` | Yes | 15 |

## Exact Values (`n = 1..14`), ERSS Split-Graph Gap Table, and `n = 15` Frontier

| `n` | `g(n, 4) = ex(n, F_4)` | `f(n, 4) = C(n, 2) - g(n, 4)` | `F_0(n, 4)` (ERSS 1996) | Gap `F_0 - f` | Extremal Complement Structure (`H_n = G_bar`) | Verification |
| ---: | ---: | ---: | ---: | ---: | --- | --- |
| 1..5 | `0, 1, 3, 6, 10` | `0, 0, 0, 0, 0` | — | — | `K_n` | Trivial (`n < 6`) |
| 6 | **11** | **4** | 4 | 0 | `K_5` + 1 leaf | Zero-dep Python BnB + C++17 + SAT + Lean `decide` |
| 7 | **12** | **9** | 9 | 0 | `K_5` + 2 leaves | Zero-dep Python BnB + C++17 + SAT + Lean `decide` |
| 8 | **13** | **15** | 15 | 0 | `K_5` + 3 leaves | Zero-dep Python BnB + C++17 + SAT + Lean `decide` |
| 9 | **15** | **21** | 22 | 1 | `K_5` —bridge— `C_4` | Zero-dep Python BnB + C++17 + SAT + Lean `decide` |
| 10 | **17** | **28** | 30 | 2 | `K_5` —bridge— `K_{2,3}` | Zero-dep Python BnB + C++17 + SAT + Lean `decide` |
| 11 | **18** | **37** | 39 | 2 | `K_5` —bridge— (`K_{2,3}` + leaf) | Zero-dep Python BnB (`m=19` UNSAT) + C++17 + CaDiCaL195 + Glucose42 + Lean `decide` witness |
| 12 | **20** | **46** | 49 | 3 | `K_5` + bridged `K_{2,3}` extension (20e) | Zero-dep Python BnB (`--max-n 12`, `m=21` UNSAT) + C++17 + CaDiCaL195 + Z3 + Lean `decide` witness |
| 13 | **22** | **56** | 60 | 4 | `K_5` + partial 2-blade `K_{2,3}` windmill (22e) | C++17 BnB (`m=23` UNSAT) + CaDiCaL195 + Z3 + Lean `decide` witness |
| 14 | **24** | **67** | 72 | 5 | `K_5` + 2 disjoint apex bridges + `W_2(K_{2,3})` (24e) | CaDiCaL195 lazy CDCL (`m=25` UNSAT) + Python/Lean `decide` witness |
| 15 | `25 .. 26` | `79 .. 80` | 85 | `5 .. 6` | `H_14` + hub leaf (25e witness; `m=26` open only on `Delta in {4, 5}`) | 25e witness verified over all `5,005` 6-subsets; double-counting `13*g(15,4) <= 15*24` gives `g <= 27`, SAT `Delta >= 6` gives `g <= 26` |

Note on Lean 4 verification boundaries:
- `Erdos614K4TuransReduction.lean` proves 7 universal structural theorems **without `decide`** (complement degree sum, 6-vertex duality iff, edge-deletion monotonicity, bridge-gluing 6-subset split, triangle-free triple degree bound, `K_{2,4}`-free codegree bound, and ERSS split-graph gap transfer) and verifies finite concrete witnesses `H_6..H_13` (`11, 12, 13, 15, 17, 18, 20, 22` edges) **via `decide`**.
- `Erdos614K4N12_14DoubleCounting20261219.lean` proves universal vertex-deletion double-counting `(n - 2)*e <= n*M` and tightened arithmetic corollaries **with zero `decide` tactics** (including `g(12,4) <= 20 => g(13,4) <= 23, f(13,4) >= 55`, `g(13,4) <= 22 => g(14,4) <= 25, f(14,4) >= 66`, and `g(14,4) <= 24 => g(15,4) <= 27, f(15,4) >= 78`).

## OEIS & `teorth/erdosproblems` Audit (2026-12-20)

- Upstream [`teorth/erdosproblems`](https://github.com/teorth/erdosproblems) links three OEIS sequences to Problem #614:
  - [`A400809`](https://oeis.org/A400809): `f(n, 2)` (`k = 2`, 4-vertex subsets with `Delta >= 2`, PR #722),
  - [`A400627`](https://oeis.org/A400627): `f(n, 3)` (`k = 3`, 5-vertex subsets with `Delta >= 3`, PR #722),
  - [`A400628`](https://oeis.org/A400628): `g(n, 3) = ex(n; {C_5, K_{2,3}, butterfly}) = C(n, 2) - A400627(n)` (`k = 3` complement Turan sequence, PR #734).
- Neither `g(n, 4) = 0, 1, 3, 6, 10, 11, 12, 13, 15, 17, 18, 20, 22, 24` nor `f(n, 4) = 0, 0, 0, 0, 0, 4, 9, 15, 21, 28, 37, 46, 56, 67` (nor their `n >= 6` slices) appears in the local OEIS `2026-01` dump (`392,167` sequences) or on live `oeis.org` / `teorth/erdosproblems` as of `2026-12-20`.

## Reproduction (`python3 -O` Fail-Closed)

```bash
python3 -O k4_erdos614_k4/verify_erdos614_k4.py
python3 -O k4_erdos614_k4/verify_erdos614_k4.py --max-n 12
python3 -O -m unittest tests/test_erdos614_k4_and_openalex_assert_repair.py -v
lean k4_erdos614_k4/Erdos614K4TuransReduction.lean
lean k4_erdos614_k4/Erdos614K4N12_14DoubleCounting20261219.lean
```
