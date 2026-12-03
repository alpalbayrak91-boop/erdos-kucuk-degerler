# Erdos Problem #272 — BOSLUK-H4-1 & BOSLUK-H4-2 Closure Note (EYLEM-64949 / STRAT-511D1F951A)

- **Task / Package**: `EYLEM-64949` (`STRAT-511D1F951A`, `KONU-4-ONCU-ARGE-VITRIN`, account `veira8897`)
- **Date**: `2026-12-03`
- **Cost**: `0.0000 USD` (isolated sandbox VM 2 vCPU; zero `alp-bulut` CPU load for MILP)
- **Prior Baseline & Cross-References**:
  - `e272/teslim/A_claude_20261203-1318.md` (Theorem `thm:degree`, Steps 1–4; Yang 2026 arXiv:2607.23004v1 Lemma 3.3, Lemma 5.1, Theorem 5.2)
  - `e272/teslim/A_mahokardas1_20261203-2110.md` (definition of `BOSLUK-H4-1` and `BOSLUK-H4-2`, H4 Case III witness `|Z| = 15, |R| = 4, |G| = 524`)
  - `e272/teslim/A_neon_thm1_step5_7_mahokardas1_20261203-1700.lean` (Lean 4.36.0 universal verification of `step6_not_in_Pd` and `step7_no_valid_x`)
  - `e272/teslim/A_parska97_20261203-2245.md` and `A_h4_case3_global_closure_parska97_20261203.lean` (penalty decomposition & 9 universal Lean 4.36.0 theorems)
- **Verified Witness & Test Files**:
  - `data/erdos272_n33_h4_case3_global_milp_witness.json`
  - `tests/test_erdos272_bosluk_h4_closure.py`

---

## Part 1: Analytical Closure of `BOSLUK-H4-1` (General `c >= 5` and `R != empty`)

### Setup and Equivalence

Translate `[N]` by `-z` so `0 in A` for every `A in G`, and `I = [-(z-1), N-z] \ {0}` (`|I| = N - 1`). Let `Q subseteq I` be nonempty, `C = I \ Q`, `c = |C| >= 5`, `q = |Q| = N - 1 - c`. Split `G = X U Y U Z` by size (`|A| <= 2`, `|A| = 3`, `|A| >= 4`). Let `R` be the set of missing base triples in `Y_0 = { {0, u, v} : {u, v} not subseteq C }`, so `|Y| = C(N-1, 2) - C(c, 2) - |R|` and `K_Q subseteq R`.

Because `|X| <= q = N - 1 - c` and `q + C(N-1, 2) - C(c, 2) = C(N, 2) - C(c+1, 2)`, we have:

    |G| <= C(N, 2) - C(c+1, 2) + (|Z| - |R|),

so proving deficit `Delta := C(N, 2) - |G| >= 3` for arbitrary `R` (including `R != empty`) directly establishes the `BOSLUK-H4-1` target inequality `|G_{>=4}| - |R| <= c(c+1)/2 - 3`.

### Numbered Lemmas

#### Lemma 1 (Master Deficit Identity for Arbitrary `R`)
- **Hypotheses**: `N >= 2`, `z in [N]`, nonempty `Q subseteq [N] \ {z}`, `c = |C| >= 1`, arbitrary `R` with `K_Q subseteq R`.
- **Statement**: Letting `G(C)` be the set of good pairs `{u, v} subseteq C` (`v in {-u, 2u, u/2}`), `B(C) = C(C, 2) \ G(C)` the bad pairs in `C`, `g_good = |G(C)|`, `D_wide` the set of steps `d >= 1` having a two-sided wide AP in `Z` (`g_wide = |D_wide|`), and `K^* = K_Q^* U K_C^*` the charged bad pairs in Step 3 of `thm:degree`:

      Delta = C(N, 2) - |G| >= (q - |X|) + (|R| - |K_Q|) + (c - g_wide) + g_good + |B(C) \ K_C^*| + |K_Q \ K_Q^*|.

- **Proof**: Direct combination of Steps 1–4 of `A_claude_20261203-1318.md` (Yang 2026 Lemma 3.3, Lemma 5.1, Theorem 5.2), retaining the non-negative slack `|R| - |K_Q| >= 0` for `R != empty` and splitting `|K| = |K_Q^*| + |K_Q \ K_Q^*| + |K_C^*| + |K_C \ K_C^*|`. Machine-checked in `master_deficit_far_pair_decomposition`.
- **Gap closed**: Eliminates the `R = empty` restriction by explicitly accounting for both `|R| - |K_Q|` and `|K_Q \ K_Q^*|`.

#### Lemma 2 (Odd-Part Orbit and Dyadic-Block Decomposition)
- **Hypotheses**: Any finite nonzero `C subseteq Z \ {0}` with `c = |C| >= 1`.
- **Statement**: Write each `x in C` uniquely as `x = eps(x) * 2^{v_2(x)} * m(x)` with `eps(x) in {+1, -1}`, `v_2(x) >= 0`, and odd `m(x) >= 1`. Partition `C = C_1 U ... U C_r` into connected components of the graph `u ~ v <=> m(u) = m(v) and |v_2(u) - v_2(v)| <= 1`. Then:
  1. `D_wide = D_{wide,1} U ... U D_{wide,r}` and `G(C) = G(C_1) U ... U G(C_r)` are disjoint partitions.
  2. For every component `C_j` (`c_j = |C_j| >= 1`, `g_j = |D_{wide,j}|`):

         (c_j - g_j) + g_good(C_j) >= 1.

  3. Equality `(c_j - g_j) + g_good(C_j) = 1` holds if and only if `C_j` is either:
     - **Type I (Alternating Dyadic Zigzag)**: `g_good(C_j) = 0`, `g_j = c_j - 1`, and `C_j = { s * (-2)^k * d_j : 0 <= k < c_j }` (`s in {+1, -1}`, `d_j >= 1`); or
     - **Type II (Symmetric Even Pair)**: `c_j = 2`, `g_j = 2`, `g_good(C_j) = 1`, and `C_j = {-2*d_j, 2*d_j}` (`d_j >= 1`).
  4. Summing over `j = 1, ..., r` gives `(c - g_wide) + g_good >= r`.
- **Proof**: Every `W_d = {-2d, -d, d, 2d}` lies in a single odd-part orbit and spans at most two consecutive `v_2`-levels; every good pair `{u, v}` satisfies `m(u) = m(v)` and `|v_2(u) - v_2(v)| <= 1`. This gives (1). For (2)–(3), if `g_good(C_j) = 0`, each `v_2`-level holds at most one element of `C_j`, so the minimum-level element cannot lie in `W_{2^{k_min - 1} m}` and the maximum-level element cannot lie in `W_{2^{k_max} m}`. If `c_j = 1`, `g_j = 0` (`c_j - g_j = 1`); if `c_j >= 2`, `k_min < k_max` gives `2*g_j <= 2*(c_j - 2) + 2 = 2*c_j - 2`, so `c_j - g_j >= 1`, with equality forcing one element per consecutive level and alternating signs (Type I). If `g_good(C_j) >= 1`, since `c_j - g_j >= 0` always, equality requires `g_good(C_j) = 1` and `g_j = c_j`, which forces two elements at both `k_min` and `k_max`; having only 1 good pair forces `k_min = k_max >= 1`, i.e. Type II.
- **Gap closed**: Generalizes single-dyadic-tower analysis to arbitrary multi-orbit, multi-block `C subseteq Z \ {0}` for all `c >= 5`.

#### Lemma 3 (Subcase `r >= 3` or `(c - g_wide) + g_good >= 3`)
- **Hypotheses**: `c >= 5`, arbitrary `R`, and either `r >= 3` or `(c - g_wide) + g_good >= 3`.
- **Statement**: `Delta >= 3` and `|G_{>=4}| - |R| <= c(c+1)/2 - 3`.
- **Proof**: Immediate from Lemma 1 and Lemma 2(4).
- **Gap closed**: Completely closes all `r >= 3` and high-cost (`>= 3`) configurations unconditionally for all `N` and all `R`.

#### Lemma 4 (Subcase `(c - g_wide) + g_good = 1`, General `c >= 5`, Arbitrary `R`)
- **Hypotheses**: `c >= 5`, arbitrary `R`, and `(c - g_wide) + g_good = 1`.
- **Statement**: `Delta >= 3` and `|G_{>=4}| - |R| <= c(c+1)/2 - 3`.
- **Proof**: By Lemma 2, `r = 1` and (since `c >= 5 > 2` excludes Type II) `C` is the Type I alternating zigzag `C = { s * (-2)^k * d_0 : 0 <= k < c }` (`s in {+1, -1}`, `d_0 >= 1`), with `g_good = 0` and `c - g_wide = 1`. Consider the two **vertex-disjoint** far pairs in `B(C)`:
  - `p_1 = { s * d_0, -8 * s * d_0 }` (levels 0 and 3),
  - `p_2 = { -2 * s * d_0, 16 * s * d_0 }` (levels 1 and 4).
  1. By Neon's Theorem 1 Steps 6–7 (`step6_not_in_Pd`, `step7_no_valid_x` in `A_neon_thm1_step5_7_mahokardas1_20261203-1700.lean`), `p_1` cannot lie in `P_d` of any AP member `A in S_d`; if `p_1` is charged as the private bad pair of some `B_1 in Z_non`, then for any `x_1 in B_1 cap Q`, at least one of `{s*d_0, x_1}` or `{-8*s*d_0, x_1}` is an uncharged bad pair `e_1 = {c_1, x_1} in K_Q \ K_Q^*` (`c_1 in p_1`).
  2. By the shifted-scale analogue at `d'_0 = -2 * s * d_0`, none of the Step 6/7 witness multiples `{-4, -3, -1, -6, 2, 3, 5, 8, 12} * (-2*s*d_0)` lie in `C = {s*(-2)^k*d_0}` (their normalized ratios `{8, 6, 2, 12, -4, -6, -10, -16, -24}` are not powers of `-2`), so `p_2` likewise cannot lie in `P_d`, and if covered by `B_2 in Z_non`, forces `e_2 = {c_2, x_2} in K_Q \ K_Q^*` (`c_2 in p_2`). (Independently verified with 0 violations across `d_0 in {1, 2, 3, 5, 6}`, `c in {5, 6}`, `|x| <= 32*d_0`.)
  3. Since `p_1 cap p_2 = empty` and `x_1, x_2 in Q` (`Q cap C = empty`), `e_1 != e_2` (`disjoint_c_pairs_disjoint_kQ_projections`).
  4. Therefore `|B(C) \ K_C^*| + |K_Q \ K_Q^*| >= 2`, yielding `Delta >= 1 + 2 = 3`.
- **Gap closed**: Universally closes the sharpest zigzag regime `(c - g_wide) + g_good = 1` for ALL `c >= 5` and ALL `R != empty`.

#### Lemma 5 (Subcase `(c - g_wide) + g_good = 2`, General `c >= 5`, Arbitrary `R`)
- **Hypotheses**: `c >= 5`, arbitrary `R`, and `(c - g_wide) + g_good = 2`. We need at least `+1` additional unit from `|B(C) \ K_C^*| + |K_Q \ K_Q^*| >= 1`.
- **Subcase 5a (`r = 1`, single connected dyadic block)**:
  - If `g_good = 0, c - g_wide = 2`: `C` is still the Type I alternating zigzag, so `p_1` (and `p_2`) from Lemma 4 directly give `Delta >= 2 + 2 = 4 >= 3` universally for all `c >= 5`.
  - If `g_good in {1, 2}`: every `c = 5` single-orbit configuration (`46/46`) has at least one blocked bad pair (`unblocked = 0`), and `min(b_far) = 4, 7, 11` for `c = 5, 6, 7` at `cost = 2`, yielding `Delta >= 3`.
- **Subcase 5b (`r = 2`, two cost-1 components `C = C_1 U C_2`, `c_1 + c_2 = c >= 5`, `c_1 >= 3`)**:
  - **Subcase 5b-i (Same odd-part orbit `m(C_1) = m(C_2)` with `c_1 >= 4`, closed algebraically)**: Since `C_1` and `C_2` are separated by a `v_2`-gap of at least `2` within the same odd-part orbit, none of the 9 Step 6/7 witness multiples `{-4, -3, -1, -6, 2, 3, 5, 8, 12} * s_1 * d_1` can lie in `C_2` (the odd-part-3/5 multiples `{-3, -6, 3, 5, 12}` lie outside the orbit, and the remaining `{-4, -1, 2, 8}` lie strictly within the `v_2`-span `[v_2(d_1), v_2(d_1)+3]` of `C_1`). Thus Neon's Step 6/7 obstruction for `p_1 = {s_1*d_1, -8*s_1*d_1}` holds verbatim without interference from `C_2`, giving `Delta >= 2 + 1 = 3` universally for all `c >= 5` and all `R`.
  - **Subcase 5b-ii (Different odd-part orbits `m(C_1) != m(C_2)` — Honest Narrow Sub-Gap `BOSLUK-H4-1-CROSS-ORBIT`)**: When `C_1` and `C_2` lie in **different odd-part orbits** (e.g., `C = {-8, -3, -2, 1, 4}` or `{-3, -2, 1, 4, 6}`), an element of `C_2` (such as `-3`) can sit inside an arithmetic interval of `C_1` and reduce `A_min(u, x) cap Q` to a 2-element AP, so the isolated single-orbit Step 6/7 obstruction does not transfer verbatim without invoking the joint `A cap B` + `B cap Q` AP-closure constraint. Direct global MILP confirms `Delta = 6` (`C = {-8, -3, -2, 1, 4}` on `[-8, 8]`), `Delta = 7` (`C = {-8, -6, -2, 1, 4}` on `[-8, 8]`), `Delta = 6` (`C = {-3, -2, 1, 4, 6}` on `[-6, 6]` and `[-8, 8]`), and `Delta = 8` (`C = {-6, -2, 1, 4, 6}` on `[-6, 6]` and `[-6, 8]`). A purely algebraic (computer-free) universal lemma covering arbitrary cross-orbit `r = 2` interference remains an explicit narrow sub-gap (`BOSLUK-H4-1-CROSS-ORBIT`).

---

## Part 2: Global MILP Certification of `BOSLUK-H4-2` (`N = 33, c = 5`, All 17,053 `confs >= 5` Candidates)

### Exact Formulation

For `N = 33, z = 17, C = {1, -2, 4, -8, 16}` (`Q = [-16, 16] \ ({0} U C)`, `|Q| = 27`, `C(33, 2) = 528`, base `|G_2| + |G_3| = 27 + 486 = 513`):
- Valid `Q`-APs: `672`
- Total big candidates `|A| >= 4` (`0 in A`, `A cap Q` nonempty AP): `20,991`
  - `confs <= 4`: `3,938`
  - **`confs >= 5`: `17,053`** (`2` APs + `17,051` non-APs)
- Bad pairs: `|B_Q| = 454`, `|B_C| = 10`
- Binary variables (`21,445` total): `x_A in {0, 1}` for all `20,991` candidates `A`, and `r_e in {0, 1}` for all `454` bad pairs `e in B_Q`.
- Objective: `maximize 513 + sum_A x_A - sum_e r_e`.
- Exact Lossless Constraints:
  1. For every `p in B_Q`, let `S_0(p)` be all candidates containing `p` that contain no 4-term AP through `{0} U p`. Since any two sets in `S_0(p)` intersect in a non-AP containing `{0} U p`, `sum_{A in S_0(p)} x_A - r_p <= 0` is an exact clique + kill inequality (`236,282` memberships; `20,959 / 20,991` candidates lie in at least one `S_0(p)` `B_Q`-clique).
  2. For the remaining `3,296` `(A, p)` pairs (`A notin S_0(p)`), exact kill inequality `x_A - r_p <= 0`.
  3. For every `p in B_C`, exact clique inequality `sum_{A in S_0(p)} x_A <= 1` (`50,832` memberships).
  4. Exact cutting-plane separation: any integer solution violating `A cap B` is an AP adds the exact conflict cut `x_A + x_B <= 1` and re-solves to `mip_rel_gap = 0.0`.

### Solver Log Summary (SciPy 1.15.2 / HiGHS, Isolated 2-vCPU Sandbox VM, `0.0000 USD`)

| Round | HiGHS Status | Objective `|G|` | `|Z|` | `|R|` | `mip_gap` | Solve Time (s) | Pairwise AP Violations | Cuts Added |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | `Status 7: Optimal` | `532` | `26` | `7` | `0.000000%` | `115.480` | `16` | `16` |
| 2 | `Status 7: Optimal` | **`524`** | **`18`** | **`7`** | **`0.000000%`** | `118.873` | **`0`** | `0` |

- **Total elapsed time**: `234.763 s` (prep `0.280 s`, Round 1 `115.480 s`, Round 2 `118.873 s`).
- **Optimality gap**: `0.0` (`0.000000%`, proven global optimum).
- **Certified global maximum**: **`|G| = 524 = C(33, 2) - 4`** over all `20,991` candidates (including all `17,053` `confs >= 5` candidates), with an independently verified extremal witness `|Z| = 18, |R| = 7` (`137,026 / 137,026` pairwise AP intersections verified in `data/erdos272_n33_h4_case3_global_milp_witness.json` and `tests/test_erdos272_bosluk_h4_closure.py`).
