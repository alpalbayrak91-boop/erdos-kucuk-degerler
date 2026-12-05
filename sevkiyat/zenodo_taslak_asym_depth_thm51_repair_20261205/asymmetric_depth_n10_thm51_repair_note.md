# Exhaustive Asymmetric Depth Census for n <= 10, Exact Threshold n_min(3) = 11, and Clamped Repair of Jajcayova-Pastorek Theorem 5.1

**Status**: Zenodo Draft Preprint / Technical Note (Internal Staging; NOT published externally)  
**Date**: 2026-12-05  
**Primary Reference**: Tatiana Jajcayova and Jan Pastorek, *Maximal asymmetric depth of graphs*, [arXiv:2612.05515v1](https://arxiv.org/abs/2612.05515v1) (2026-12-03); companion repository [JanPastorek/asymmetric_depth_bound](https://github.com/JanPastorek/asymmetric_depth_bound).  
**Related Literature**: Jan Pastorek ([arXiv:2609.02585v1](https://arxiv.org/abs/2609.02585v1)), Zixuan He ([doi:10.5281/zenodo.24670139](https://doi.org/10.5281/zenodo.24670139)), Henry Chan Jung ([doi:10.5281/zenodo.24778737](https://doi.org/10.5281/zenodo.24778737)).

---

## Abstract

For a simple graph G of order n, the asymmetric depth d(G) is the minimum number of vertices whose deletion admits a nontrivial partial automorphism between induced subgraphs of order n - d(G), bounded above by the pairwise transposition bound tau(G) = min_{u < v} |(N(u) \ {v}) symdiff (N(v) \ {u})|. In arXiv:2612.05515v1, Jajcayova and Pastorek prove sharp upper bounds in terms of n and edge count s, and deduce a sparse-class bound (Theorem 5.1) for graph classes satisfying s <= cn - beta.

This note reports three verified contributions:
1. **Counterexample and Exact Clamped Repair for Theorem 5.1 (and Corollary 4 window)**: Because the parabola Q_n(s) = 4s/n - 8s^2/(n^2(n-1)) is concave with unique maximum at s_peak = n(n-1)/4, substituting an upper bound M = cn - beta > n(n-1)/4 reverses monotonicity. For 1-planar graphs (s <= 4n - 8), all 8 asymmetric planar graphs on n = 6 satisfy s <= 9 <= 16 and d(G) = 1, while un-clamped Theorem 5.1 evaluates to -32/45 < 1 (and 80/147 < 1 at n = 7). For K_5-minor-free graphs (s <= 4n - 10), un-clamped Theorem 5.1 gives 28/45 < 1 at n = 6. For planar graphs (Corollary 4, s <= 3n - 6), the monotonicity inequality 4(3n - 6) <= n(n - 1) fails precisely on 3 <= n <= 10. Clamping M* = min(cn - beta, n(n - 1)/4) repairs Theorem 5.1 unconditionally for all n >= 2.
2. **Formal Verification in Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`)**: `formal/AsymmetricDepthTranspositionLawsAndThm51Repair.lean` (17 declarations, 0 `sorryAx`, 10 zero-axiom theorems, 7 `[propext]`-only theorems) formally proves universal non-self-complementarity of asymmetric graphs (explaining why every complement-invariant class count is even), the universal pure Type-B strict gap law (w(G) = B implies d(G) < tau(G)), the subtraction-free clamped monotonicity and global ceiling laws over `Nat`, the exact planar Corollary 4 threshold `n <= 2 or 11 <= n`, and an explicit 6-vertex planar asymmetric witness `Vert6` refuting un-clamped Theorem 5.1.
3. **Exhaustive n = 2..10 Census (12,293,433 Graphs) and Exact Threshold n_min(3) = 11**: Dual clean-room verification (C11 min-code and independent C++17 max-code with `nauty-geng`) establishes exact counts for all 12,293,433 unlabeled simple graphs on 2 <= n <= 10, proves max_{|V|=10} d(G) = 2 < 4, and combines this with five explicit 11-vertex witnesses (`JCQb`rit_}_`, `JCRcuTwNTj?`, `J?ovDt]}BL_`, `J?ovDt]vDZ?`, `J?ovDt]vBq_`) having d(G) = tau(G) = 3 to establish n_min(0..3) = [1, 6, 8, 11].

## 1. Theorem 5.1 Counterexample and Clamped Repair

Let Q_n(s) = 4s/n - 8s^2/(n^2(n - 1)). Corollary 3 of arXiv:2612.05515v1 gives d(G) <= Q_n(s) for every simple graph G with n vertices and s edges. The function s -> Q_n(s) increases on [0, n(n - 1)/4] and strictly decreases for s > n(n - 1)/4.

When a sparse graph family satisfies s <= cn - beta, replacing s by M = cn - beta in Q_n(s) is valid only when M <= n(n - 1)/4. Concrete refutations:

| Graph Class | Edge Bound M = cn - beta | Order n | Peak n(n-1)/4 | Un-clamped Q_n(M) | Actual d(G) (witness) | Clamped Q_n(M*) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| 1-planar | 4n - 8 = 16 | 6 | 15/2 = 7.5 | -32/45 (-0.711) | 1 (all 8 asym. planar G_6, s <= 9) | 5/2 = 2.5 |
| K_5-minor-free | 4n - 10 = 14 | 6 | 15/2 = 7.5 | 28/45 (0.622) | 1 (all 8 asym. planar G_6, s <= 9) | 5/2 = 2.5 |
| 1-planar | 4n - 8 = 20 | 7 | 21/2 = 10.5 | 80/147 (0.544) | 1 (152 asym. G_7) | 3 |
| Planar (Cor. 4) | 3n - 6 | 3..10 | n(n-1)/4 | Non-monotone step | 4(3n-6) > n(n-1) iff 3 <= n <= 10 | Valid for all n >= 2 |

**Repaired Theorem 5.1 (Clamped Form)**: For every simple graph G of order n >= 2 with s <= M = cn - beta edges, letting M* = min(M, n(n - 1)/4),
- d(G) <= Q_n(M*) = (4 M*)/n - (8 (M*)^2)/(n^2 (n - 1)) <= (n - 1)/2.

In subtraction-free integer form (proved universally over `Nat` in `clamped_sparse_parabola_monotone_nat` and `sparse_parabola_global_ceiling_nat`):
- If s <= M and 4M <= K (where K = n(n - 1)), then 4sK + 8M^2 <= 4MK + 8s^2.
- Unconditionally, 8sK <= K^2 + 16s^2.

## 2. Exhaustive n = 2..10 Census (12,293,433 Unlabeled Graphs)

All totals match OEIS A000088 (total unlabeled simple graphs) and OEIS A003400 (asymmetric unlabeled simple graphs). Every count for n >= 2 is even by universal non-self-complementarity (`no_asymmetric_self_complementary`).

| n | Total (A000088) | Asymmetric (A003400) | a_{d=1} | a_{d=2} | a_{d>=3} | a_{gap} (d < tau) | a_{gap2} (tau - d = 2) | a_{B-only} |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 3 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 4 | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 5 | 34 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 6 | 156 | 8 | 8 | 0 | 0 | 0 | 0 | 0 |
| 7 | 1044 | 152 | 152 | 0 | 0 | 0 | 0 | 0 |
| 8 | 12346 | 3696 | 3688 | 8 | 0 | 190 | 0 | 0 |
| 9 | 274668 | 135004 | 132396 | 2608 | 0 | 18682 | 2 | 36 |
| 10 | 12005168 | 7971848 | 6920284 | 1051564 | 0 | 1193426 | 7372 | 1596 |

### Exact n = 10 Cell Breakdown (7,971,848 Asymmetric Graphs)
- `d=1, tau=1, w=A`: 5,728,584
- `d=1, tau=1, w=AB`: 2,320
- `d=1, tau=2, w=A`: 1,179,402
- `d=1, tau=2, w=AB`: 1,038
- `d=1, tau=2, w=B`: 1,568
- `d=1, tau=3, w=A`: 7,298
- `d=1, tau=3, w=AB`: 46
- `d=1, tau=3, w=B`: 28 (first double-gap pure shifted Type-B witnesses, e.g. `I?qcyyxZw`)
- `d=2, tau=2, w=A`: 830,504
- `d=2, tau=2, w=AB`: 217,014
- `d=2, tau=3, w=A`: 2,066
- `d=2, tau=3, w=AB`: 1,980
- `d=2, w=B`: 0

### Exact Minimum-Order Threshold n_min(3) = 11
Since a_{d>=3}(n) = 0 for all n <= 10 and the five explicit 11-vertex graphs `JCQb`rit_}_` (26 edges), `JCRcuTwNTj?` (27 edges), `J?ovDt]}BL_` (28 edges), `J?ovDt]vDZ?` (28 edges), and `J?ovDt]vBq_` (28 edges) all satisfy d(G) = tau(G) = 3, the minimum order of a graph with asymmetric depth d is n_min(0..3) = [1, 6, 8, 11].

## 3. Lean 4 Formalization Scope and Honest Boundaries

File: `formal/AsymmetricDepthTranspositionLawsAndThm51Repair.lean` (SHA-256: `4d55f11e3a9f3c4c527a0d2bf90b7bb741d20fa86572b7afebabd90fb1f7a8d2`), compiled with Lean 4.36.0 (`lean --trust=0 -DwarningAsError=true`, exit code 0):
- **Universally quantified theorems (no `decide`)**: `double_anti_iso_preserves_adj`, `no_involutive_anti_iso`, `no_asymmetric_self_complementary`, `swapUV_involutive`, `swapUV_maps_symdiff_comp`, `swapUV_preserves_adj_on_symdiff_comp`, `pure_type_B_requires_strict_tau_gap`, `two_mul_le_add_sq`, `sparse_parabola_global_ceiling_nat`, `clamped_sparse_parabola_monotone_nat`, `vert6_surj_deg_id`.
- **Concrete arithmetic evaluations using `decide`**: `jp_thm51_refuted_1planar_n6`, `jp_thm51_refuted_1planar_n7`, `jp_thm51_refuted_k5minorfree_n6`, and the finite `n <= 10` branches of `planar_cor4_monotone_iff`.
- **External computational certification**: The exhaustive n = 2..10 counts and n = 11 witnesses are certified externally by two independent C11 / C++17 + `nauty-geng` verifiers, not inside Lean.

## 4. Reproducibility Artifacts

- Original generator/verifier: `tools/asymmetric_depth_n10_census_and_thm51_repair.py` (SHA-256: `67ea7b9a61a18cac9c1007f99f58841cef91472b9b9621e676ca547ea8eae8cd`)
- Unit tests: `tests/test_asymmetric_depth_n10_census_and_thm51_repair.py` (SHA-256: `a4b48d40a5627d445572bd4560511c86d5b5be7a3e746ae0d1d71d3a19177af2`)
- Lean 4 formalization: `formal/AsymmetricDepthTranspositionLawsAndThm51Repair.lean` (SHA-256: `4d55f11e3a9f3c4c527a0d2bf90b7bb741d20fa86572b7afebabd90fb1f7a8d2`)
- Independent COI=0 C++17 clean-room referee verifier: `oeis_hakem/verify_asym_depth_n10_coi0_gugilokan7.py`
