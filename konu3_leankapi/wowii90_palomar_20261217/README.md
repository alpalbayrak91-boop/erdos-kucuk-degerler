# Written on the Wall II Conjecture 90 — 9-Vertex Refutation & Universal Bipartite-Forest Factor-2 Bound

- **Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Upstream Target:** `WrittenOnTheWallII.GraphConjecture90.conjecture90` in `google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture90.lean`, upstream HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`, blob SHA `c1a2af7b04b5c6166e472f80c6ca02c03c9edb1f`)
- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`mathlib4` rev `6ebcce37335bcb6bca64596e5d57bb3035648030`)

## Results Proved in `Solution.lean`

1. **`largestInducedBipartiteSubgraphSize_le_two_mul_largestInducedForestSize`** (Universal Structural Factor-2 Bound): For every finite simple graph `G`, `G.largestInducedBipartiteSubgraphSize <= 2 * G.largestInducedForestSize`, proved by partitioning any induced bipartite subgraph into its two independent color classes, each inducing an edgeless (`bot`, hence acyclic) forest.
2. **`b_le_two_mul_largestInducedForestSize`**: Real-valued cast `G.b <= 2 * (G.largestInducedForestSize : R)` for all finite simple graphs `G`.
3. **`conjecture90_holds_of_two_le_lamAvg`**: Every finite simple graph `G` with `2 <= lamAvg(G)` unconditionally satisfies `G.b <= G.largestInducedForestSize * floor(2 ^ lamAvg(G)) / 2` (proving `lamAvg(G) < 2` is strictly necessary for any counterexample).
4. **`G9_connected`**, **`G9_largestInducedBipartiteSubgraphSize`**, **`G9_b`**, **`G9_largestInducedForestSize`**, **`G9_sum_indepNeighborsCard`**, **`G9_lamAvg`**, **`floor_two_rpow_fourteen_div_nine`**: On the 9-vertex, 16-edge graph `G9` (`Fin 9`, edges `0-3, 0-4, 0-7, 0-8, 1-5, 1-6, 1-8, 2-5, 2-6, 3-4, 3-7, 3-8, 4-7, 4-8, 5-8, 7-8`), decomposing `Fin 9` into the 5-clique `{0, 3, 4, 7, 8}` and the 4-cycle `{1, 2, 5, 6}` (`1-5-2-6-1`) establishes `G9.Connected`, `G9.b = 6` (witness `{0, 1, 2}` vs `{3, 5, 6}`), `G9.largestInducedForestSize = 5` (pigeonhole `2 + 3 = 5` upper bound and `{0, 1, 2, 3, 5}` leaf-cover forest witness), `sum_v indepNeighborsCard G9 v = 14` (`lamAvg = 14 / 9`), and `floor((2 : R) ^ (14 / 9)) = 2` via `2 ^ 14 = 16384 < 19683 = 3 ^ 9` and `Real.rpow` monotonicity.
5. **`WrittenOnTheWallII.GraphConjecture90.conjecture90`** (exact upstream signature): Refutes `b(G) <= largestInducedForestSize(G) * floor(2 ^ lamAvg(G)) / 2` for connected simple graphs on `Nontrivial alpha` (`6 <= 5 * 2 / 2 = 5`, contradiction).

## Exhaustive Computational Census (`n = 2..10`)

Exhaustive `nauty-geng -cq` enumeration across all `11,989,763` connected simple graphs on `2 <= n <= 10` vertices confirms `c_90(2..10) = [0, 0, 0, 0, 0, 0, 0, 1, 1]`, proving `n_min = 9` is sharp and `G9` (`HCdbCr\`, `|Aut| = 48`) is the unique connected counterexample of order at most `9`.

## Verification

- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; permitted axioms only: `[propext, Classical.choice, Quot.sound]`.
- Verified with `hub_sandbox_lean`, `lake build Challenge Solution`, and 3-kernel Palomar `lake comparator` (`Lean default`, `nanoda_bin`, `con-ron --verified`).
- Companion census & verifier: `konu3_leankapi/verify_wowii90_palomar_20261217.py`.
