# Written on the Wall II Conjecture 62 — Lean 4 Refutation, Universal `gamma <= 2` Satisfaction, Factor-2 Sharp Repair, and Unbounded Walsh-Hadamard Family

- **Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Upstream Target:** `WrittenOnTheWallII.GraphConjecture62.conjecture62` in `google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture62.lean`, blob SHA `1b2e5d2db14b6e6332b20492da538c3580872cf9`)
- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`mathlib4` rev `6ebcce37335bcb6bca64596e5d57bb3035648030`)

## Results Proved in `Solution.lean`

1. **`WrittenOnTheWallII.GraphConjecture62.conjecture62`** (exact upstream signature): Refutes `(G.dominationNumber + lambda_max(G) : Int) - 1 <= G.largestInducedForestSize` for connected simple graphs via the exact upstream 9-vertex witness `G9` (`G9.dominationNumber = 3`, `lambda_max(G9) = 4`, `G9.largestInducedForestSize = 5`, so `3 + 4 - 1 = 6 > 5`).
2. **`one_add_indepNeighborsCard_le_largestInducedForestSize`** & **`one_add_sup_indepNeighborsCard_le_largestInducedForestSize`**: Universal local-star induced forest lower bound `1 + indepNeighborsCard G v <= G.largestInducedForestSize` for every finite simple graph `G` and vertex `v` (and `1 + lambda_max(G) <= f(G)` when `Nonempty alpha`).
3. **`conjecture62_holds_of_dominationNumber_le_two`**: Unconditional satisfaction of Conjecture 62 for every nonempty finite simple graph `G` with `G.dominationNumber <= 2` (even if disconnected).
4. **`dominationNumber_le_indepNum`**, **`indepNum_le_largestInducedForestSize`**, and **`dominationNumber_add_sup_indepNeighbors_add_one_le_two_mul_largestInducedForestSize`**: Universal chain `G.dominationNumber <= G.indepNum <= G.largestInducedForestSize` and universal factor-2 repair bound `G.dominationNumber + lambda_max(G) + 1 <= 2 * G.largestInducedForestSize` for every nonempty finite simple graph `G`.
5. **`H_connected`**, **`H_dominationNumber_ge`**, **`H_sup_indepNeighborsCard_ge`**, **`H_largestInducedForestSize_le`**, and **`H_unbounded_violation`**: Infinite connected bipartite Walsh-Hadamard family `H k` on `Bool x (Fin k -> Bool)` (`2^(k+1)` vertices) satisfying `k + 1 <= gamma(H k)`, `2^k <= lambda_max(H k)`, and `f(H k) <= 2^k + 6` via Lindsey character orthogonality, proving unbounded additive violation `(gamma(H k) + lambda_max(H k) - 1) - f(H k) >= k - 6` for all `k >= 7`.

## Verification

- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; permitted axioms only: `[propext, Classical.choice, Quot.sound]`.
- Verified with `hub_sandbox_lean` and 3-kernel Palomar `lake comparator` (`Lean default`, `nanoda_bin`, `con-ron`).
