# Written on the Wall II Conjecture 204 — Lean 4 Refutation, Bipartite/Cut-Set Hamiltonian Path Obstructions, and Tree Satisfaction

- **Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Upstream Target:** `WrittenOnTheWallII.GraphConjecture204.conjecture204` in `google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture204.lean`, blob SHA `259dfad2929b5cf4ca0596620501def4e8913198`)
- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`mathlib4` rev `6ebcce37335bcb6bca64596e5d57bb3035648030`)

## Results Proved in `Solution.lean`

1. **`WrittenOnTheWallII.GraphConjecture204.conjecture204`** (exact upstream signature): Refutes the claim that every simple connected graph `G` on `n > 1` vertices with `2 + median(Gᶜ) ≤ circ_ind(G)` has a Hamiltonian path, via the 8-vertex bipartite graph `G8` on `Fin 8` (`A8 = {0, 1, 2}`, `B8 = {3, 4, 5, 6, 7}`, `degreeSequence G8ᶜ = [3, 3, 3, 4, 4, 5, 5, 5]`, `median(G8ᶜ) = 4`, `circ_ind(G8) = 6`).
2. **`bipartite_isHamiltonian_card_balance` and `coloring_two_isHamiltonian_card_balance`**: For any finite simple graph `G` with a bipartition `(A, B)` (or 2-coloring `G.Coloring (Fin 2)`), existence of a Hamiltonian walk (`p.IsHamiltonian`) forces `A.card ≤ B.card + 1` and `B.card ≤ A.card + 1`.
3. **`cutset_disjoint_components_le_card_add_one`** (Chvatal 1-toughness cut-set obstruction): For any cut set `S` and any family `comps` of pairwise-disjoint nonempty vertex subsets covering `V \ S` with no `G`-edges between distinct members of `comps`, existence of a Hamiltonian walk forces `comps.card ≤ S.card + 1`.
4. **`acyclic_satisfies_conjecture204` and `tree_satisfies_conjecture204`**: Every acyclic graph (`G.IsAcyclic`, and hence every tree `G.IsTree`) satisfies `{k | 3 ≤ k ∧ (cycleGraph k).IsIndContained G} = ∅`, so `circ_ind(G) = 0` while `2 + median(Gᶜ) ≥ 2`, making Conjecture 204 hold vacuously.
5. **`has_hamiltonian_walk_of_indContained_cycle_card`, `has_hamiltonian_walk_of_indContained_cycle_card_sub_one`, and `no_counterexample_card_le_four`**: Every connected graph on `n` vertices with `circ_ind(G) ∈ {n - 1, n}` (`circ_ind(G) ≥ 3`) admits a Hamiltonian walk; consequently no connected simple graph with `|V(G)| ≤ 4` violates Conjecture 204.

## Verification

- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; permitted axioms only: `[propext, Classical.choice, Quot.sound]`. Kernel `decide` is used solely on finite types `Fin 6` and `Fin 8` for the concrete 8-vertex witness `G8`.
- Verified with `lake build Challenge Solution`, `hub_sandbox_lean`, and 3-kernel Palomar `lake comparator` (`Lean default`, `nanoda_bin`, `con-ron`).
