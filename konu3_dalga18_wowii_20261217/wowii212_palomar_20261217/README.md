# Written on the Wall II Conjecture 212 — Chvatal 1-Toughness Obstruction Proof & Minimum Order n=11

- **Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Upstream Target:** `WrittenOnTheWallII.GraphConjecture212.conjecture212` in `google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture212.lean`, blob SHA `647d51bbda742eb400a5e5475a57ee212e98b509`)
- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`mathlib4` rev `6ebcce37335bcb6bca64596e5d57bb3035648030`)

## Results Proved in `Solution.lean`

1. **`walk_adj_support_getElem`**: For every walk `p` in any simple graph `G`, consecutive vertices `p.support[i]` and `p.support[i + 1]` in the support list are adjacent in `G`.
2. **`components_le_cutset_add_one`** (General Chvatal 1-Toughness Hamiltonian Path Obstruction Theorem): If `S : Finset alpha` is a cutset and `C 0, ..., C (k - 1)` are `k` pairwise-disjoint nonempty subsets of `V \ S` closed under `G`-adjacency outside `S`, then any Hamiltonian walk `p.IsHamiltonian` forces `k <= S.card + 1` (by injective last-appearance successor indexing into `insert none (S.image some)`).
3. **`not_exists_hamiltonian_walk_of_toughness_obstruction`**: If `S.card + 1 < k` under the above hypotheses, `G` admits no Hamiltonian walk.
4. **`WrittenOnTheWallII.GraphConjecture212.conjecture212`** (exact upstream signature): Refutes `2 * (median(G^c) - 1) <= |N(A) \ A| -> exists Hamiltonian walk` for connected graphs on `n > 1` vertices via the 11-vertex, 24-edge witness `G11` (`S = {9, 10}`, `|S| = 2`, 4 separated nonempty subsets `{2}`, `{3}`, `{4}`, `{0, 1, 5, 6, 7, 8}`, `degreeSequence(G11^c) = [3, 3, 4, 4, 4, 4, 8, 8, 8, 8, 8]`, `median = 4`, `A = {1, 2, 3, 4, 5}`, `|N(A) \ A| = 6`, `6 <= 6`).

## Exhaustive Computational Census (`n = 2..10`)

Exhaustive enumeration via `nauty-geng -c` across all `273,192` connected simple graphs on `2 <= n <= 9` vertices (and extended across all `11,716,571` connected simple graphs on `n = 10` vertices, totaling `11,989,763` connected graphs) confirms `c_212(n) = 0` for every `2 <= n <= 10` (with strict integer margin `2 * (median(G^c) - 1) - |N(A) \ A| >= 1` on all `247,883` connected non-traceable graphs of order `4 <= n <= 10`). Thus `n_min = 11` is the exact minimum counterexample order.

## Verification

- Zero `sorry`, zero `native_decide`, permitted axioms only: `[propext, Classical.choice, Quot.sound]`.
- Verified with `hub_sandbox_lean`, `lake build Challenge Solution`, and 3-kernel Palomar `lake comparator` (`Lean default`, `nanoda_bin`, `con-ron`).
- Companion audit & census script: `konu3_leankapi/audit_wowii_spec_gaming_20261217.py`.
