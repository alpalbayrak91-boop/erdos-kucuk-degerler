# Written on the Wall II Conjecture 16 — Lean 4 Formal Proof

- **Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Upstream Target:** `WrittenOnTheWallII.GraphConjecture16.conjecture16` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/4489be7ac2d63a9b10b40960ded56f3191755336/FormalConjectures/WrittenOnTheWallII/GraphConjecture16.lean) (blob SHA `67b8c486893e9125c3f3ebc07ac2aec2423b2fe4`)
- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`mathlib4` rev `6ebcce37335bcb6bca64596e5d57bb3035648030`)
- **Palomar Submission Portal:** <https://submit.palomar-registry.org/>

## Statement Proved

For every finite nontrivial connected simple graph `G : SimpleGraph alpha`:

```lean
theorem conjecture16 (G : SimpleGraph α) (h : G.Connected) :
    letI maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
    letI r := G.radius.toNat
    2 * ((r : ℝ) - 1) + (maxL : ℝ) ≤ b G
```

where `b G` is the largest cardinality of an induced bipartite subgraph of `G`, `r = G.radius.toNat` is the radius of `G`, and `indepNeighborsCard G v` is the independence number `(G.induce (G.neighborSet v)).indepNum` of the open neighborhood of `v`.

## Proof Structure in `Solution.lean`

1. **Closed-Neighborhood Contraction (`contractGraph G u`)**: Collapses `N[u]` into `Option.none` on `Option {v : V // 2 <= G.dist u v}`, proving connectedness (`contractGraph_connected`), exact distance from the contracted vertex (`dist_contract_none`), and radius preservation `G.radius.toNat - 1 <= (contractGraph G u).radius.toNat` (`radius_contractGraph_ge`) whenever `2 <= G.radius.toNat`.
2. **Bipartite Neighborhood Lifting (`lift_contractGraph_bipartite_indep`)**: Given an induced bipartite subgraph `BH` of `contractGraph G u` containing `none` and an independent set `I` inside `N(u)`, lifts `BH` to an induced bipartite subgraph `insert u (I union B_rest)` of `G` of size `BH.card + I.card`.
3. **Simplicial Deletion and Two-Geodesic Parity (`delete_simplicial_connected_and_dist`, `simplicial_lift_bipartite`, `two_geodesic_bipartite`)**: When `N(u)` is a clique, deleting `u` preserves pairwise distances on `V \ {u}`; either `G - u` retains radius at least `r` (lifted by deleting at most one color-conflicting neighbor of `u`) or a center `c` of `G - u` at `dist(u, c) = r` together with an antipodal witness `z` at `dist(c, z) = r - 1` spans a `2 * r`-vertex induced bipartite union of two shortest paths.
4. **Pointed Induction and Final Assembly (`bipartite_ge_two_rad`, `conjecture16`)**: Strong induction on `Fintype.card V` proves that every vertex `u` belongs to an induced bipartite subgraph of size at least `2 * r`; contracting `N[v]` at a vertex `v` achieving `maxL` yields `2 * (r - 1) + maxL <= b G`.

## Mechanical Verification

- Unproved `sorry` declarations in `Solution.lean`: `0`; `native_decide` occurrences: `0`; custom axioms: `0`.
- Finite `decide` disclosure: `decide` is used solely on `Fin 2` in `fin2_flip_ne : (1 - c : Fin 2) != c`.
- Axioms used by `WrittenOnTheWallII.GraphConjecture16.conjecture16`: `[propext, Classical.choice, Quot.sound]`.
- Checked via `lake build Challenge Solution`, `python3 scripts/check-lean-sources.py`, and sandboxed 3-kernel `lake comparator` (`Lean default`: `success`, `nanoda`: `success`, `con-ron`: `accepted 11430 declarations (--verified)`, top-level judgement: `accepted`).
- Registry submission destination: <https://submit.palomar-registry.org/>.
