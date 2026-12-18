# Written on the Wall II Conjecture 110 — Unique Minimum Witness G10, Threshold Theory & Ring-Octahedron Family

- **Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Upstream Target:** `WrittenOnTheWallII.GraphConjecture110.conjecture110` in `google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture110.lean`, HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`, blob SHA `423a82b16b861b1107022711909823aa6a8e2c74`)
- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`mathlib4` rev `6ebcce37335bcb6bca64596e5d57bb3035648030`)

## Results Proved in `Solution.lean`

1. **`residueAux_replicate_block`** (General Havel-Hakimi Constant-Block Reduction Theorem): For every `d, q : N` and every descending list `rest : List N` bounded above by `d`, `q` Havel-Hakimi steps reduce `(d + 2) * q` leading copies of `d + 1` to `(d + 1) * q` copies of `d` ahead of `rest`.
2. **`one_le_indepNeighborsCard_of_connected`**, **`one_le_lamAvg_of_connected`**, and **`residue_le_conjecture110_rhs_of_connected`**: Every nontrivial connected finite simple graph `G` satisfies `1 <= indepNeighborsCard G v` for all `v`, `1 <= lamAvg(G)`, and `(residue G : Z) <= floor(((residue G : R) + 1) * lamAvg(G) - 1)`.
3. **`conjecture110_holds_of_indepNum_le_residue`** (Favaron-Maheo-Sacle Threshold Theorem): Every nontrivial connected finite simple graph with `G.indepNum <= residue G` unconditionally satisfies Conjecture 110. In particular, the `2m`-vertex split corona family **`CoronaClique m`** (`Corona(K_m)`, `m >= 1`) satisfies `indepNum = m = residue` and satisfies Conjecture 110 (**`coronaClique_satisfies_conjecture110`**).
4. **`WrittenOnTheWallII.GraphConjecture110.conjecture110`** (exact upstream signature): Refutes `alpha(G) <= floor((residue(G) + 1) * lamAvg(G) - 1)` via the unique 10-vertex, 24-edge witness **`G10`** (`I?otYxnfo`, isomorphic to the affine plane incidence-clique graph `AG(2, 2)` with `|Aut(G10)| = 24`), proving `G10.Connected`, `G10.indepNum = 4`, descending degree sequence `[6, 6, 6, 6, 6, 6, 3, 3, 3, 3]`, `residue G10 = 2`, `sum_v indepNeighborsCard G10 v = 16` (`lamAvg = 8 / 5`), and `floor(((2 : R) + 1) * (8 / 5) - 1) = 3 < 4`.
5. **`RingG10 t`**, **`RingG10_28m_residue`**, **`RingG10_28m_violation`**, **`unbounded_additive_violation_conjecture110`**, and **`no_small_multiplicative_repair_conjecture110`**: Infinite connected `10 * t`-vertex ring-octahedron family on `Fin t x Fin 10` (`(RingG10 t).indepNum = 4 * t`, descending degrees `[7^(2t), 6^(4t), 3^(4t)]`, `lamAvg = 9 / 5` for `t >= 2`). On `t = 28 * m` (`m >= 1`, `280 * m` vertices), 7-phase block reduction proves `residue (RingG10 (28 * m)) = 51 * m`, yielding linear additive divergence `alpha - floor((residue + 1) * lamAvg - 1) >= 20 * m -> +infinity` and asymptotic multiplicative ratio `560 / 459 > 1`.

## Exhaustive Computational Census (`n = 2..10`)

Exhaustive enumeration via `nauty-geng -c` across all `11,989,763` connected simple graphs on `2 <= n <= 10` vertices (`273,192` on `2 <= n <= 9` and `11,716,571` on `n = 10`) proves:

- `c_110(2..10) = 0, 0, 0, 0, 0, 0, 0, 0, 1`
- `n_min = 10` is the exact minimum counterexample order, and `G10` (`I?otYxnfo`, 24 edges) is the unique connected counterexample up to isomorphism on at most 10 vertices.

## Verification

- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero ASCII-36 bytes.
- Permitted axioms only: `[propext, Classical.choice, Quot.sound]`.
- Verified with `hub_sandbox_lean`, `lake build Challenge Solution`, and 3-kernel Palomar `lake comparator` (`Lean default`, `nanoda_bin`, `con-ron --verified`).
- Companion census & multi-engine verifier: `konu3_leankapi/verify_wowii110_palomar_20261217.py` and `konu3_leankapi/wowii110_census_20261217.json`.
