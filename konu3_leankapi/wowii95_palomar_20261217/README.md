# Written on the Wall II Conjecture 95 — Sharp Analytic Thresholds & Minimum Order n=11

- **Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Upstream Target:** `WrittenOnTheWallII.GraphConjecture95.conjecture95` in `google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture95.lean`, HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`, blob SHA `f1356847afefa3459a3cc09071d8d3dbcf977540`)
- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`mathlib4` rev `6ebcce37335bcb6bca64596e5d57bb3035648030`)

## Results Proved in `Solution.lean`

1. **`exp_two_lt_eight`, `seven_lt_exp_two`, `ten_lt_exp_three`**: Purely algebraic exponential and logarithmic bounds (`exp 2 < 8`, `7 < exp 2`, `10 < exp 3`, hence `2 < log k` for `k >= 8`, `log k < 2` for `k <= 7`, and `log k < 3` for `k <= 10`) derived directly from `Real.add_one_lt_exp` without heavy calculus imports.
2. **`indepNum_add_one_le_largestInducedForestSize`**: For every finite connected simple graph `G` on `1 < Fintype.card alpha` vertices, `G.indepNum + 1 <= G.largestInducedForestSize` (extending a maximum independent set `I` by an outside vertex `w` yields an induced star-plus-isolates forest via `isAcyclic_of_star_center`).
3. **`path_le_largestInducedForestSize`** and **`indepNum_add_path_div_two_le_card`**: Every induced path induces an acyclic subgraph (`induce_isInducedPath_isAcyclic`, proved via maximum-index degree obstruction `isAcyclic_of_consecutive_index`) and packs `G.path / 2` vertex-disjoint edges outside any independent set.
4. **`conjecture95_holds_of_path_le_seven`**: WOWII Conjecture 95 holds for every finite connected simple graph `G` satisfying `G.path <= 7`.
5. **`conjecture95_holds_of_card_le_ten`**: WOWII Conjecture 95 holds universally for every finite connected simple graph `G` on `Fintype.card alpha <= 10` vertices. This single computer-free theorem covers all `11,989,764` connected simple graphs on `1 <= n <= 10` vertices with zero finite graph enumeration.
6. **`WrittenOnTheWallII.GraphConjecture95.conjecture95`** and **`minimum_counterexample_order_eleven`**: Refutes WOWII Conjecture 95 via the 11-vertex, 17-edge connected bipartite witness `G11` (`0-6, 0-7, 1-6, 1-7, 1-8, 1-9, 2-7, 2-8, 3-8, 3-9, 4-8, 4-9, 5-9, 6-10, 7-10, 8-10, 9-10`), proving exact invariants `G11.indepNum = 7`, `G11.largestInducedForestSize = 8` (by structural 4-cycle pigeonhole `g11_induce_acyclic_card_le_eight`), `G11.path = 8` (`[6, 0, 7, 2, 8, 4, 9, 5]`), and `ceil(8 - log 8) = 6 < 7`, thereby establishing `n_min = 11` as the exact minimum counterexample order.

## Verification

- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero ASCII-36 bytes.
- Permitted axioms only: `[propext, Classical.choice, Quot.sound]`.
- Verified with `hub_sandbox_lean`, `lake build Challenge Solution`, Dalga-18 preflight hygiene checks (`dalga18_preflight_and_hygiene_20261217.py`), and 3-kernel Palomar `lake comparator` (`Lean default`, `nanoda_bin`, `con-ron --verified`).
