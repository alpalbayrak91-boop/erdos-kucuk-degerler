# Written on the Wall II Conjecture 128 — Lean 4 Refutation, Minimum Order n=6, Small-Side Satisfaction, and No-Linear-Repair Theorem

- **Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
- **Upstream Target:** `WrittenOnTheWallII.GraphConjecture128.conjecture128` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/00fdbb38f765e295e3fed5d834dfa8746f3c17c2/FormalConjectures/WrittenOnTheWallII/GraphConjecture128.lean) (blob SHA `7ce0aefd3ea5406a4d1929e38de4d337a6149f21`, commit `00fdbb38f765e295e3fed5d834dfa8746f3c17c2`, merged via PR #10241)
- **Toolchain:** `leanprover/lean4:v4.37.0-rc1` (`mathlib4` rev `6ebcce37335bcb6bca64596e5d57bb3035648030`)

## Results Proved in `Solution.lean`

1. **`WrittenOnTheWallII.GraphConjecture128.conjecture128`** (exact upstream signature): Refutes `min(min(freq(delta(G)), freq(sigma(G))), Delta(X^c)) <= mu(G)` for connected bipartite graphs `(G, X)` with `|X| <= |X^c|` via the 6-vertex double star `DoubleStar 2` (`S_{2,2}`: `|X| = 3 = |X^c|`, `matchingNumber = 2`, `degreeSequence = [1, 1, 1, 1, 3, 3]`, `freq 1 = 4`, `X^c.sup degree = 3`, `RHS = 3 > 2`).
2. **`DoubleStar` Infinite Family (`k >= 2`, `2k + 2` vertices)**:
   - `DoubleStar_matchingNumber`: `(DoubleStar k).matchingNumber = 2` for all `k >= 1`.
   - `DoubleStar_rhs_eq`: `wowii128RHS (DoubleStar k) (DoubleStarLeft k) = k + 1` for all `k >= 1`.
   - `DoubleStar_additive_gap` & `unbounded_additive_violation_conjecture128`: additive violation `RHS - matchingNumber = k - 1`, exceeding any real threshold `M`.
   - `DoubleStar_multiplicative_ratio` & `no_multiplicative_repair_conjecture128`: exact ratio `RHS / matchingNumber = (k + 1) / 2`, proving that no finite constant `C` satisfies `RHS(G, X) <= C * mu(G)` across all connected bipartite graphs with `|X| <= |X^c|`.
3. **Universal Small-Side Satisfaction & Minimum Order `n_min = 6`**:
   - `small_side_matchingNumber_eq_card`: `G.matchingNumber = X.card` whenever `G` is connected bipartite with `X.card <= 2` and `X.card <= X^c.card`.
   - `small_side_satisfies_conjecture128` & `small_side_one_or_two_satisfies_conjecture128`: Conjecture 128 holds unconditionally whenever `X.card <= 2` (in particular for `1 <= X.card <= 2`) and `X.card <= X^c.card`.
   - `no_counterexample_card_le_five`: Conjecture 128 holds unconditionally for every connected bipartite graph on `|V(G)| <= 5` vertices, establishing `n_min = 6` and `|X|_min = 3`.

## Verification

- `0 sorry`, `0 admit`, `0 native_decide`, `0 decide`, `0 custom axiom`; permitted axioms only: `[propext, Classical.choice, Quot.sound]`.
- Verified with `lake build Challenge Solution`, `hub_sandbox_lean`, and 3-kernel Palomar `lake comparator` (`Lean default`, `nanoda_bin`, `con-ron`).
