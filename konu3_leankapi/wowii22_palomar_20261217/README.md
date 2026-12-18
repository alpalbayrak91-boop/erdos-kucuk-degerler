# Written on the Wall II Conjecture 22 — Lean 4 / Palomar v0.4 Package

## Overview

This package formalizes and proves `WrittenOnTheWallII.GraphConjecture22.conjecture22` from `google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture22.lean`, upstream HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`, blob SHA `21dac435e59557b26b4f8e5a4711f7512d057e97`) on `Lean v4.37.0-rc1` with Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`.

DeLaVina's Graffiti.pc Conjecture 22 asserts that for every simple connected finite graph `G` with periphery `B` (the set of vertices of maximum eccentricity),

`ceil(2 * averageDistance(G)) <= ceil(2 * avgB)`

where `avgB` is the average of `G.dist b v` over all ordered pairs `(b, v)` with `b in B` and `0 < G.dist b v`.

## Main Mathematical Contributions

1. **3.5x Smaller Counterexample Order and Sharp Diameter Reduction (`G12 = H(3, 7)`, `n = 12`)**:
   - Upstream `GraphConjecture22.lean` describes an unformalized 42-vertex, 80-edge counterexample of diameter `4` (`B = {0, 1}`, `avgB = 84 / 41`, `avgV = 718 / 287`, `ceil(2 * avgB) = 5 < 6 = ceil(2 * avgV)`).
   - We discover the asymmetric diameter-3 periphery family `H(t, m)` on `n = t + m + 2` vertices: leaf `0` attached to bridge-hub `1`, a peripheral `t`-clique `{2, ..., t + 1}`, and an `m`-vertex independent set `{t + 2, ..., t + m + 1}` completely joined to `{1, 2, ..., t + 1}`.
   - At `(t, m) = (3, 7)`, `G12` has `n = 12` vertices, `32` edges, `graph6` string `K`Lzrpw]BoN?`, and extended diameter `G12.ediam = 3`:
     - Periphery `B = {0, 2, 3, 4}` (`|B| = 4`, `|PB| = 44`), ordered peripheral distance sum `66`, `avgB = 3 / 2`, `2 * avgB = 3`, `ceil(2 * avgB) = 3`.
     - Total ordered distance sum `206` across `132` ordered distinct pairs, `averageDistance(G12) = 103 / 66`, `2 * averageDistance(G12) = 103 / 33`, `ceil(2 * averageDistance(G12)) = 4 > 3`.
   - Exhaustive `geng -c` census across all `11,989,763` connected simple graphs on `2 <= n <= 10` confirms zero counterexamples (`c_22(1..10) = 0`).
2. **13-Vertex Strict Interior Witness (`G13 = H(3, 8)`, `G13_strict_separation`)**:
   - On `Fin 13` (`36` edges, `graph6` string `L`Lzrpw]BoN?]?`, `ediam = 3`), `2 * avgB = 71 / 24 < 3 < 41 / 13 = 2 * averageDistance(G13)`, proving that the refutation holds strictly inside open intervals away from integer ceiling boundaries.
3. **Universal Diameter-At-Most-Two Satisfaction Theorem (`averageDistance_le_avgB_of_ediam_le_two`, `conjecture22_holds_of_ediam_le_two`, `three_le_ediam_of_counterexample`)**:
   - For **every** finite connected simple graph `G` with `G.ediam <= 2`, non-peripheral vertices are universal vertices achieving minimal row distance sum `|V| - 1`, implying `G.averageDistance <= avgB` and `ceil(2 * G.averageDistance) <= ceil(2 * avgB)`.
   - Consequently, every connected counterexample must have `3 <= G.ediam`, proving that `G12` achieves the exact theoretical minimum counterexample diameter `3`.
4. **Certified Finite Distance Matrix Engine (`IsCertifiedDist`)**:
   - Certifies `G.Connected`, `G.dist u v = D u v`, `G.edist u v = D u v`, `G.eccent u`, and `G.ediam` from four local decidable properties without heavy BFS unfolding.

## Verification

- `0 sorry`, `0 admit`, `0 native_decide`, `0 custom axiom`, `0` ASCII-36 bytes.
- Axioms: `[propext, Classical.choice, Quot.sound]`.
- `hub_sandbox_lean`: `job_id = wowii22_palomar_20261217_kol7_v3`, `exit_code = 0`, `stderr = ""`.
- 3-kernel Palomar `lake comparator`: `judgement: accepted`, `Lean default: success`, `nanoda: success`, `con-ron: accepted 9594 declarations (--verified)`.
