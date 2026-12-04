/-
Upstream target:
  google-deepmind/formal-conjectures
  File: FormalConjectures/GreensOpenProblems/22.lean
  Theorem: Green22.green_22.variants.lower_nine
  Reference: Ben Green, "100 open problems" (Problem 22).

What is proved in this file:
  Using the exact definition of `Green22.HasMonochromaticSumProduct` from
  `FormalConjectures/GreensOpenProblems/22.lean`, we prove
  `Green22.green_22.variants.lower_nine`:
    `∀ r : ℕ, r ≠ 0 → ∀ N : ℕ, (∀ c : Icc 1 N → Fin r, HasMonochromaticSumProduct N r c) → 9 ≤ N`.

What is NOT proved in this file:
  This file does not prove the Green-Sawhney upper bound, Moreira's infinite
  theorem, or the open improvement problem `green_22`.
-/
import Mathlib.Order.Interval.Finset.Nat

open Finset

namespace Green22

/--
The monochromatic sum-product property: a colouring $c$ of $\{1, \ldots, N\}$ has a pair $(x, y)$
with $x, y \geq 3$ such that $x + y$ and $xy$ are both in $\{1, \ldots, N\}$ and receive the same
colour.
-/
def HasMonochromaticSumProduct (N : ℕ) (r : ℕ) (coloring : Icc 1 N → Fin r) : Prop :=
  ∃ x y : ℕ, 3 ≤ x ∧ 3 ≤ y ∧
    ∃ h_sum : x + y ∈ Icc 1 N, ∃ h_prod : x * y ∈ Icc 1 N,
      coloring ⟨x + y, h_sum⟩ = coloring ⟨x * y, h_prod⟩

/--
Since $x, y \geq 3$, we must have $xy \geq 9$, so every $N$ such that all $r$-colourings of
$\{1, \ldots, N\}$ have the monochromatic sum-product property is at least $9$.
-/
theorem green_22.variants.lower_nine : ∀ r : ℕ, r ≠ 0 →
    ∀ N : ℕ, (∀ c : Icc 1 N → Fin r, HasMonochromaticSumProduct N r c) → 9 ≤ N := by
  intro r hr N hN
  obtain ⟨x, y, hx, hy, _, hprod, _⟩ := hN (fun _ => ⟨0, Nat.pos_of_ne_zero hr⟩)
  have hle : x * y ≤ N := (Finset.mem_Icc.mp hprod).2
  have h9 : 9 ≤ x * y := Nat.mul_le_mul hx hy
  exact le_trans h9 hle

#print axioms green_22.variants.lower_nine

end Green22
