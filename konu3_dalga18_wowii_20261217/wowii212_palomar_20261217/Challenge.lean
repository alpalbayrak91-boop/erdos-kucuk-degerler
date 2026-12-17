module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture212

open SimpleGraph

/--
WOWII Conjecture 212 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture212.lean`,
upstream SHA `647d51bbda742eb400a5e5475a57ee212e98b509`):
Refutes the claim that every simple connected graph `G` on `n > 1` vertices satisfying
`2 * (median(Gᶜ) - 1) ≤ |N(A) \ A|` (where `A` is the set of vertices of minimum degree)
admits a Hamiltonian path.
-/
theorem conjecture212 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let d := degreeSequence Gᶜ
      let n := Fintype.card α
      let median : ℝ :=
        if Odd n then d.getD (n / 2) 0 else (d.getD (n / 2 - 1) 0 + d.getD (n / 2) 0) / 2
      let A := Finset.univ.filter fun v => G.degree v = G.minDegree
      let NA := Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v
      2 * (median - 1) ≤ (NA \ A).card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end WrittenOnTheWallII.GraphConjecture212
