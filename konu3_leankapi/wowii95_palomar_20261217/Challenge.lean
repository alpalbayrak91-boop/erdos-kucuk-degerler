module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

/-- Check if a list of vertices forms an induced path in `G`. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of a graph: The number of vertices of a largest induced path of the graph. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture95

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 95 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture95.lean`,
upstream HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`, blob SHA
`f1356847afefa3459a3cc09071d8d3dbcf977540`):
Refutes the claim that for every simple connected graph `G`,
`indepNum G <= ceil(largestInducedForestSize G - log(path G))`.
-/
theorem conjecture95 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℤ) ≤ ⌈(G.largestInducedForestSize : ℝ) - Real.log G.path⌉ := by
  sorry

end WrittenOnTheWallII.GraphConjecture95
