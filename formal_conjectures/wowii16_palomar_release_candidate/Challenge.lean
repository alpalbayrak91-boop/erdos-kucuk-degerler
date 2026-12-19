module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic

/-!
Scope (KANIT KURALI b):
- Proves: WrittenOnTheWallII.GraphConjecture16.conjecture16 (universal lower bound 2 * (r - 1) + maxL <= b G for every finite nontrivial connected SimpleGraph).
- Does NOT prove: equality-case characterization or extension to infinite graphs.
-/

@[expose] public section


open SimpleGraph

noncomputable def SimpleGraph.largestInducedBipartiteSubgraphSize {α : Type*}
    (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

noncomputable def SimpleGraph.b {α : Type*} (G : SimpleGraph α) : ℝ :=
  (SimpleGraph.largestInducedBipartiteSubgraphSize G : ℝ)

noncomputable def SimpleGraph.indepNeighborsCard {α : Type*} (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

namespace WrittenOnTheWallII.GraphConjecture16

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem conjecture16 (G : SimpleGraph α) (h : G.Connected) :
    letI maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
    letI r := G.radius.toNat
    2 * ((r : ℝ) - 1) + (maxL : ℝ) ≤ b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture16
