module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/--
Helper function: Performs one step of the Havel-Hakimi reduction on a degree sequence.
Assumes the input list `s` is sorted descending.
Removes the first element `d`, decrements the next `d` elements by 1, and re-sorts the list descending.

Note: when `s` is the list of vertices arising from a simple graph, if the first index is `s` then
the degree list always has length at least `s+1` so this makes sense.
-/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    -- Split the rest into the part to decrement (first d elements) and the remaining part.
    let (to_decrement, remaining) := rest.splitAt d
    -- Decrement the elements
    let decremented := to_decrement.map (· - 1)
    -- Combine and re-sort descending.
    (decremented ++ remaining).mergeSort (· ≥ ·)

/--
`havelHakimiStep` drops the list length by exactly one on a nonempty list:
`(havelHakimiStep (d :: rest)).length = rest.length`. `splitAt` partitions `rest`,
and `map`, `++`, and `mergeSort` all preserve the total length while the head `d`
is dropped. This is the termination measure for the well-founded `residueAux` below.
-/
theorem havelHakimiStep_length_cons (d : ℕ) (rest : List ℕ) :
    (havelHakimiStep (d :: rest)).length = rest.length := by
  rw [havelHakimiStep, List.splitAt_eq, List.length_mergeSort, List.length_append, List.length_map, ← List.length_append, List.take_append_drop]

/--
Auxiliary function to calculate the residue recursively.
Applies Havel-Hakimi steps until the sequence consists only of zeros or is empty.
Defined by well-founded recursion on the list length (via `havelHakimiStep_length_cons`),
so that it admits equational and inductive reasoning.
-/
def residueAux : List ℕ → ℕ
  | [] => 0        -- Empty sequence, residue is 0.
  | 0 :: s => 1 + s.length -- If the largest degree is 0 (and the list is sorted), all are 0.
  | d :: rest => residueAux (havelHakimiStep (d :: rest)) -- Apply one reduction step and recurse.
termination_by l => l.length
decreasing_by
  change (havelHakimiStep (d :: rest)).length < rest.length + 1
  rw [havelHakimiStep_length_cons]
  exact Nat.lt_succ_self rest.length

/--
Computes the residue of a graph `G`, i.e. the number of zeros remaining after iteratively
applying the Havel-Hakimi algorithm to the degree sequence until all remaining degrees are zero.
Starts with the descending degree sequence and applies the Havel-Hakimi process.
-/
noncomputable def residue (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- Get the degree sequence sorted in descending order and apply `residueAux`.
  residueAux ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·))

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture110

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 110 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture110.lean`,
upstream HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`,
blob SHA `423a82b16b861b1107022711909823aa6a8e2c74`):
Refutes the claim that for every simple connected graph `G` on at least two vertices,
`alpha(G) <= floor((residue(G) + 1) * lamAvg(G) - 1)`.
-/
theorem conjecture110 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let lamAvg := (∑ v, (indepNeighborsCard G v : ℝ)) / Fintype.card α
      (G.indepNum : ℤ) ≤ ⌊((residue G : ℝ) + 1) * lamAvg - 1⌋ := by
  sorry

end WrittenOnTheWallII.GraphConjecture110
