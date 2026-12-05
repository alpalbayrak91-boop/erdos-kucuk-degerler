import FormalConjectures.ErdosProblems.«272»
import Erdos272L5ThresholdNLe16Theorem
import Erdos272L7Sub17AndFiveAvoidersSharpness
import Erdos272L5L6SharpnessAllNGe17

/-!
# Erdős Problem 272: Layer L8 — Sub-17 Four-Avoiders Upper Bound (`5 ≤ N ≤ 16`) and Exact Plateau (`9 ≤ N ≤ 16`)

Combines the structural sub-17 upper bound (`Erdos272L5ThresholdNLe16Theorem`, `N ≤ 16, c ≥ 4 → G.card ≤ N.choose 2 - 3`)
with the Layer L7 constructive `c = 4` family (`Erdos272L7Sub17AndFiveAvoidersSharpness`, `N ≥ 9, G.card = N.choose 2 - 3`)
and the Layer L5+L6 unified `N ≥ 17` sharpness theorem (`Erdos272L5L6SharpnessAllNGe17`, `M_4(N) = N.choose 2 - 2`)
without modifying `FormalConjectures.ErdosProblems.«272»`:

1. `four_avoider_upper_bound_five_to_sixteen`: for every `5 ≤ N ≤ 16`, every `c ≥ 4` avoider
   configuration obeys `G.card ≤ N.choose 2 - 3`.
2. `four_avoider_sharp_extremal_nine_to_sixteen`: exact sub-17 plateau characterization
   `M_4(N) = N.choose 2 - 3` for every `9 ≤ N ≤ 16` (`33, 42, 52, 63, 75, 88, 102, 117`).
3. `four_avoider_phase_transition_all_ge_nine`: complete exact phase-transition theorem for all
   `N ≥ 9` (`M_4(N) = N.choose 2 - 3` on `9 ≤ N ≤ 16` and `M_4(N) = N.choose 2 - 2` on `N ≥ 17`).

No `sorry`, no `native_decide`, no `decide` in this bridge module; all theorems are purely structural.
-/

namespace Erdos272

open Finset

/-- Layer L8 upper bound (`5 ≤ N ≤ 16`): whenever `5 ≤ N`, `N ≤ 16`, and
`|([1, N] \ {z}) \ Q| ≥ 4`, any AP-intersecting family `G` of subsets containing `z` that each
intersect `Q` in a nonempty arithmetic progression satisfies `G.card ≤ N.choose 2 - 3`. -/
theorem four_avoider_upper_bound_five_to_sixteen
    (N z : ℕ) (Q : Finset ℕ) (G : Finset (Finset ℕ))
    (hN5 : 5 ≤ N) (hN16 : N ≤ 16)
    (hG : IsArithInterSet N G) (hz : ∀ S ∈ G, z ∈ S)
    (hQ : Q ⊆ Finset.Icc 1 N) (hzQ : z ∉ Q)
    (hC4 : 4 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card)
    (hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) :
    G.card ≤ N.choose 2 - 3 :=
  card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_four_five_to_sixteen
    N z Q G hN5 hN16 hG hz hQ hzQ hC4 hmeet

/-- Exact sub-17 four-avoiders plateau (`9 ≤ N ≤ 16`): `M_4(N) = N.choose 2 - 3`, pairing the
universal `c ≥ 4` upper bound `G.card ≤ N.choose 2 - 3` with the Layer L7 constructive `c = 4`
witness family of cardinality `N.choose 2 - 3`. -/
theorem four_avoider_sharp_extremal_nine_to_sixteen
    (N : ℕ) (hN9 : 9 ≤ N) (hN16 : N ≤ 16) :
    (∀ z Q G,
      IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
      Q ⊆ Finset.Icc 1 N → z ∉ Q →
      4 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
      G.card ≤ N.choose 2 - 3) ∧
    (∃ z Q G,
      z ∈ Finset.Icc 1 N ∧ Q ⊆ Finset.Icc 1 N ∧ z ∉ Q ∧
      ((Finset.Icc 1 N \ {z}) \ Q).card = 4 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, z ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 3) := by
  refine ⟨?_, ?_⟩
  · intro z Q G hG hz hQ hzQ hC4 hmeet
    exact card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_four_le_sixteen
      N z Q G hN16 hG hz hQ hzQ hC4 hmeet
  · obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩ :=
      exists_four_avoider_family_card_choose_two_sub_three_all_ge_9 N hN9
    exact ⟨5, Q, G, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩

/-- Complete exact phase-transition characterization of `M_4(N)` for all `N ≥ 9`:
`M_4(N) = N.choose 2 - 3` for `9 ≤ N ≤ 16` and `M_4(N) = N.choose 2 - 2` for `17 ≤ N`. -/
theorem four_avoider_phase_transition_all_ge_nine (N : ℕ) (hN9 : 9 ≤ N) :
    (N ≤ 16 →
      (∀ z Q G,
        IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
        Q ⊆ Finset.Icc 1 N → z ∉ Q →
        4 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
        (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
        G.card ≤ N.choose 2 - 3) ∧
      (∃ z Q G,
        z ∈ Finset.Icc 1 N ∧ Q ⊆ Finset.Icc 1 N ∧ z ∉ Q ∧
        ((Finset.Icc 1 N \ {z}) \ Q).card = 4 ∧
        IsArithInterSet N G ∧ (∀ S ∈ G, z ∈ S) ∧
        (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
        G.card = N.choose 2 - 3)) ∧
    (17 ≤ N →
      (∀ z Q G,
        IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
        Q ⊆ Finset.Icc 1 N → z ∉ Q →
        4 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
        (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
        G.card ≤ N.choose 2 - 2) ∧
      (∃ z Q G,
        z ∈ Finset.Icc 1 N ∧ Q ⊆ Finset.Icc 1 N ∧ z ∉ Q ∧
        ((Finset.Icc 1 N \ {z}) \ Q).card = 4 ∧
        IsArithInterSet N G ∧ (∀ S ∈ G, z ∈ S) ∧
        (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
        G.card = N.choose 2 - 2)) :=
  ⟨fun hN16 ↦ four_avoider_sharp_extremal_nine_to_sixteen N hN9 hN16,
   fun hN17 ↦ four_avoider_sharp_extremal_all_ge_17 N hN17⟩

#print axioms Erdos272.four_avoider_upper_bound_five_to_sixteen
#print axioms Erdos272.four_avoider_sharp_extremal_nine_to_sixteen
#print axioms Erdos272.four_avoider_phase_transition_all_ge_nine

end Erdos272
