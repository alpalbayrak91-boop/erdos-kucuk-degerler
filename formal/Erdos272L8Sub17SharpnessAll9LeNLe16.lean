import FormalConjectures.ErdosProblems.«272»
import Erdos272L5ThresholdNLe16Theorem
import Erdos272L7Sub17AndFiveAvoidersSharpness
import Erdos272L5L6SharpnessAllNGe17

/-!
# Erdős Problem 272: Layer L8 — Sub-17 Exact Sharpness (`9 ≤ N ≤ 16`, `c = 4` and `13 ≤ N ≤ 16`, `c = 5`) and Complete `N ≥ 9` Phase Transition

Combines the verified `Erdos272` chain on top of `FormalConjectures.ErdosProblems.«272»` without
modifying any upstream definition:

1. `four_avoider_sharp_extremal_all_9_to_16`:
   exact sharpness `M_4(N) = N.choose 2 - 3` for every `9 ≤ N ≤ 16`
   (`33, 42, 52, 63, 75, 88, 102, 117`), pairing the `5 ≤ N ≤ 16` / `N ≤ 16` universal upper bound
   (`Erdos272L5ThresholdNLe16Theorem`) with the constructive `N ≥ 9, c = 4` witness family
   (`Erdos272L7Sub17AndFiveAvoidersSharpness`).
2. `four_avoider_complete_phase_transition_all_ge_9`:
   unified exact dichotomy for all `N ≥ 9`: `M_4(N) = N.choose 2 - 3` on `9 ≤ N ≤ 16` and
   `M_4(N) = N.choose 2 - 2` on `N ≥ 17` (`Erdos272L5L6SharpnessAllNGe17`).
3. `five_avoider_sharp_extremal_all_13_to_16`:
   exact five-avoiders sharpness `M_5(N) = N.choose 2 - 3` for every `13 ≤ N ≤ 16`
   (`75, 88, 102, 117`), pairing the `c ≥ 5 → c ≥ 4` upper bound with the constructive
   `N ≥ 13, c = 5` witness family.
4. `five_avoider_degree_le_choose_two_sub_three_le_sixteen`:
   degree corollary for `N ≤ 16` and `c ≥ 5`.

Scope of `decide`: this module uses zero `decide` calls; every theorem in this module is proved
structurally from the imported layers without proof placeholders or compiler-bypassing evaluation.
-/

namespace Erdos272

open Finset

/-- Exact sub-17 four-avoiders extremal theorem (`M_4(N) = N.choose 2 - 3` for all `9 ≤ N ≤ 16`):
every `c ≥ 4` avoider configuration obeys `G.card ≤ N.choose 2 - 3`, and an explicit `c = 4`
configuration attains `G.card = N.choose 2 - 3`. -/
theorem four_avoider_sharp_extremal_all_9_to_16 (N : ℕ) (hN9 : 9 ≤ N) (hN16 : N ≤ 16) :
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

/-- Complete four-avoiders phase transition for all `N ≥ 9`:
on `9 ≤ N ≤ 16` the exact maximum is `N.choose 2 - 3`, and on `N ≥ 17` the exact maximum is
`N.choose 2 - 2`. -/
theorem four_avoider_complete_phase_transition_all_ge_9 (N : ℕ) (hN9 : 9 ≤ N) :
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
  ⟨fun hN16 ↦ four_avoider_sharp_extremal_all_9_to_16 N hN9 hN16,
   fun hN17 ↦ four_avoider_sharp_extremal_all_ge_17 N hN17⟩

/-- Exact sub-17 five-avoiders extremal theorem (`M_5(N) = N.choose 2 - 3` for all `13 ≤ N ≤ 16`):
every `c ≥ 5` avoider configuration obeys `G.card ≤ N.choose 2 - 3`, and an explicit `c = 5`
configuration attains `G.card = N.choose 2 - 3` (`75, 88, 102, 117`). -/
theorem five_avoider_sharp_extremal_all_13_to_16 (N : ℕ) (hN13 : 13 ≤ N) (hN16 : N ≤ 16) :
    (∀ z Q G,
      IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
      Q ⊆ Finset.Icc 1 N → z ∉ Q →
      5 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
      G.card ≤ N.choose 2 - 3) ∧
    (∃ z Q G,
      z ∈ Finset.Icc 1 N ∧ Q ⊆ Finset.Icc 1 N ∧ z ∉ Q ∧
      ((Finset.Icc 1 N \ {z}) \ Q).card = 5 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, z ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 3) := by
  refine ⟨?_, ?_⟩
  · intro z Q G hG hz hQ hzQ hC5 hmeet
    exact card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_four_le_sixteen
      N z Q G hN16 hG hz hQ hzQ (by omega) hmeet
  · obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩ :=
      exists_five_avoider_family_card_choose_two_sub_three_all_ge_13 N hN13
    exact ⟨7, Q, G, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩

/-- Degree corollary for five-avoiders on `N ≤ 16`: if `Q ∈ A`, `z ∉ Q`, and
`|([1, N] \ {z}) \ Q| ≥ 5`, then `z` belongs to at most `N.choose 2 - 3` members of `A`. -/
theorem five_avoider_degree_le_choose_two_sub_three_le_sixteen
    (N z : ℕ) (A : Finset (Finset ℕ)) (Q : Finset ℕ)
    (hN16 : N ≤ 16)
    (hA : IsArithInterSet N A) (hQA : Q ∈ A) (hzQ : z ∉ Q)
    (hC5 : 5 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card) :
    (A.filter fun S ↦ z ∈ S).card ≤ N.choose 2 - 3 :=
  card_filter_mem_le_choose_two_sub_three_of_avoider_mem_le_sixteen
    N z A Q hN16 hA hQA hzQ (by omega)

#print axioms Erdos272.four_avoider_sharp_extremal_all_9_to_16
#print axioms Erdos272.four_avoider_complete_phase_transition_all_ge_9
#print axioms Erdos272.five_avoider_sharp_extremal_all_13_to_16
#print axioms Erdos272.five_avoider_degree_le_choose_two_sub_three_le_sixteen

end Erdos272
