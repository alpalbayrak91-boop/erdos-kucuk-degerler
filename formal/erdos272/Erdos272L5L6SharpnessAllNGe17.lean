import FormalConjectures.ErdosProblems.«272»
import Erdos272L5FourAvoidersTheorem
import Erdos272L6Witness17Card134

/-!
# Erdős Problem 272: Unified L5+L6 Sharpness for All `N ≥ 17`

Combines the universal four-avoiders upper bound (`Erdos272L5FourAvoidersTheorem`, Layer L5)
with the explicit `N = 17, z = 9, |G| = 134` witness (`Erdos272L6Witness17Card134`, Layer L6)
and the deficit-preserving step-extension induction (`exists_avoider_family_preserving_deficit_ge`)
to establish exact sharpness `M_4(N) = N.choose 2 - 2` for every `N ≥ 17`, without modifying
`FormalConjectures.ErdosProblems.«272»`.
-/

namespace Erdos272

open Finset

/-- Concrete `N = 17, z = 9` avoider set `Q_17` with complement `{1, 7, 10, 13}` of size 4. -/
private def q17Sharp : Finset ℕ := {2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17}

private lemma q17Sharp_sub_Icc : q17Sharp ⊆ Finset.Icc 1 17 := by decide
private lemma nine_not_mem_q17Sharp : (9 : ℕ) ∉ q17Sharp := by decide
private lemma q17Sharp_comp_card : ((Finset.Icc 1 17 \ {9}) \ q17Sharp).card = 4 := by decide

/-- Exact sharpness at `(N = 17, z = 9, Q_17)`: every valid avoider family has size `≤ 134`,
and an explicit family of size `134 = 17.choose 2 - 2` exists. -/
theorem card_eq_134_sharp_at_17_9 :
    (∀ G : Finset (Finset ℕ),
      IsArithInterSet 17 G → (∀ S ∈ G, 9 ∈ S) →
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ q17Sharp)).IsAPOfLength l) →
      G.card ≤ 134) ∧
    (∃ G : Finset (Finset ℕ),
      IsArithInterSet 17 G ∧ (∀ S ∈ G, 9 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ q17Sharp)).IsAPOfLength l) ∧
      G.card = 134) := by
  refine ⟨?_, exists_avoider_family_17_9_card_134⟩
  intro G hG h9 hmeet
  exact card_le_134_of_avoider_17_9 G hG h9 hmeet

/-- Universal L5+L6 constructive sharpness witness: for every `N ≥ 17`, there exists a
`c = 4` avoider configuration `(z = 9, Q, G)` achieving `G.card = N.choose 2 - 2`. -/
theorem exists_four_avoider_family_card_choose_two_sub_two_all_ge_17 (N : ℕ) (hN : 17 ≤ N) :
    ∃ Q G,
      Q ⊆ Finset.Icc 1 N ∧ (9 : ℕ) ∉ Q ∧
      ((Finset.Icc 1 N \ {9}) \ Q).card = 4 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, 9 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 2 := by
  have h9Icc : (9 : ℕ) ∈ Finset.Icc 1 17 := by decide
  have hex17 : ∃ Q₀ G₀,
      Q₀ ⊆ Finset.Icc 1 17 ∧ (9 : ℕ) ∉ Q₀ ∧
      ((Finset.Icc 1 17 \ {9}) \ Q₀).card = 4 ∧
      IsArithInterSet 17 G₀ ∧ (∀ S ∈ G₀, 9 ∈ S) ∧
      (∀ S ∈ G₀, ∃ l > 0, (SetLike.coe (S ∩ Q₀)).IsAPOfLength l) ∧
      G₀.card + 2 = (17 : ℕ).choose 2 := by
    obtain ⟨G₀, hG₀, h9₀, hmeet₀, hcard₀⟩ := exists_avoider_family_17_9_card_134
    refine ⟨q17Sharp, G₀, q17Sharp_sub_Icc, nine_not_mem_q17Sharp, q17Sharp_comp_card,
      hG₀, h9₀, hmeet₀, ?_⟩
    rw [hcard₀]
    rfl
  obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hdef⟩ :=
    exists_avoider_family_preserving_deficit_ge (N₀ := 17) (z := 9) (c := 4) (k := 2)
      h9Icc hex17 N hN
  refine ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, ?_⟩
  omega

/-- Unified exact extremal theorem (`M_4(N) = N.choose 2 - 2` for all `N ≥ 17`):
combines the L5 universal upper bound (`c ≥ 4 → G.card ≤ N.choose 2 - 2`) with the
L5+L6 inductive lower bound (`∃ c = 4` avoider family with `G.card = N.choose 2 - 2`). -/
theorem four_avoider_sharp_extremal_all_ge_17 (N : ℕ) (hN : 17 ≤ N) :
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
      G.card = N.choose 2 - 2) := by
  refine ⟨?_, ?_⟩
  · intro z Q G hG hz hQ hzQ hC4 hmeet
    exact card_le_choose_two_sub_two_of_sdiff_avoider_card_ge_four N z Q G hG hz hQ hzQ hC4 hmeet
  · obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩ :=
      exists_four_avoider_family_card_choose_two_sub_two_all_ge_17 N hN
    exact ⟨9, Q, G, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩

#print axioms Erdos272.card_eq_134_sharp_at_17_9
#print axioms Erdos272.exists_four_avoider_family_card_choose_two_sub_two_all_ge_17
#print axioms Erdos272.four_avoider_sharp_extremal_all_ge_17

end Erdos272
