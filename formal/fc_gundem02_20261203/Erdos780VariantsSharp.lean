/-
# Erdos780.erdos_780.variants.sharp (IS-GUNDEM-02 / SAAT-mahokardas1-202612030250)

* Upstream target: google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/780.lean
* What this file proves: Universal sharpness construction `erdos_780.variants.sharp` for all k >= 1, r >= 1, t >= 1,
  giving an explicit t-colouring of K_n^(r) on n = k*r - 1 + (t - 1)*(k - 1) vertices with no k pairwise disjoint
  monochromatic r-edges (handling k = 1 separately and partitioning into X_0 of size k*r - 1 plus t - 1 blocks of size k - 1).
* What this file does NOT prove: Does NOT prove the Alon-Frankl-Lovasz theorem `erdos_780`.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace Erdos780

theorem erdos_780.variants.sharp (k r t : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ∃ c : {e : Finset (Fin (k * r - 1 + (t - 1) * (k - 1))) // e.card = r} → Fin t,
      ¬ ∃ (i : Fin t) (e : Fin k → {e : Finset (Fin (k * r - 1 + (t - 1) * (k - 1))) //
          e.card = r}), (∀ j, c (e j) = i) ∧ Pairwise fun a b ↦ Disjoint (e a).1 (e b).1 := by
  classical
  set n := k * r - 1 + (t - 1) * (k - 1) with hn_def
  by_cases hk1 : k = 1
  · refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    rintro ⟨i, e, -, -⟩
    have hcard := (e ⟨0, by omega⟩).2
    have hle : (e ⟨0, by omega⟩).1.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [hcard, Finset.card_univ, Fintype.card_fin] at hle
    rw [hn_def, hk1] at hle
    omega
  · have hk2 : 2 ≤ k := by omega
    let c : {e : Finset (Fin n) // e.card = r} → Fin t := fun e =>
      if h : ∃ v ∈ e.1, k * r - 1 ≤ v.val then
        let v := Classical.choose h
        ⟨1 + (v.val - (k * r - 1)) / (k - 1), by
          have hv := (Classical.choose_spec h).2
          have hlt : v.val < n := v.isLt
          have hdiv : (v.val - (k * r - 1)) / (k - 1) < t - 1 := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]
            omega
          omega⟩
      else ⟨0, by omega⟩
    refine ⟨c, ?_⟩
    rintro ⟨i, e, hcol, hdisj⟩
    by_cases hi0 : i.val = 0
    · -- Every edge lies inside X_0 = {v : Fin n | v.val < k * r - 1}
      have hsub : ∀ j : Fin k, (e j).1 ⊆ Finset.univ.filter (fun v : Fin n => v.val < k * r - 1) := by
        intro j v hv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        push Not at hge
        have hex : ∃ w ∈ (e j).1, k * r - 1 ≤ w.val := ⟨v, hv, hge⟩
        have hc : (c (e j)).val = 1 + ((Classical.choose hex).val - (k * r - 1)) / (k - 1) := by
          dsimp only [c]; split_ifs; rfl
        have hcj : (c (e j)).val = i.val := congrArg Fin.val (hcol j)
        have h0 : 1 + ((Classical.choose hex).val - (k * r - 1)) / (k - 1) = 0 := by rw [← hc, hcj, hi0]
        simp at h0
      have hbu : (Finset.univ.biUnion (fun j : Fin k => (e j).1)) ⊆
          Finset.univ.filter (fun v : Fin n => v.val < k * r - 1) := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨j, -, hvj⟩
        exact hsub j hvj
      have hcard_bu : (Finset.univ.biUnion (fun j : Fin k => (e j).1)).card = k * r := by
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (fun j _ => (e j).2)]; simp
        · intro a _ b _ hab
          exact hdisj hab
      have hcard_x0 : (Finset.univ.filter (fun v : Fin n => v.val < k * r - 1)).card ≤ k * r - 1 := by
        let f : Fin n → ℕ := Fin.val
        have hinj : Set.InjOn f (Finset.univ.filter (fun v : Fin n => v.val < k * r - 1) : Set (Fin n)) :=
          fun _ _ _ _ h => Fin.ext h
        rw [← Finset.card_image_of_injOn hinj]
        calc ((Finset.univ.filter (fun v : Fin n => v.val < k * r - 1)).image f).card
            ≤ (Finset.range (k * r - 1)).card := by
              apply Finset.card_le_card
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨v, hv, rfl⟩
              rw [Finset.mem_filter] at hv
              exact Finset.mem_range.mpr hv.2
          _ = k * r - 1 := Finset.card_range _
      have hle := Finset.card_le_card hbu
      rw [hcard_bu] at hle
      have hkr_pos : 1 ≤ k * r := Nat.mul_pos (by omega) (by omega)
      omega
    · -- i.val >= 1: every edge has a vertex in X_{i.val} of size k - 1
      have hex_j : ∀ j : Fin k, ∃ v ∈ (e j).1,
          k * r - 1 + (i.val - 1) * (k - 1) ≤ v.val ∧
          v.val < k * r - 1 + i.val * (k - 1) := by
        intro j
        have hcj := congrArg Fin.val (hcol j)
        by_cases hex : ∃ v ∈ (e j).1, k * r - 1 ≤ v.val
        · refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, ?_, ?_⟩
          · have hge := (Classical.choose_spec hex).2
            have hcval : (c (e j)).val = 1 + ((Classical.choose hex).val - (k * r - 1)) / (k - 1) := by
              dsimp only [c]; split_ifs; rfl
            have hq : ((Classical.choose hex).val - (k * r - 1)) / (k - 1) = i.val - 1 := by omega
            have hmul := Nat.div_mul_le_self ((Classical.choose hex).val - (k * r - 1)) (k - 1)
            rw [hq] at hmul
            omega
          · have hge := (Classical.choose_spec hex).2
            have hcval : (c (e j)).val = 1 + ((Classical.choose hex).val - (k * r - 1)) / (k - 1) := by
              dsimp only [c]; split_ifs; rfl
            have hq : ((Classical.choose hex).val - (k * r - 1)) / (k - 1) = i.val - 1 := by omega
            have hlt : (Classical.choose hex).val - (k * r - 1) < (((Classical.choose hex).val - (k * r - 1)) / (k - 1) + 1) * (k - 1) := by
              have := Nat.lt_div_mul_add (a := (Classical.choose hex).val - (k * r - 1)) (b := k - 1) (by omega)
              nlinarith
            rw [hq] at hlt
            have : i.val - 1 + 1 = i.val := by omega
            rw [this] at hlt
            omega
        · have hcval : (c (e j)).val = 0 := by dsimp only [c]; split_ifs; rfl
          omega
      let g : Fin k → ℕ := fun j => (Classical.choose (hex_j j)).val - (k * r - 1 + (i.val - 1) * (k - 1))
      have hg_lt : ∀ j : Fin k, g j < k - 1 := by
        intro j
        have hspec := Classical.choose_spec (hex_j j)
        dsimp only [g]
        have hmul_eq : i.val * (k - 1) = (i.val - 1) * (k - 1) + (k - 1) := by
          have : i.val = (i.val - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.add_mul, Nat.one_mul]
        omega
      have hg_inj : Function.Injective g := by
        intro a b hab
        by_contra hne
        have ha := Classical.choose_spec (hex_j a)
        have hb := Classical.choose_spec (hex_j b)
        have hveq : Classical.choose (hex_j a) = Classical.choose (hex_j b) := by
          apply Fin.ext
          dsimp only [g] at hab
          omega
        have hdis := Finset.disjoint_left.mp (hdisj hne) ha.1
        rw [hveq] at hdis
        exact hdis hb.1
      have hcard_le : Fintype.card (Fin k) ≤ Fintype.card (Fin (k - 1)) :=
        Fintype.card_le_of_injective (fun j => ⟨g j, hg_lt j⟩) (fun a b h => hg_inj (congrArg Fin.val h))
      simp only [Fintype.card_fin] at hcard_le
      omega

end Erdos780

