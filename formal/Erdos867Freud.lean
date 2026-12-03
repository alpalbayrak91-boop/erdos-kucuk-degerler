import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Erdős Problem 867 — Freud (1993) 19/36 Lower Bound & Disproof of `erdos_867`

- **Proves:** `Erdos867.erdos_867.variants.freud` (for all `ε > 0`, eventually `∃ A ⊆ Icc 1 N`,
  `ConsecutiveSumFree A` with `(19/36 - ε) * N ≤ A.card`) and `Erdos867.erdos_867`
  (`¬ ∃ C : ℝ, ∀ N, ∀ A ⊆ Icc 1 N, ConsecutiveSumFree A → (A.card : ℝ) ≤ N / 2 + C`),
  directly against the upstream `google-deepmind/formal-conjectures` definition of
  `ConsecutiveSumFree` (`Finset.Icc m n ∩ A`).
- **Does NOT prove:** `erdos_867.variants.adenwalla`,
  `erdos_867.variants.coppersmith_phillips_lower_bound` (`13/24`), or
  `erdos_867.variants.coppersmith_phillips_upper_bound` (`2/3 - 1/512`).
- **Verification target:** Lean 4.33.1 (`google-deepmind/formal-conjectures` pin),
  `-DwarningAsError=true`, standard axioms `[propext, Classical.choice, Quot.sound]`,
  no `sorry`, no `decide`-only finite checks.
-/

open Filter

namespace Erdos867

/-- Upstream `google-deepmind/formal-conjectures` definition of `ConsecutiveSumFree`. -/
def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ A).card → (∑ a ∈ Finset.Icc m n ∩ A, a) ∉ A

private def freudA (y : ℕ) : Finset ℕ := Finset.Icc (32 * y - 4) (36 * y - 4)

private def freudB (y : ℕ) : Finset ℕ :=
  (Finset.Icc (48 * y - 5) (54 * y - 7)).filter (fun k => ¬ 3 ∣ k)

private def freudC (y : ℕ) : Finset ℕ :=
  (Finset.Icc (64 * y - 6) (72 * y - 10)).filter (fun k => 2 ∣ k)

private def freudD (y : ℕ) : Finset ℕ := Finset.Icc (72 * y - 6) (144 * y - 12)

private def freudDel1 (y : ℕ) : Finset ℕ :=
  (Finset.Icc (96 * y - 9) (108 * y - 15)).filter (fun k => 3 ∣ k)

private def freudDel2 (y : ℕ) : Finset ℕ :=
  (Finset.Icc (128 * y - 10) (144 * y - 22)).filter (fun k => k % 4 = 2)

private def freudDel3 (y : ℕ) : Finset ℕ :=
  {84 * y - 9, 120 * y - 14, 132 * y - 13, 118 * y - 13, 144 * y - 16}

private def freudDel (y : ℕ) : Finset ℕ := freudDel1 y ∪ freudDel2 y ∪ freudDel3 y

private def freudSet (y : ℕ) : Finset ℕ :=
  freudA y ∪ freudB y ∪ freudC y ∪ (freudD y \ freudDel y)

private lemma freudSet_subset (y : ℕ) (hy : 1 ≤ y) :
    freudSet y ⊆ Finset.Icc 1 (144 * y - 12) := by
  intro x hx
  simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  omega

private lemma freudSet_card_ge (y : ℕ) (hy : 1 ≤ y) :
    76 * y - 7 ≤ (freudSet y).card := by
  have hAB : Disjoint (freudA y) (freudB y) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [freudA, freudB, Finset.mem_Icc, Finset.mem_filter] at hxA hxB
    omega
  have hABC : Disjoint (freudA y ∪ freudB y) (freudC y) := by
    rw [Finset.disjoint_left]
    intro x hxAB hxC
    simp only [freudA, freudB, freudC, Finset.mem_union, Finset.mem_Icc, Finset.mem_filter] at hxAB hxC
    omega
  have hABCD : Disjoint (freudA y ∪ freudB y ∪ freudC y) (freudD y \ freudDel y) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_Icc, Finset.mem_filter] at hx1 hx2
    omega
  have hcard_union : (freudSet y).card =
      (freudA y).card + (freudB y).card + (freudC y).card + (freudD y \ freudDel y).card := by
    simp only [freudSet]
    rw [Finset.card_union_of_disjoint hABCD, Finset.card_union_of_disjoint hABC,
      Finset.card_union_of_disjoint hAB]
  have hA : (freudA y).card = 4 * y + 1 := by
    simp only [freudA, Nat.card_Icc]
    omega
  have hB : 4 * y ≤ (freudB y).card := by
    have hsub : (Finset.Icc (48 * y - 5) (54 * y - 7)).filter (fun k => 3 ∣ k) ⊆
        (Finset.Icc (16 * y - 1) (18 * y - 3)).image (3 * ·) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hx ⊢
      rcases hx.2 with ⟨k, rfl⟩
      exact ⟨k, by omega, rfl⟩
    have h3 : ((Finset.Icc (48 * y - 5) (54 * y - 7)).filter (fun k => 3 ∣ k)).card ≤ 2 * y - 1 := by
      calc _ ≤ ((Finset.Icc (16 * y - 1) (18 * y - 3)).image (3 * ·)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc (16 * y - 1) (18 * y - 3)).card := Finset.card_image_le
        _ = 2 * y - 1 := by simp only [Nat.card_Icc]; omega
    have hpart : (freudB y).card +
        ((Finset.Icc (48 * y - 5) (54 * y - 7)).filter (fun k => 3 ∣ k)).card =
        (Finset.Icc (48 * y - 5) (54 * y - 7)).card := by
      rw [freudB, Finset.filter_not]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have htot : (Finset.Icc (48 * y - 5) (54 * y - 7)).card = 6 * y - 1 := by
      simp only [Nat.card_Icc]; omega
    omega
  have hC : 4 * y - 1 ≤ (freudC y).card := by
    have hsub : (Finset.Icc (32 * y - 3) (36 * y - 5)).image (2 * ·) ⊆ freudC y := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_Icc, freudC, Finset.mem_filter] at hx ⊢
      rcases hx with ⟨k, hk, rfl⟩
      exact ⟨by omega, ⟨k, rfl⟩⟩
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
    calc 4 * y - 1 = (Finset.Icc (32 * y - 3) (36 * y - 5)).card := by simp only [Nat.card_Icc]; omega
      _ = ((Finset.Icc (32 * y - 3) (36 * y - 5)).image (2 * ·)).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (freudC y).card := Finset.card_le_card hsub
  have hD : (freudD y).card = 72 * y - 5 := by
    simp only [freudD, Nat.card_Icc]; omega
  have hDel1 : (freudDel1 y).card ≤ 4 * y - 1 := by
    have hsub : freudDel1 y ⊆ (Finset.Icc (32 * y - 3) (36 * y - 5)).image (3 * ·) := by
      intro x hx
      simp only [freudDel1, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hx ⊢
      rcases hx.2 with ⟨k, rfl⟩
      exact ⟨k, by omega, rfl⟩
    calc (freudDel1 y).card ≤ ((Finset.Icc (32 * y - 3) (36 * y - 5)).image (3 * ·)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (32 * y - 3) (36 * y - 5)).card := Finset.card_image_le
      _ = 4 * y - 1 := by simp only [Nat.card_Icc]; omega
  have hDel2 : (freudDel2 y).card ≤ 4 * y - 2 := by
    have hsub : freudDel2 y ⊆ (Finset.Icc (32 * y - 3) (36 * y - 6)).image (fun k => 4 * k + 2) := by
      intro x hx
      simp only [freudDel2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hx ⊢
      exact ⟨x / 4, by omega, by omega⟩
    calc (freudDel2 y).card ≤ ((Finset.Icc (32 * y - 3) (36 * y - 6)).image (fun k => 4 * k + 2)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (32 * y - 3) (36 * y - 6)).card := Finset.card_image_le
      _ = 4 * y - 2 := by simp only [Nat.card_Icc]; omega
  have hDel3 : (freudDel3 y).card ≤ 5 := by
    simp only [freudDel3]
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))))))
  have hDel : (freudDel y).card ≤ 8 * y + 2 := by
    have h1 := Finset.card_union_le (freudDel1 y ∪ freudDel2 y) (freudDel3 y)
    have h2 := Finset.card_union_le (freudDel1 y) (freudDel2 y)
    simp only [freudDel]
    omega
  have hDsdiff : (freudD y).card - (freudDel y).card ≤ (freudD y \ freudDel y).card :=
    Finset.le_card_sdiff (freudDel y) (freudD y)
  omega

private lemma sum_ge_of_mem_pair {T : Finset ℕ} {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    a + b ≤ ∑ x ∈ T, x := by
  have hsub : ({a, b} : Finset ℕ) ⊆ T := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc a + b = ∑ x ∈ ({a, b} : Finset ℕ), x := by rw [Finset.sum_pair hab]
    _ ≤ ∑ x ∈ T, x := Finset.sum_le_sum_of_subset hsub

private lemma sum_ge_of_mem_triple {T : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a + b + c ≤ ∑ x ∈ T, x := by
  have hsub : ({a, b, c} : Finset ℕ) ⊆ T := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hsum : ∑ x ∈ ({a, b, c} : Finset ℕ), x = a + b + c := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; omega
  calc a + b + c = ∑ x ∈ ({a, b, c} : Finset ℕ), x := hsum.symm
    _ ≤ ∑ x ∈ T, x := Finset.sum_le_sum_of_subset hsub

private lemma exists_mem_ne_two {T : Finset ℕ} {a b : ℕ} (hcard : 3 ≤ T.card) :
    ∃ z ∈ T, z ≠ a ∧ z ≠ b := by
  have hpos : 0 < (T \ {a, b}).card := by
    have h1 := Finset.le_card_sdiff ({a, b} : Finset ℕ) T
    have h2 : ({a, b} : Finset ℕ).card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
    omega
  rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz.1, hz.2.1, hz.2.2⟩

private lemma sum_ge_card_mul_min {T : Finset ℕ} {L : ℕ} (hL : ∀ x ∈ T, L ≤ x) :
    T.card * L ≤ ∑ x ∈ T, x := by
  simpa [mul_comm] using Finset.card_nsmul_le_sum T _ _ hL

private lemma not_mem_freudSet_of_del1 {y s : ℕ} (hy : 1 ≤ y) (hs : s ∈ freudDel1 y) : s ∉ freudSet y := by
  intro h
  simp only [freudSet, freudA, freudB, freudC, freudD, freudDel, freudDel1,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at h hs
  rcases h with ((hA | hB) | hC) | ⟨_, hnotDel⟩
  · omega
  · omega
  · omega
  · exact hnotDel (Or.inl (Or.inl hs))

private lemma not_mem_freudSet_of_del2 {y s : ℕ} (hy : 1 ≤ y) (hs : s ∈ freudDel2 y) : s ∉ freudSet y := by
  intro h
  simp only [freudSet, freudA, freudB, freudC, freudD, freudDel, freudDel2,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at h hs
  rcases h with ((hA | hB) | hC) | ⟨_, hnotDel⟩
  · omega
  · omega
  · omega
  · exact hnotDel (Or.inl (Or.inr hs))

private lemma not_mem_freudSet_of_del3 {y s : ℕ} (hy : 1 ≤ y) (hs : s ∈ freudDel3 y) :
    s ∉ freudSet y := by
  intro h
  simp only [freudSet, freudA, freudB, freudC, freudD, freudDel, freudDel3,
    Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton] at h hs
  rcases h with ((hA | hB) | hC) | ⟨_, hnotDel⟩
  · omega
  · omega
  · omega
  · exact hnotDel (Or.inr hs)

private lemma freudSet_csf (y : ℕ) (hy : 1 ≤ y) : ConsecutiveSumFree (freudSet y) := by
  intro m n hcard hmem
  set T := Finset.Icc m n ∩ freudSet y with hT
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  set lo := T.min' hne
  set hi := T.max' hne
  have hlo_mem : lo ∈ T := Finset.min'_mem T hne
  have hhi_mem : hi ∈ T := Finset.max'_mem T hne
  have hlo_lt_hi : lo < hi := by
    by_contra hle
    have hle' : hi ≤ lo := Nat.le_of_not_lt hle
    have hsub : T ⊆ {lo} := by
      intro x hx
      have h1 : lo ≤ x := Finset.min'_le T x hx
      have h2 : x ≤ hi := Finset.le_max' T x hx
      simp only [Finset.mem_singleton]; omega
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hc
    omega
  have hbetween : ∀ x ∈ freudSet y, lo ≤ x → x ≤ hi → x ∈ T := by
    intro x hx h1 h2
    have hlo_icc := (Finset.mem_inter.mp hlo_mem).1
    have hhi_icc := (Finset.mem_inter.mp hhi_mem).1
    simp only [Finset.mem_Icc] at hlo_icc hhi_icc
    exact Finset.mem_inter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx⟩
  have hsum_le : ∑ a ∈ T, a ≤ 144 * y - 12 :=
    (Finset.mem_Icc.mp (freudSet_subset y hy hmem)).2
  have hlo_fs : lo ∈ freudSet y := (Finset.mem_inter.mp hlo_mem).2
  have hhi_fs : hi ∈ freudSet y := (Finset.mem_inter.mp hhi_mem).2
  have hlo_ge : ∀ x ∈ T, lo ≤ x := fun x hx => Finset.min'_le T x hx
  have hhi_le : ∀ x ∈ T, x ≤ hi := fun x hx => Finset.le_max' T x hx
  -- Case 1: lo ≥ 72 * y - 6 (T ⊆ D)
  by_cases hD_lo : 72 * y - 6 ≤ lo
  · have h2 := sum_ge_of_mem_pair hlo_mem hhi_mem (ne_of_lt hlo_lt_hi)
    omega
  -- Case 2: lo ∈ C (64 * y - 6 ≤ lo ≤ 72 * y - 10)
  by_cases hC_lo : 64 * y - 6 ≤ lo
  · have hlo_inC : lo ∈ freudC y := by
      simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_Icc] at hlo_fs ⊢
      rcases hlo_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> [omega; omega; exact hC; omega]
    have hlo_bounds : 64 * y - 6 ≤ lo ∧ lo ≤ 72 * y - 10 ∧ 2 ∣ lo := by
      simp only [freudC, Finset.mem_filter, Finset.mem_Icc] at hlo_inC; exact ⟨hlo_inC.1.1, hlo_inC.1.2, hlo_inC.2⟩
    by_cases hhi_C : hi ≤ 72 * y - 10
    · -- T ⊆ C
      have hhi_inC : hi ∈ freudC y := by
        simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_Icc] at hhi_fs ⊢
        rcases hhi_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> [omega; omega; exact hC; omega]
      have hhi_even : 2 ∣ hi := (Finset.mem_filter.mp hhi_inC).2
      by_cases hcard3 : 3 ≤ T.card
      · have hs := sum_ge_card_mul_min (L := 64 * y - 6) (fun x hx => by have := hlo_ge x hx; omega)
        have hmul : 3 * (64 * y - 6) ≤ T.card * (64 * y - 6) := Nat.mul_le_mul_right _ hcard3
        omega
      · have hcard2 : T.card = 2 := by omega
        have hnext_mem : lo + 2 ∈ freudSet y := by
          have hnextC : lo + 2 ∈ freudC y := by
            simp only [freudC, Finset.mem_filter, Finset.mem_Icc]
            rcases hlo_bounds.2.2 with ⟨k, hk⟩
            rcases hhi_even with ⟨k2, hk2⟩
            exact ⟨⟨by omega, by omega⟩, ⟨k + 1, by omega⟩⟩
          simp only [freudSet, Finset.mem_union]; exact Or.inl (Or.inr hnextC)
        have hnext_T : lo + 2 ∈ T := hbetween (lo + 2) hnext_mem (by omega) (by
          rcases hlo_bounds.2.2 with ⟨k, hk⟩; rcases hhi_even with ⟨k2, hk2⟩; omega)
        have hhi_eq : hi = lo + 2 := by
          by_contra hne2
          have hsub : ({lo, lo + 2, hi} : Finset ℕ) ⊆ T := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub
          have hc3 : ({lo, lo + 2, hi} : Finset ℕ).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair]
            · exact Ne.symm hne2
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by omega, ne_of_lt hlo_lt_hi⟩
          omega
        have hTeq : T = {lo, hi} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            have h1 := hlo_ge x hx; have h2 := hhi_le x hx
            have hx_fs : x ∈ freudSet y := (Finset.mem_inter.mp hx).2
            have hxC : x ∈ freudC y := by
              simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
                Finset.mem_filter, Finset.mem_Icc] at hx_fs ⊢
              rcases hx_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> [omega; omega; exact hC; omega]
            have hxeven : 2 ∣ x := (Finset.mem_filter.mp hxC).2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hlo_bounds.2.2 with ⟨k, hk⟩; rcases hxeven with ⟨kx, hkx⟩; omega
          · rw [Finset.card_pair (ne_of_lt hlo_lt_hi)]; omega
        have hsum_eq : ∑ a ∈ T, a = 2 * lo + 2 := by
          rw [hTeq, Finset.sum_pair (ne_of_lt hlo_lt_hi), hhi_eq]; omega
        have hdel2 : ∑ a ∈ T, a ∈ freudDel2 y := by
          rw [hsum_eq]; simp only [freudDel2, Finset.mem_filter, Finset.mem_Icc]
          rcases hlo_bounds.2.2 with ⟨k, hk⟩
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        exact not_mem_freudSet_of_del2 hy hdel2 hmem
    · -- lo ∈ C, hi ∈ D
      by_cases hcard3 : 3 ≤ T.card
      · have hs := sum_ge_card_mul_min (L := 64 * y - 6) (fun x hx => by have := hlo_ge x hx; omega)
        have hmul : 3 * (64 * y - 6) ≤ T.card * (64 * y - 6) := Nat.mul_le_mul_right _ hcard3
        omega
      · have hc_max_fs : 72 * y - 10 ∈ freudSet y := by
          simp only [freudSet, freudC, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ⟨36 * y - 5, by omega⟩⟩)
        have hd_min_fs : 72 * y - 6 ∈ freudSet y := by
          simp only [freudSet, freudD, freudDel, freudDel1, freudDel2, freudDel3,
            Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc,
            Finset.mem_insert, Finset.mem_singleton]
          refine Or.inr ⟨⟨by omega, by omega⟩, ?_⟩
          rintro ((h1 | h2) | h3) <;> omega
        have hhi_ge_d : 72 * y - 6 ≤ hi := by
          simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_filter, Finset.mem_Icc] at hhi_fs
          rcases hhi_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> omega
        have hc_T : 72 * y - 10 ∈ T := hbetween _ hc_max_fs (by omega) (by omega)
        have hd_T : 72 * y - 6 ∈ T := hbetween _ hd_min_fs (by omega) (by omega)
        have hTeq : T = {72 * y - 10, 72 * y - 6} := by
          apply (Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_pair (by omega)]; omega)).symm
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum_eq : ∑ a ∈ T, a = 144 * y - 16 := by
          rw [hTeq, Finset.sum_pair (by omega)]; omega
        have hdel3 : ∑ a ∈ T, a ∈ freudDel3 y := by
          rw [hsum_eq]; simp [freudDel3]
        exact not_mem_freudSet_of_del3 hy hdel3 hmem
  -- Case 3: lo ∈ B (48 * y - 5 ≤ lo ≤ 54 * y - 7)
  by_cases hB_lo : 48 * y - 5 ≤ lo
  · have hlo_inB : lo ∈ freudB y := by
      simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_Icc] at hlo_fs ⊢
      rcases hlo_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> [omega; exact hB; omega; omega]
    have hlo_bounds : 48 * y - 5 ≤ lo ∧ lo ≤ 54 * y - 7 ∧ ¬ 3 ∣ lo := by
      simp only [freudB, Finset.mem_filter, Finset.mem_Icc] at hlo_inB; exact ⟨hlo_inB.1.1, hlo_inB.1.2, hlo_inB.2⟩
    by_cases hhi_B : hi ≤ 54 * y - 7
    · -- T ⊆ B
      by_cases hcard3 : 3 ≤ T.card
      · rcases exists_mem_ne_two (a := lo) (b := hi) hcard3 with ⟨z, hzT, hzlo, hzhi⟩
        have hz1 := hlo_ge z hzT; have hz2 := hhi_le z hzT
        have hs := sum_ge_of_mem_triple hlo_mem hzT hhi_mem (Ne.symm hzlo) (ne_of_lt hlo_lt_hi) hzhi
        by_cases hlo_eq : lo = 48 * y - 5
        · have hhi_ne : hi ≠ 48 * y - 3 := by
            intro hbad
            have hhi_inB : hi ∈ freudB y := by
              simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
                Finset.mem_filter, Finset.mem_Icc] at hhi_fs ⊢
              rcases hhi_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> [omega; exact hB; omega; omega]
            have hndvd : ¬ 3 ∣ hi := (Finset.mem_filter.mp hhi_inB).2
            exact hndvd ⟨16 * y - 1, by omega⟩
          omega
        · omega
      · have hcard2 : T.card = 2 := by omega
        have hTeq : T = {lo, hi} := by
          apply (Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_pair (ne_of_lt hlo_lt_hi)]; omega)).symm
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hhi_inB : hi ∈ freudB y := by
          simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_filter, Finset.mem_Icc] at hhi_fs ⊢
          rcases hhi_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> [omega; exact hB; omega; omega]
        have hhi_ndvd : ¬ 3 ∣ hi := (Finset.mem_filter.mp hhi_inB).2
        have hsum_dvd3 : 3 ∣ (lo + hi) := by
          by_cases hmod1 : lo % 3 = 1
          · have hnext_fs : lo + 1 ∈ freudSet y := by
              simp only [freudSet, freudB, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
              exact Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))
            have hnext_T : lo + 1 ∈ T := hbetween (lo + 1) hnext_fs (by omega) (by omega)
            rw [hTeq] at hnext_T; simp only [Finset.mem_insert, Finset.mem_singleton] at hnext_T
            have hhi_eq : hi = lo + 1 := by omega
            exact ⟨(lo + hi) / 3, by omega⟩
          · have hmod2 : lo % 3 = 2 := by omega
            have hhi_ge2 : lo + 2 ≤ hi := by
              by_contra hlt
              have hhi_eq1 : hi = lo + 1 := by omega
              exact hhi_ndvd ⟨(lo + 1) / 3, by omega⟩
            have hnext_fs : lo + 2 ∈ freudSet y := by
              simp only [freudSet, freudB, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
              exact Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))
            have hnext_T : lo + 2 ∈ T := hbetween (lo + 2) hnext_fs (by omega) hhi_ge2
            rw [hTeq] at hnext_T; simp only [Finset.mem_insert, Finset.mem_singleton] at hnext_T
            have hhi_eq : hi = lo + 2 := by omega
            exact ⟨(lo + hi) / 3, by omega⟩
        have hsum_eq : ∑ a ∈ T, a = lo + hi := by rw [hTeq, Finset.sum_pair (ne_of_lt hlo_lt_hi)]
        have hdel1 : ∑ a ∈ T, a ∈ freudDel1 y := by
          rw [hsum_eq]; simp only [freudDel1, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hsum_dvd3⟩
        exact not_mem_freudSet_of_del1 hy hdel1 hmem
    · -- lo ∈ B, hi ∈ C ∪ D
      have hhi_ge_c : 64 * y - 6 ≤ hi := by
        simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_Icc] at hhi_fs
        rcases hhi_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> omega
      have hb_max_fs : 54 * y - 7 ∈ freudSet y := by
        simp only [freudSet, freudB, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        exact Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))
      have hc_min_fs : 64 * y - 6 ∈ freudSet y := by
        simp only [freudSet, freudC, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ⟨32 * y - 3, by omega⟩⟩)
      have hb_T : 54 * y - 7 ∈ T := hbetween _ hb_max_fs (by omega) (by omega)
      have hc_T : 64 * y - 6 ∈ T := hbetween _ hc_min_fs (by omega) (by omega)
      by_cases hcard3 : 3 ≤ T.card
      · rcases exists_mem_ne_two (a := 54 * y - 7) (b := 64 * y - 6) hcard3 with ⟨z, hzT, hz1, hz2⟩
        have hz_lo := hlo_ge z hzT
        have hs := sum_ge_of_mem_triple hb_T hc_T hzT (by omega) (Ne.symm hz1) (Ne.symm hz2)
        omega
      · have hTeq : T = {54 * y - 7, 64 * y - 6} := by
          apply (Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_pair (by omega)]; omega)).symm
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum_eq : ∑ a ∈ T, a = 118 * y - 13 := by
          rw [hTeq, Finset.sum_pair (by omega)]; omega
        have hdel3 : ∑ a ∈ T, a ∈ freudDel3 y := by
          rw [hsum_eq]; simp [freudDel3]
        exact not_mem_freudSet_of_del3 hy hdel3 hmem
  -- Case 4: lo ∈ A (32 * y - 4 ≤ lo ≤ 36 * y - 4)
  have hlo_inA : lo ∈ freudA y := by
    simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_Icc] at hlo_fs ⊢
    rcases hlo_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> [exact hA; omega; omega; omega]
  have hlo_bounds : 32 * y - 4 ≤ lo ∧ lo ≤ 36 * y - 4 := Finset.mem_Icc.mp hlo_inA
  by_cases hhi_A : hi ≤ 36 * y - 4
  · -- T ⊆ A, so T = Icc lo hi
    have hTeq : T = Finset.Icc lo hi := by
      apply Finset.Subset.antisymm
      · intro x hx; exact Finset.mem_Icc.mpr ⟨hlo_ge x hx, hhi_le x hx⟩
      · intro x hx
        have hx_icc := Finset.mem_Icc.mp hx
        have hx_fs : x ∈ freudSet y := by
          simp only [freudSet, freudA, Finset.mem_union, Finset.mem_Icc]
          exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))
        exact hbetween x hx_fs hx_icc.1 hx_icc.2
    have hcard_eq : T.card = hi + 1 - lo := by rw [hTeq, Nat.card_Icc]
    by_cases hk5 : 5 ≤ hi + 1 - lo
    · have hs := sum_ge_card_mul_min (L := 32 * y - 4) (fun x hx => by have := hlo_ge x hx; omega)
      have hmul : 5 * (32 * y - 4) ≤ T.card * (32 * y - 4) := Nat.mul_le_mul_right _ (by omega)
      omega
    · have hk_cases : hi = lo + 1 ∨ hi = lo + 2 ∨ hi = lo + 3 := by omega
      rcases hk_cases with hhi1 | hhi2 | hhi3
      · -- k = 2: sum = 2 * lo + 1 (odd in [64y-7, 72y-9]) -> not in freudSet y
        have hT2 : T = {lo, lo + 1} := by
          rw [hTeq, hhi1]; ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        have hsum_eq : ∑ a ∈ T, a = 2 * lo + 1 := by
          rw [hT2, Finset.sum_pair (by omega)]; omega
        rw [hsum_eq] at hmem
        simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_filter, Finset.mem_Icc] at hmem
        rcases hmem with ((hA | hB) | ⟨_, ⟨k, hk⟩⟩) | ⟨hD, _⟩ <;> omega
      · -- k = 3: sum = 3 * lo + 3 ∈ freudDel1 y
        have hT3 : T = {lo, lo + 1, lo + 2} := by
          rw [hTeq, hhi2]; ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        have hsum_eq : ∑ a ∈ T, a = 3 * lo + 3 := by
          rw [hT3, Finset.sum_insert (by simp), Finset.sum_pair (by omega)]; omega
        have hdel1 : ∑ a ∈ T, a ∈ freudDel1 y := by
          rw [hsum_eq]; simp only [freudDel1, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, ⟨lo + 1, by omega⟩⟩
        exact not_mem_freudSet_of_del1 hy hdel1 hmem
      · -- k = 4: sum = 4 * lo + 6 ∈ freudDel2 y
        have hT4 : T = {lo, lo + 1, lo + 2, lo + 3} := by
          rw [hTeq, hhi3]; ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        have hsum_eq : ∑ a ∈ T, a = 4 * lo + 6 := by
          rw [hT4, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega)]; omega
        have hdel2 : ∑ a ∈ T, a ∈ freudDel2 y := by
          rw [hsum_eq]; simp only [freudDel2, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        exact not_mem_freudSet_of_del2 hy hdel2 hmem
  · -- lo ∈ A, hi ∈ B ∪ C ∪ D
    have hhi_ge_b : 48 * y - 5 ≤ hi := by
      simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_Icc] at hhi_fs
      rcases hhi_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> omega
    have ha_max_fs : 36 * y - 4 ∈ freudSet y := by
      simp only [freudSet, freudA, Finset.mem_union, Finset.mem_Icc]
      exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))
    have hb_min_fs : 48 * y - 5 ∈ freudSet y := by
      simp only [freudSet, freudB, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      exact Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))
    have ha_T : 36 * y - 4 ∈ T := hbetween _ ha_max_fs (by omega) (by omega)
    have hb_T : 48 * y - 5 ∈ T := hbetween _ hb_min_fs (by omega) (by omega)
    by_cases hcard4 : 4 ≤ T.card
    · by_cases hlo_lt4 : lo < 36 * y - 4
      · have ha2_fs : 36 * y - 5 ∈ freudSet y := by
          simp only [freudSet, freudA, Finset.mem_union, Finset.mem_Icc]
          exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))
        have ha2_T : 36 * y - 5 ∈ T := hbetween _ ha2_fs (by omega) (by omega)
        have hpos : 0 < (T \ {36 * y - 5, 36 * y - 4, 48 * y - 5}).card := by
          have h1 := Finset.le_card_sdiff ({36 * y - 5, 36 * y - 4, 48 * y - 5} : Finset ℕ) T
          have h2 : ({36 * y - 5, 36 * y - 4, 48 * y - 5} : Finset ℕ).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
          omega
        rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have hz_lo := hlo_ge z hz.1
        have hsub4 : ({z, 36 * y - 5, 36 * y - 4, 48 * y - 5} : Finset ℕ) ⊆ T := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> first | exact hz.1 | assumption
        have hsum4 : ∑ x ∈ ({z, 36 * y - 5, 36 * y - 4, 48 * y - 5} : Finset ℕ), x =
            z + (36 * y - 5) + (36 * y - 4) + (48 * y - 5) := by
          rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair (by omega)]
          · omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hz.2.1, hz.2.2.1, hz.2.2.2⟩
        have hle4 : (∑ x ∈ ({z, 36 * y - 5, 36 * y - 4, 48 * y - 5} : Finset ℕ), x) ≤ ∑ x ∈ T, x := Finset.sum_le_sum_of_subset hsub4
        omega
      · have hrest : 2 ≤ (T \ {36 * y - 4, 48 * y - 5}).card := by
          have h1 := Finset.le_card_sdiff ({36 * y - 4, 48 * y - 5} : Finset ℕ) T
          have h2 : ({36 * y - 4, 48 * y - 5} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
          omega
        have hsplit : ∑ x ∈ T, x =
            (∑ x ∈ T \ {36 * y - 4, 48 * y - 5}, x) + ∑ x ∈ ({36 * y - 4, 48 * y - 5} : Finset ℕ), x := by
          have hsub : ({36 * y - 4, 48 * y - 5} : Finset ℕ) ⊆ T := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact (Finset.sum_sdiff hsub).symm
        have hpair : ∑ x ∈ ({36 * y - 4, 48 * y - 5} : Finset ℕ), x = (36 * y - 4) + (48 * y - 5) :=
          Finset.sum_pair (by omega)
        have hsrest := sum_ge_card_mul_min (T := T \ {36 * y - 4, 48 * y - 5}) (L := 48 * y - 4)
          (fun x hx => by
            have hxT := (Finset.mem_sdiff.mp hx).1
            have hxne := (Finset.mem_sdiff.mp hx).2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxne
            have hx_lo := hlo_ge x hxT
            have hx_fs : x ∈ freudSet y := (Finset.mem_inter.mp hxT).2
            simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
              Finset.mem_filter, Finset.mem_Icc] at hx_fs
            rcases hx_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> omega)
        have hmul : 2 * (48 * y - 4) ≤ (T \ {36 * y - 4, 48 * y - 5}).card * (48 * y - 4) :=
          Nat.mul_le_mul_right _ hrest
        omega
    · by_cases hcard2 : T.card = 2
      · have hTeq : T = {36 * y - 4, 48 * y - 5} := by
          apply (Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_pair (by omega)]; omega)).symm
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum_eq : ∑ a ∈ T, a = 84 * y - 9 := by
          rw [hTeq, Finset.sum_pair (by omega)]; omega
        have hdel3 : ∑ a ∈ T, a ∈ freudDel3 y := by rw [hsum_eq]; simp [freudDel3]
        exact not_mem_freudSet_of_del3 hy hdel3 hmem
      · have hcard3 : T.card = 3 := by omega
        by_cases hlo_lt : lo < 36 * y - 4
        · have ha2_fs : 36 * y - 5 ∈ freudSet y := by
            simp only [freudSet, freudA, Finset.mem_union, Finset.mem_Icc]
            exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))
          have ha2_T : 36 * y - 5 ∈ T := hbetween _ ha2_fs (by omega) (by omega)
          have hTeq : T = {36 * y - 5, 36 * y - 4, 48 * y - 5} := by
            apply (Finset.eq_of_subset_of_card_le _ ?_).symm
            · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            · rw [Finset.card_insert_of_notMem, Finset.card_pair (by omega)]
              · omega
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
          have hsum_eq : ∑ a ∈ T, a = 120 * y - 14 := by
            rw [hTeq, Finset.sum_insert, Finset.sum_pair (by omega)]
            · omega
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
          have hdel3 : ∑ a ∈ T, a ∈ freudDel3 y := by rw [hsum_eq]; simp [freudDel3]
          exact not_mem_freudSet_of_del3 hy hdel3 hmem
        · have hhi_gt : 48 * y - 5 < hi := by
            by_contra hle
            have hsub : T ⊆ {36 * y - 4, 48 * y - 5} := by
              intro x hx
              have h1 := hlo_ge x hx; have h2 := hhi_le x hx
              have hx_fs : x ∈ freudSet y := (Finset.mem_inter.mp hx).2
              simp only [freudSet, freudA, freudB, freudC, freudD, Finset.mem_union, Finset.mem_sdiff,
                Finset.mem_filter, Finset.mem_Icc] at hx_fs
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rcases hx_fs with ((hA | hB) | hC) | ⟨hD, _⟩ <;> omega
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (by omega)] at hc
            omega
          have hb2_fs : 48 * y - 4 ∈ freudSet y := by
            simp only [freudSet, freudB, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
            exact Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩))
          have hb2_T : 48 * y - 4 ∈ T := hbetween _ hb2_fs (by omega) (by omega)
          have hTeq : T = {36 * y - 4, 48 * y - 5, 48 * y - 4} := by
            apply (Finset.eq_of_subset_of_card_le _ ?_).symm
            · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            · rw [Finset.card_insert_of_notMem, Finset.card_pair (by omega)]
              · omega
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
          have hsum_eq : ∑ a ∈ T, a = 132 * y - 13 := by
            rw [hTeq, Finset.sum_insert, Finset.sum_pair (by omega)]
            · omega
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega
          have hdel3 : ∑ a ∈ T, a ∈ freudDel3 y := by rw [hsum_eq]; simp [freudDel3]
          exact not_mem_freudSet_of_del3 hy hdel3 hmem

/--
Freud [Fr93] constructed a sequence with density `≥ 19/36`.
-/
theorem erdos_867.variants.freud :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
      (((19 / 36 : ℝ) - ε) * (N : ℝ) ≤ (A.card : ℝ)) := by
  intro ε hε
  rw [Filter.eventually_atTop]
  refine ⟨max 132 (Nat.ceil (77 / ε) + 1), fun N hN => ?_⟩
  have hN132 : 132 ≤ N := le_trans (le_max_left _ _) hN
  have hNeps : Nat.ceil (77 / ε) + 1 ≤ N := le_trans (le_max_right _ _) hN
  set y := (N + 12) / 144
  have hy : 1 ≤ y := by omega
  refine ⟨freudSet y, ?_, freudSet_csf y hy, ?_⟩
  · exact le_trans (freudSet_subset y hy) (Finset.Icc_subset_Icc_right (by omega))
  · have hcard : 76 * y - 7 ≤ (freudSet y).card := freudSet_card_ge y hy
    have hcard_r : (76 * (y : ℝ) - 7) ≤ ((freudSet y).card : ℝ) := by
      have h1 : 76 * y ≤ (freudSet y).card + 7 := by omega
      have h2 : ((76 * y : ℕ) : ℝ) ≤ (((freudSet y).card + 7 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith
    have hy_low : (N : ℝ) - 131 ≤ 144 * (y : ℝ) := by
      have h1 : N ≤ 144 * y + 131 := by omega
      have h2 : (N : ℝ) ≤ ((144 * y + 131 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith
    have hepsN : (77 : ℝ) ≤ ε * (N : ℝ) := by
      have h1 : 77 / ε ≤ (N : ℝ) := by
        calc 77 / ε ≤ (Nat.ceil (77 / ε) : ℝ) := Nat.le_ceil _
          _ ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil (77 / ε) ≤ N by omega)
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
      rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at h2
    linarith

/--
Erdős Problem 867: the conjecture `|A| ≤ N / 2 + O(1)` is false.
-/
theorem erdos_867 :
    ¬ ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A →
      (A.card : ℝ) ≤ (N : ℝ) / 2 + C := by
  rintro ⟨C, hC⟩
  have hfreud := erdos_867.variants.freud (1 / 72) (by norm_num)
  rw [Filter.eventually_atTop] at hfreud
  rcases hfreud with ⟨N0, hN0⟩
  set N := max N0 (Nat.ceil (72 * C) + 1)
  rcases hN0 N (le_max_left _ _) with ⟨A, hAsub, hAcsf, hAcard⟩
  have hupper := hC N A hAsub hAcsf
  have hN_gt : 72 * C < (N : ℝ) := by
    have h1 : 72 * C ≤ (Nat.ceil (72 * C) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (72 * C) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right N0 (Nat.ceil (72 * C) + 1))
    linarith
  linarith

#print axioms erdos_867.variants.freud
#print axioms erdos_867

end Erdos867
