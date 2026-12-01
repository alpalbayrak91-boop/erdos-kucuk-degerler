import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

namespace Erdos954

def pairCount (a : ℕ → ℕ) (m n : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n).card

noncomputable def rosenAux : ℕ → ℕ → ℕ
  | 0 => fun i => if i = 0 then 0 else 1
  | k + 1 => fun i =>
      if i = k + 2 then sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n} else rosenAux k i

noncomputable def rosen (k : ℕ) : ℕ := rosenAux k k

noncomputable def solutionCount (x : ℕ) : ℕ := pairCount rosen x x

theorem pairCount_lt_sq (a : ℕ → ℕ) (m n : ℕ) : pairCount a m n < (m + 1) * (m + 1) + 1 := by
  unfold pairCount
  have h1 : ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n).card ≤
      (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).card := Finset.card_filter_le _ _
  rw [Finset.card_product, Finset.card_range] at h1
  omega

theorem rosen_set_nonempty (a : ℕ → ℕ) (m : ℕ) : {n : ℕ | pairCount a m n < n}.Nonempty :=
  ⟨(m + 1) * (m + 1) + 1, pairCount_lt_sq a m ((m + 1) * (m + 1) + 1)⟩

theorem pairCount_congr {a b : ℕ → ℕ} {m n : ℕ} (h : ∀ i ≤ m, a i = b i) :
    pairCount a m n = pairCount b m n := by
  unfold pairCount
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hi, hj⟩, hij, hj1, hsum⟩
    rw [h i (by omega), h j (by omega)] at hsum
    exact ⟨⟨hi, hj⟩, hij, hj1, hsum⟩
  · rintro ⟨⟨hi, hj⟩, hij, hj1, hsum⟩
    rw [← h i (by omega), ← h j (by omega)] at hsum
    exact ⟨⟨hi, hj⟩, hij, hj1, hsum⟩

theorem pairCount_mono_left {a : ℕ → ℕ} {m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) :
    pairCount a m₁ n ≤ pairCount a m₂ n := by
  unfold pairCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨⟨by omega, by omega⟩, hp.2⟩

theorem pairCount_mono_right {a : ℕ → ℕ} {m n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    pairCount a m n₁ ≤ pairCount a m n₂ := by
  unfold pairCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, by omega⟩

theorem rosenAux_stable_step (k i : ℕ) (hi : i ≤ k + 1) :
    rosenAux (k + 1) i = rosenAux k i := by
  simp only [rosenAux, ite_eq_right_iff]
  intro h
  omega

theorem rosenAux_add (k d i : ℕ) (hi : i ≤ k + 1) :
    rosenAux (k + d) i = rosenAux k i := by
  induction d with
  | zero => rfl
  | succ d' ih =>
    have hstep : rosenAux (k + d' + 1) i = rosenAux (k + d') i :=
      rosenAux_stable_step (k + d') i (by omega)
    rw [← Nat.add_assoc, hstep, ih]

theorem rosenAux_ge (k m i : ℕ) (hi : i ≤ k + 1) (hkm : k ≤ m) :
    rosenAux m i = rosenAux k i := by
  have hm : k + (m - k) = m := Nat.add_sub_of_le hkm
  rw [← hm]
  exact rosenAux_add k (m - k) i hi

theorem rosen_eq_rosenAux (k i : ℕ) (hi : i ≤ k + 1) :
    rosen i = rosenAux k i := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · unfold rosen
    exact rosenAux_stable_step k (k + 1) (by omega)
  · unfold rosen
    exact (rosenAux_ge i k i (by omega) (by omega)).symm

theorem rosen_zero_eq : rosen 0 = 0 := rfl

theorem rosen_one_eq : rosen 1 = 1 := by
  rw [rosen_eq_rosenAux 0 1 (by omega)]
  rfl

theorem rosen_succ_succ_eq (k : ℕ) :
    rosen (k + 2) = sInf {n : ℕ | pairCount rosen (k + 1) n < n} := by
  have h1 : rosen (k + 2) = rosenAux (k + 1) (k + 2) := rosen_eq_rosenAux (k + 1) (k + 2) (by omega)
  rw [h1]
  simp only [rosenAux, ↓reduceIte]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  rw [pairCount_congr (fun i hi => (rosen_eq_rosenAux k i hi).symm)]

theorem pairCount_rosen_lt_self (k : ℕ) :
    pairCount rosen (k + 1) (rosen (k + 2)) < rosen (k + 2) := by
  rw [rosen_succ_succ_eq k]
  exact Nat.sInf_mem (rosen_set_nonempty rosen (k + 1))

theorem le_pairCount_of_lt_rosen {k n : ℕ} (hn : n < rosen (k + 2)) :
    n ≤ pairCount rosen (k + 1) n := by
  rw [rosen_succ_succ_eq k] at hn
  have hnot := Nat.notMem_of_lt_sInf hn
  simp only [Set.mem_ofPred_eq, not_lt] at hnot
  exact hnot

theorem pairCount_add_self_lt (a : ℕ → ℕ) (m n : ℕ) (ha0 : a 0 = 0) (h_an : n < a (m + 1)) :
    pairCount a (m + 1) (a (m + 1)) ≥ pairCount a m n + 1 := by
  unfold pairCount
  let S1 := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n
  let S2 := (Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ a (m + 1)
  have h_sub : S1 ⊆ S2 := by
    intro p hp
    simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, hp.2.1, hp.2.2.1, by omega⟩
  have h_mem2 : ((0 : ℕ), m + 1) ∈ S2 := by
    simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, by omega, by omega, ?_⟩
    rw [ha0, zero_add]
  have h_not_mem1 : ((0 : ℕ), m + 1) ∉ S1 := by
    simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    intro h
    have := h.1.2
    omega
  have h_ssub : S1 ⊂ S2 := Finset.ssubset_iff_of_subset h_sub |>.mpr ⟨(0, m + 1), h_mem2, h_not_mem1⟩
  exact Finset.card_lt_card h_ssub

theorem rosen_strictMono_step (k : ℕ) : rosen (k + 1) < rosen (k + 2) := by
  induction k with
  | zero =>
    change rosen 1 < rosen 2
    rw [rosen_one_eq]
    by_contra h
    have hle : rosen 2 ≤ 1 := by omega
    have hlt : pairCount rosen 1 (rosen 2) < rosen 2 := pairCount_rosen_lt_self 0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · rw [h0] at hlt; omega
    · rw [h1] at hlt
      have hp1 : pairCount rosen 1 1 ≥ 1 := by
        unfold pairCount
        have hmem : ((0 : ℕ), (1 : ℕ)) ∈ (Finset.range 2 ×ˢ Finset.range 2).filter
            (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ 1) := by
          simp [rosen_zero_eq, rosen_one_eq]
        exact Finset.card_pos.mpr ⟨(0, 1), hmem⟩
      omega
  | succ k' ih =>
    change rosen (k' + 1) < rosen (k' + 2) at ih
    change rosen (k' + 2) < rosen (k' + 3)
    by_contra h
    have hle : rosen (k' + 3) ≤ rosen (k' + 2) := by omega
    have h1 : pairCount rosen (k' + 2) (rosen (k' + 3)) < rosen (k' + 3) :=
      pairCount_rosen_lt_self (k' + 1)
    have hpos : 0 < rosen (k' + 2) := by omega
    have hlt_sub : rosen (k' + 2) - 1 < rosen (k' + 2) := by omega
    have h2 : pairCount rosen (k' + 2) (rosen (k' + 2)) ≥
        pairCount rosen (k' + 1) (rosen (k' + 2) - 1) + 1 :=
      pairCount_add_self_lt rosen (k' + 1) (rosen (k' + 2) - 1) rosen_zero_eq hlt_sub
    have h3 : rosen (k' + 2) - 1 ≤ pairCount rosen (k' + 1) (rosen (k' + 2) - 1) :=
      le_pairCount_of_lt_rosen hlt_sub
    have h4 : rosen (k' + 2) ≤ pairCount rosen (k' + 2) (rosen (k' + 2)) := by omega
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at h1; omega
    · have h5 : rosen (k' + 3) ≤ pairCount rosen (k' + 1) (rosen (k' + 3)) :=
        le_pairCount_of_lt_rosen hlt
      have h6 : pairCount rosen (k' + 1) (rosen (k' + 3)) ≤ pairCount rosen (k' + 2) (rosen (k' + 3)) :=
        pairCount_mono_left (by omega)
      omega

theorem rosen_ge_self (k : ℕ) : k ≤ rosen k := by
  induction k with
  | zero => simp [rosen_zero_eq]
  | succ k' ih =>
    rcases k' with _ | k''
    · simp [rosen_one_eq]
    · change k'' + 1 ≤ rosen (k'' + 1) at ih
      change k'' + 2 ≤ rosen (k'' + 2)
      have hlt : rosen (k'' + 1) < rosen (k'' + 2) := rosen_strictMono_step k''
      omega

theorem rosen_strictMono : StrictMono rosen :=
  strictMono_nat_of_lt_succ (fun k => by
    rcases k with _ | k'
    · rw [rosen_zero_eq, rosen_one_eq]; omega
    · exact rosen_strictMono_step k')

theorem erdos_954.variants.lower : ∀ x : ℕ, x ≤ solutionCount x := by
  intro x
  unfold solutionCount
  have hlt : x < rosen (x + 2) := by
    have h1 := rosen_ge_self (x + 2)
    omega
  have hle : x ≤ pairCount rosen (x + 1) x := le_pairCount_of_lt_rosen hlt
  have heq : pairCount rosen (x + 1) x = pairCount rosen x x := by
    unfold pairCount
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨hi, hj⟩, hij, hj1, hsum⟩
      have hrosen_j : j ≤ rosen j := rosen_ge_self j
      have hj_le_x : j ≤ x := by omega
      exact ⟨⟨by omega, by omega⟩, hij, hj1, hsum⟩
    · rintro ⟨⟨hi, hj⟩, hij, hj1, hsum⟩
      exact ⟨⟨by omega, by omega⟩, hij, hj1, hsum⟩
  omega

theorem pairCount_succ_eq_add_one (k : ℕ) :
    pairCount rosen (k + 2) (rosen (k + 2)) = pairCount rosen (k + 1) (rosen (k + 2)) + 1 := by
  unfold pairCount
  let S1 := (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen (k + 2)
  let S2 := (Finset.range (k + 3) ×ˢ Finset.range (k + 3)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen (k + 2)
  have h_not_mem1 : ((0 : ℕ), k + 2) ∉ S1 := by
    simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    intro h
    have := h.1.2
    omega
  have h_eq : S2 = insert ((0 : ℕ), k + 2) S1 := by
    ext ⟨i, j⟩
    simp only [S1, S2, Finset.mem_insert, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi, hj⟩, hij, hj1, hsum⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj_lt
      · left
        have hi0 : i = 0 := by
          by_contra hi_ne
          have hi1 : 1 ≤ i := by omega
          have hri : 1 ≤ rosen i := by
            have := rosen_strictMono.monotone hi1
            rw [rosen_one_eq] at this
            exact this
          omega
        exact ⟨hi0, rfl⟩
      · right
        exact ⟨⟨by omega, by omega⟩, hij, hj1, hsum⟩
    · rintro (⟨rfl, rfl⟩ | ⟨⟨hi, hj⟩, hij, hj1, hsum⟩)
      · refine ⟨⟨by omega, by omega⟩, by omega, by omega, ?_⟩
        rw [rosen_zero_eq, zero_add]
      · exact ⟨⟨by omega, by omega⟩, hij, hj1, hsum⟩
  change S2.card = S1.card + 1
  rw [h_eq, Finset.card_insert_of_notMem h_not_mem1]

theorem solutionCount_rosen_eq (k : ℕ) : solutionCount (rosen k) = rosen k := by
  rcases k with _ | k1
  · unfold solutionCount
    rw [rosen_zero_eq]
    rfl
  · rcases k1 with _ | k'
    · have hge := erdos_954.variants.lower (rosen 1)
      rw [rosen_one_eq] at hge ⊢
      unfold solutionCount at hge ⊢
      have hle : pairCount rosen 1 1 ≤ 1 := by
        unfold pairCount
        have h_sub : ((Finset.range 2 ×ˢ Finset.range 2).filter
            fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ 1) ⊆ {(0, 1)} := by
          intro ⟨i, j⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
          rcases hp with ⟨⟨hi, hj⟩, hij, hj1, hsum⟩
          have hj_eq : j = 1 := by omega
          subst hj_eq
          rw [rosen_one_eq] at hsum
          have hi_eq : i = 0 := by
            by_contra hi_ne
            have hi1 : i = 1 := by omega
            subst hi1
            rw [rosen_one_eq] at hsum
            omega
          exact ⟨hi_eq, rfl⟩
        have hcard := Finset.card_le_card h_sub
        simpa using hcard
      omega
    · change solutionCount (rosen (k' + 2)) = rosen (k' + 2)
      have hge : rosen (k' + 2) ≤ solutionCount (rosen (k' + 2)) :=
        erdos_954.variants.lower (rosen (k' + 2))
      have hlt : pairCount rosen (k' + 1) (rosen (k' + 2)) < rosen (k' + 2) :=
        pairCount_rosen_lt_self k'
      have hstep : pairCount rosen (k' + 2) (rosen (k' + 2)) =
          pairCount rosen (k' + 1) (rosen (k' + 2)) + 1 :=
        pairCount_succ_eq_add_one k'
      have heq_sol : solutionCount (rosen (k' + 2)) = pairCount rosen (k' + 2) (rosen (k' + 2)) := by
        unfold solutionCount pairCount
        congr 1
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        constructor
        · rintro ⟨⟨hi, hj⟩, hij, hj1, hsum⟩
          have hj_le : j ≤ k' + 2 := by
            by_contra hgt
            have hlt_j : k' + 2 < j := by omega
            have hr_lt : rosen (k' + 2) < rosen j := rosen_strictMono hlt_j
            omega
          exact ⟨⟨by omega, by omega⟩, hij, hj1, hsum⟩
        · rintro ⟨⟨hi, hj⟩, hij, hj1, hsum⟩
          have hr_ge : k' + 2 ≤ rosen (k' + 2) := rosen_ge_self (k' + 2)
          exact ⟨⟨by omega, by omega⟩, hij, hj1, hsum⟩
      omega

end Erdos954
