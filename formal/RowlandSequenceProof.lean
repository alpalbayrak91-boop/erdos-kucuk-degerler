import Mathlib.Data.Nat.Prime.Basic

namespace RowlandSequence

/-- Rowland's sequence (`OEIS A106108`), starting at `a(1) = 7` with recurrence
`a(n) = a(n - 1) + gcd(n, a(n - 1))` for `n >= 2` (and `a(0) = 0`). -/
def rowlandSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | n + 2 =>
    let prev := rowlandSeq (n + 1)
    prev + Nat.gcd (n + 2) prev

/-- Step increment `d(n) = a(n) - a(n - 1)` of `rowlandSeq`. -/
def rowlandDiff (n : ℕ) : ℕ :=
  rowlandSeq n - rowlandSeq (n - 1)

private lemma rowlandSeq_succ_ge2 (k : ℕ) (hk : 1 ≤ k) :
    rowlandSeq (k + 1) = rowlandSeq k + Nat.gcd (k + 1) (rowlandSeq k) := by
  cases k with
  | zero => omega
  | succ m => rfl

private lemma rowlandDiff_eq_gcd (k : ℕ) (hk : 1 ≤ k) :
    rowlandDiff (k + 1) = Nat.gcd (k + 1) (rowlandSeq k) := by
  unfold rowlandDiff
  rw [show k + 1 - 1 = k by omega, rowlandSeq_succ_ge2 k hk, Nat.add_sub_cancel_left]

private lemma gcd_step_eq_gcd_D (n₁ j : ℕ) (hn₁ : 1 ≤ n₁) :
    Nat.gcd (n₁ + j + 1) (3 * n₁ + j) = Nat.gcd (n₁ + j + 1) (2 * n₁ - 1) := by
  have hsum : 3 * n₁ + j = (2 * n₁ - 1) + (n₁ + j + 1) := by omega
  rw [hsum, Nat.gcd_add_self_right]

private lemma gcd_interior_eq_one (n₁ j : ℕ) (hn₁ : 5 ≤ n₁)
    (hj : 2 * j + 3 < (2 * n₁ - 1).minFac) :
    Nat.gcd (n₁ + j + 1) (2 * n₁ - 1) = 1 := by
  set D := 2 * n₁ - 1
  set g := Nat.gcd (n₁ + j + 1) D
  by_contra hg
  have hq_prime : g.minFac.Prime := Nat.minFac_prime hg
  have hq_dvd_g : g.minFac ∣ g := Nat.minFac_dvd g
  have hq_dvd_left : g.minFac ∣ (n₁ + j + 1) := hq_dvd_g.trans (Nat.gcd_dvd_left _ _)
  have hq_dvd_D : g.minFac ∣ D := hq_dvd_g.trans (Nat.gcd_dvd_right _ _)
  have hp_le_q : D.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_D
  have h2 : 2 * (n₁ + j + 1) = D + (2 * j + 3) := by omega
  have hq_dvd_2 : g.minFac ∣ D + (2 * j + 3) := by
    rw [← h2]; exact dvd_mul_of_dvd_right hq_dvd_left 2
  have hq_dvd_rem : g.minFac ∣ 2 * j + 3 := (Nat.dvd_add_right hq_dvd_D).mp hq_dvd_2
  have hq_le_rem : g.minFac ≤ 2 * j + 3 := Nat.le_of_dvd (by omega) hq_dvd_rem
  omega

private lemma gcd_endpoint_eq_minFac (n₁ : ℕ) (hn₁ : 5 ≤ n₁) :
    Nat.gcd (n₁ + ((2 * n₁ - 1).minFac - 1) / 2) (2 * n₁ - 1) = (2 * n₁ - 1).minFac := by
  set D := 2 * n₁ - 1
  set p := D.minFac
  have hD_ne1 : D ≠ 1 := by omega
  have hp_prime : p.Prime := Nat.minFac_prime hD_ne1
  have hp_dvd_D : p ∣ D := Nat.minFac_dvd D
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have h2dvd : 2 ∣ p := by omega
    have h2D : 2 ∣ D := h2dvd.trans hp_dvd_D
    omega
  set h := (p - 1) / 2
  have hp_eq : 2 * h + 1 = p := by omega
  have h2n : 2 * (n₁ + h) = D + p := by omega
  have hp_dvd_2n : p ∣ 2 * (n₁ + h) := by rw [h2n]; exact Nat.dvd_add hp_dvd_D (dvd_refl p)
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hp_dvd_n : p ∣ n₁ + h := hcop.dvd_of_dvd_mul_left hp_dvd_2n
  have hp_dvd_gcd : p ∣ Nat.gcd (n₁ + h) D := Nat.dvd_gcd hp_dvd_n hp_dvd_D
  have hgcd_dvd_D : Nat.gcd (n₁ + h) D ∣ D := Nat.gcd_dvd_right _ _
  have hgcd_dvd_2n : Nat.gcd (n₁ + h) D ∣ D + p := by
    rw [← h2n]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
  have hgcd_dvd_p : Nat.gcd (n₁ + h) D ∣ p := (Nat.dvd_add_right hgcd_dvd_D).mp hgcd_dvd_2n
  exact Nat.dvd_antisymm hgcd_dvd_p hp_dvd_gcd

private lemma block_interior (n₁ : ℕ) (hn₁ : 5 ≤ n₁) (h3 : rowlandSeq n₁ = 3 * n₁) :
    ∀ j : ℕ, j ≤ ((2 * n₁ - 1).minFac - 1) / 2 - 1 →
      rowlandSeq (n₁ + j) = 3 * n₁ + j ∧
      (∀ m : ℕ, n₁ < m → m ≤ n₁ + j → rowlandDiff m = 1) := by
  set D := 2 * n₁ - 1
  set p := D.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have h2D : 2 ∣ D := (show 2 ∣ p by omega).trans (Nat.minFac_dvd D)
    omega
  set h := (p - 1) / 2
  have hp_eq : 2 * h + 1 = p := by omega
  intro j hj
  induction j with
  | zero =>
    refine ⟨by simpa using h3, fun m hm1 hm2 => by omega⟩
  | succ k ih =>
    obtain ⟨hseq_k, hdiff_k⟩ := ih (by omega)
    have hlt : 2 * k + 3 < p := by omega
    have hgcd1 : Nat.gcd (n₁ + k + 1) D = 1 := gcd_interior_eq_one n₁ k hn₁ hlt
    have hstep : Nat.gcd (n₁ + k + 1) (rowlandSeq (n₁ + k)) = 1 := by
      rw [hseq_k, gcd_step_eq_gcd_D n₁ k (by omega), hgcd1]
    have hseq_succ : rowlandSeq (n₁ + (k + 1)) = 3 * n₁ + (k + 1) := by
      rw [show n₁ + (k + 1) = (n₁ + k) + 1 by omega,
          rowlandSeq_succ_ge2 (n₁ + k) (by omega), hstep, hseq_k]
      omega
    have hdiff_succ : rowlandDiff (n₁ + (k + 1)) = 1 := by
      rw [show n₁ + (k + 1) = (n₁ + k) + 1 by omega,
          rowlandDiff_eq_gcd (n₁ + k) (by omega), hstep]
    refine ⟨hseq_succ, fun m hm1 hm2 => ?_⟩
    by_cases hmeq : m = n₁ + (k + 1)
    · rw [hmeq]; exact hdiff_succ
    · exact hdiff_k m hm1 (by omega)

private lemma block_step (n₁ : ℕ) (hn₁ : 5 ≤ n₁) (h3 : rowlandSeq n₁ = 3 * n₁) :
    ∃ n₂ : ℕ, n₁ < n₂ ∧ rowlandSeq n₂ = 3 * n₂ ∧
      ∀ m : ℕ, n₁ < m → m ≤ n₂ → rowlandDiff m = 1 ∨ (rowlandDiff m).Prime := by
  set D := 2 * n₁ - 1
  set p := D.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have h2D : 2 ∣ D := (show 2 ∣ p by omega).trans (Nat.minFac_dvd D)
    omega
  set h := (p - 1) / 2
  have hh_pos : 1 ≤ h := by
    have := hp_prime.two_le
    omega
  have hp_eq : 2 * h + 1 = p := by omega
  obtain ⟨hseq_prev, hdiff_prev⟩ := block_interior n₁ hn₁ h3 (h - 1) (le_refl _)
  have hn2_eq : n₁ + (h - 1) + 1 = n₁ + h := by omega
  have hgcd_end : Nat.gcd (n₁ + h) (rowlandSeq (n₁ + (h - 1))) = p := by
    rw [hseq_prev, ← hn2_eq, gcd_step_eq_gcd_D n₁ (h - 1) (by omega), hn2_eq]
    exact gcd_endpoint_eq_minFac n₁ hn₁
  have hseq_end : rowlandSeq (n₁ + h) = 3 * (n₁ + h) := by
    rw [← hn2_eq, rowlandSeq_succ_ge2 (n₁ + (h - 1)) (by omega), hn2_eq, hgcd_end, hseq_prev]
    omega
  have hdiff_end : rowlandDiff (n₁ + h) = p := by
    rw [← hn2_eq, rowlandDiff_eq_gcd (n₁ + (h - 1)) (by omega), hn2_eq, hgcd_end]
  refine ⟨n₁ + h, by omega, hseq_end, fun m hm1 hm2 => ?_⟩
  by_cases hmeq : m = n₁ + h
  · rw [hmeq, hdiff_end]; exact Or.inr hp_prime
  · exact Or.inl (hdiff_prev m hm1 (by omega))

private lemma reach_from_block : ∀ (gap n₁ n : ℕ),
    5 ≤ n₁ → rowlandSeq n₁ = 3 * n₁ → n₁ < n → n - n₁ ≤ gap →
    rowlandDiff n = 1 ∨ (rowlandDiff n).Prime
  | 0, n₁, n, _, _, hlt, hgap => by omega
  | gap + 1, n₁, n, hn₁, h3, hlt, hgap => by
    obtain ⟨n₂, hn12, h3_2, hblock⟩ := block_step n₁ hn₁ h3
    by_cases hle : n ≤ n₂
    · exact hblock n hlt hle
    · exact reach_from_block gap n₂ n (by omega) h3_2 (by omega) (by omega)

/--
Rowland's theorem (2008): for every `n >= 2`, the step `d(n) = a(n) - a(n - 1)` equals `1` or is
prime.
-/
theorem rowland_diff_eq_one_or_prime {n : ℕ} (hn : 2 ≤ n) :
    rowlandDiff n = 1 ∨ (rowlandDiff n).Prime := by
  by_cases h5 : n ≤ 5
  · match n, hn, h5 with
    | 2, _, _ => exact Or.inl (by decide)
    | 3, _, _ => exact Or.inl (by decide)
    | 4, _, _ => exact Or.inl (by decide)
    | 5, _, _ => exact Or.inr (by decide)
  · exact reach_from_block (n - 5) 5 n (le_refl 5) (by decide) (by omega) (le_refl _)

end RowlandSequence
