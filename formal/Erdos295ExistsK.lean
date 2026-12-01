import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Real

namespace Erdos295

private lemma egyptian_greedy : ∀ a : ℕ, ∀ (b M : ℕ), 1 ≤ M → a * (M + 1) ≤ b →
    ∃ T : Finset ℕ, (∀ x ∈ T, M < x) ∧ ∑ x ∈ T, (1 / (x : ℚ)) = (a : ℚ) / (b : ℚ) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b M hM hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨∅, by simp, by simp⟩
    · have hb_pos : 0 < b := by nlinarith
      let q : ℕ := (b + a - 1) / a
      have hMq : M < q := by
        have hle : M + 1 ≤ (b + a - 1) / a := by
          rw [Nat.le_div_iff_mul_le ha]
          have hcomm : (M + 1) * a ≤ b := by rw [Nat.mul_comm]; exact hab
          omega
        omega
      have hq_pos : 0 < q := by omega
      have hmod : a * q + (b + a - 1) % a = b + a - 1 := Nat.div_add_mod (b + a - 1) a
      have hlt : (b + a - 1) % a < a := Nat.mod_lt (b + a - 1) ha
      have hb_le : b ≤ a * q := by omega
      have ha'_lt : a * q - b < a := by omega
      let a' : ℕ := a * q - b
      let b' : ℕ := b * q
      have hinv : a' * (q + 1) ≤ b' := by
        have h1 : a' * (q + 1) ≤ a * (q + 1) := Nat.mul_le_mul_right (q + 1) (by omega)
        have h2 : a * (q + 1) ≤ 2 * a * q := by nlinarith
        have h3 : 2 * a * q ≤ b * q := Nat.mul_le_mul_right q (by nlinarith)
        exact le_trans h1 (le_trans h2 h3)
      obtain ⟨T', hT'_gt, hT'_sum⟩ := ih a' ha'_lt b' q (by omega) hinv
      have hq_not_mem : q ∉ T' := fun h => by
        have := hT'_gt q h
        omega
      refine ⟨insert q T', ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hMq
        · exact lt_trans hMq (hT'_gt x hx')
      · rw [Finset.sum_insert hq_not_mem, hT'_sum]
        have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have ha'_cast : (a' : ℚ) = (a : ℚ) * (q : ℚ) - (b : ℚ) := by
          dsimp only [a']
          rw [Nat.cast_sub hb_le, Nat.cast_mul]
        have hb'_cast : (b' : ℚ) = (b : ℚ) * (q : ℚ) := by
          dsimp only [b']
          rw [Nat.cast_mul]
        rw [ha'_cast, hb'_cast]
        field_simp
        ring

private lemma harmonic_Ico_gt_one (N : ℕ) (hN : 1 ≤ N) :
    (1 : ℚ) < ∑ j ∈ Finset.Ico N (4 * N), (1 / (j : ℚ)) := by
  have hdisj : Disjoint (Finset.Ico N (2 * N)) (Finset.Ico (2 * N) (4 * N)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Ico] at hx1 hx2
    omega
  have hunion : Finset.Ico N (4 * N) = Finset.Ico N (2 * N) ∪ Finset.Ico (2 * N) (4 * N) := by
    exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  rw [hunion, Finset.sum_union hdisj]
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have h1 : (1 / 2 : ℚ) < ∑ j ∈ Finset.Ico N (2 * N), (1 / (j : ℚ)) := by
    have hconst : ∑ _j ∈ Finset.Ico N (2 * N), (1 / (2 * (N : ℚ))) = (1 / 2 : ℚ) := by
      rw [Finset.sum_const, Nat.card_Ico]
      have hsub : 2 * N - N = N := by omega
      rw [hsub, nsmul_eq_mul]
      field_simp
    rw [← hconst]
    apply Finset.sum_lt_sum
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hj_pos : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr (by omega)
      have hj_le : (j : ℚ) ≤ 2 * (N : ℚ) := by exact_mod_cast (show j ≤ 2 * N by omega)
      exact one_div_le_one_div_of_le hj_pos hj_le
    · refine ⟨N, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
      have hlt : (N : ℚ) < 2 * (N : ℚ) := by linarith
      exact one_div_lt_one_div_of_lt hN_pos hlt
  have h2 : (1 / 2 : ℚ) ≤ ∑ j ∈ Finset.Ico (2 * N) (4 * N), (1 / (j : ℚ)) := by
    have hconst : ∑ _j ∈ Finset.Ico (2 * N) (4 * N), (1 / (4 * (N : ℚ))) = (1 / 2 : ℚ) := by
      rw [Finset.sum_const, Nat.card_Ico]
      have hsub : 4 * N - 2 * N = 2 * N := by omega
      rw [hsub, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
    rw [← hconst]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_pos : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr (by omega)
    have hj_le : (j : ℚ) ≤ 4 * (N : ℚ) := by exact_mod_cast (show j ≤ 4 * N by omega)
    exact one_div_le_one_div_of_le hj_pos hj_le
  linarith

lemma exists_k (N : ℕ) : ∃ (k : ℕ) (n : Fin k → ℕ),
    (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1 := by
  by_cases hN2 : N ≤ 1
  · refine ⟨1, fun _ => 1, ?_, ?_, ?_⟩
    · intro i; omega
    · intro i j hij; exact absurd hij (by omega)
    · simp
  · have hN2' : 1 < N := by omega
    let H : ℕ → ℚ := fun d => ∑ j ∈ Finset.Ico N (N + d), (1 / (j : ℚ))
    have hex : ∃ d : ℕ, (1 : ℚ) < H d := by
      refine ⟨3 * N, ?_⟩
      dsimp only [H]
      have h4 : N + 3 * N = 4 * N := by omega
      rw [h4]
      exact harmonic_Ico_gt_one N (by omega)
    classical
    let d := Nat.find hex
    have hd_gt : (1 : ℚ) < H d := Nat.find_spec hex
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0] at hd_gt
      simp [H] at hd_gt
      linarith
    have hd_prev : H (d - 1) ≤ 1 := by
      have hnot := Nat.find_min hex (show d - 1 < d by omega)
      linarith
    let K : ℕ := N + (d - 1)
    have hK_ge : 2 ≤ K := by omega
    have hHd : H d = H (d - 1) + 1 / (K : ℚ) := by
      dsimp only [H]
      have hsucc : N + d = K + 1 := by omega
      rw [hsucc, Finset.sum_Ico_succ_top (by omega)]
    let r : ℚ := 1 - H (d - 1)
    have hr_nonneg : 0 ≤ r := by linarith
    have hr_lt : r < 1 / (K : ℚ) := by linarith
    have hr_num_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nonneg
    let a : ℕ := r.num.toNat
    let b : ℕ := r.den
    have ha_cast : (a : ℚ) = (r.num : ℚ) := by
      dsimp only [a]
      exact_mod_cast Int.toNat_of_nonneg hr_num_nonneg
    have hr_eq : r = (a : ℚ) / (b : ℚ) := by
      rw [ha_cast]
      exact (Rat.num_div_den r).symm
    have hab : a * ((K - 1) + 1) ≤ b := by
      have hK1 : (K - 1) + 1 = K := by omega
      rw [hK1]
      have hlt_q : (a : ℚ) / (b : ℚ) < 1 / (K : ℚ) := hr_eq ▸ hr_lt
      have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr r.pos
      have hK_pos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr (by omega)
      have hmul : (a : ℚ) * (K : ℚ) < (b : ℚ) := by
        rw [div_lt_div_iff₀ hb_pos hK_pos] at hlt_q
        linarith
      have hmul_nat : a * K < b := by exact_mod_cast hmul
      omega
    obtain ⟨T, hT_gt, hT_sum⟩ := egyptian_greedy a b (K - 1) (by omega) hab
    have hdisj : Disjoint (Finset.Ico N K) T := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Ico] at hx1
      have := hT_gt x hx2
      omega
    let S : Finset ℕ := Finset.Ico N K ∪ T
    have hS_ge : ∀ x ∈ S, N ≤ x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact (Finset.mem_Ico.mp hx1).1
      · have := hT_gt x hx2
        omega
    have hS_sum_q : ∑ x ∈ S, (1 / (x : ℚ)) = 1 := by
      dsimp only [S]
      rw [Finset.sum_union hdisj, hT_sum, ← hr_eq]
      dsimp only [r, H, K]
      ring
    have hS_sum_r : ∑ x ∈ S, (1 / (x : ℝ)) = 1 := by
      have hcast := congr_arg (Rat.castHom ℝ) hS_sum_q
      simp only [map_sum, map_div₀, map_one, map_natCast] at hcast
      exact hcast
    refine ⟨S.card, fun i => S.orderEmbOfFin rfl i, ?_, (S.orderEmbOfFin rfl).strictMono, ?_⟩
    · intro i
      exact hS_ge _ (S.orderEmbOfFin_mem rfl i)
    · calc ∑ i : Fin S.card, (1 / (S.orderEmbOfFin rfl i : ℝ))
          = ∑ x ∈ S, (1 / (x : ℝ)) := Finset.sum_bij (fun i _ => S.orderEmbOfFin rfl i)
              (fun i _ => S.orderEmbOfFin_mem rfl i)
              (fun i _ j _ h => (S.orderEmbOfFin rfl).injective h)
              (fun x hx => by
                have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by
                  rw [Finset.range_orderEmbOfFin]
                  exact hx
                obtain ⟨i, rfl⟩ := hmem
                exact ⟨i, Finset.mem_univ i, rfl⟩)
              (fun _ _ => rfl)
        _ = 1 := hS_sum_r

noncomputable abbrev k (N : ℕ) : ℕ :=
  sInf {k | ∃ n : Fin k → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1}

end Erdos295
