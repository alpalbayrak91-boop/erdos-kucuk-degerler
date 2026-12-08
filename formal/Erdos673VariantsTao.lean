import Mathlib.Data.Nat.Nth
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos673

noncomputable def G (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)

theorem finite_dvd {n : ℕ} (hn : 0 < n) : (Set.ofPred (· ∣ n)).Finite := by
  refine n.divisors.finite_toSet.subset ?_
  intro x hx
  exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hx, ne_of_gt hn⟩)

theorem toFinset_dvd_eq {n : ℕ} (hn : 0 < n) :
    (finite_dvd hn).toFinset = n.divisors := by
  ext x
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.mem_divisors]
  exact ⟨fun h => ⟨h, ne_of_gt hn⟩, fun h => h.1⟩

theorem card_toFinset_dvd {n : ℕ} (hn : 0 < n) :
    (finite_dvd hn).toFinset.card = n.divisors.card := by
  rw [toFinset_dvd_eq hn]

theorem nth_dvd_mem {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n.divisors.card) :
    Nat.nth (· ∣ n) k ∣ n := by
  have hk' : k < (finite_dvd hn).toFinset.card := by rw [card_toFinset_dvd hn]; exact hk
  exact Nat.nth_mem_of_lt_card (finite_dvd hn) hk'

theorem nth_dvd_pos {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n.divisors.card) :
    0 < Nat.nth (· ∣ n) k :=
  Nat.pos_of_dvd_of_pos (nth_dvd_mem hn hk) hn

theorem nth_dvd_lt_of_lt {n : ℕ} (hn : 0 < n) {i j : ℕ} (hij : i < j) (hj : j < n.divisors.card) :
    Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) j := by
  have hj' : j < (finite_dvd hn).toFinset.card := by rw [card_toFinset_dvd hn]; exact hj
  exact Nat.nth_lt_nth_of_lt_card (finite_dvd hn) hij hj'

theorem nth_dvd_le_of_le {n : ℕ} (hn : 0 < n) {i j : ℕ} (hij : i ≤ j) (hj : j < n.divisors.card) :
    Nat.nth (· ∣ n) i ≤ Nat.nth (· ∣ n) j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (nth_dvd_lt_of_lt hn hlt hj)

theorem count_dvd_lt_dm {n m d : ℕ} (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n)
    (hd : d ∈ (n / m).divisors) :
    Nat.count (· ∣ n) d < Nat.count (· ∣ n) (d * m) := by
  have hn_div_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hmn) (by omega)
  have hd_dvd_div : d ∣ n / m := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_div hn_div_pos
  have hdm_dvd_n : d * m ∣ n := by
    rcases hd_dvd_div with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc n = (n / m) * m := (Nat.div_mul_cancel hmn).symm
      _ = (d * k) * m := by rw [hk]
      _ = (d * m) * k := by ring
  have hd_dvd_n : d ∣ n := dvd_trans (dvd_mul_right d m) hdm_dvd_n
  have hd_lt_dm : d < d * m := lt_mul_of_one_lt_right hd_pos hm
  have hle : d + 1 ≤ d * m := hd_lt_dm
  have h1 : Nat.count (· ∣ n) (d + 1) ≤ Nat.count (· ∣ n) (d * m) :=
    Nat.count_monotone (· ∣ n) hle
  rw [Nat.count_succ] at h1
  split_ifs at h1
  omega

theorem count_dm_lt_card {n m d : ℕ} (hn : 0 < n) (hmn : m ∣ n)
    (hd : d ∈ (n / m).divisors) :
    Nat.count (· ∣ n) (d * m) < n.divisors.card := by
  have hd_dvd_div : d ∣ n / m := (Nat.mem_divisors.mp hd).1
  have hdm_dvd_n : d * m ∣ n := by
    rcases hd_dvd_div with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc n = (n / m) * m := (Nat.div_mul_cancel hmn).symm
      _ = (d * k) * m := by rw [hk]
      _ = (d * m) * k := by ring
  rw [← card_toFinset_dvd hn]
  exact Nat.count_lt_card (finite_dvd hn) hdm_dvd_n

theorem count_dvd_lt_sub_one {n m d : ℕ} (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n)
    (hd : d ∈ (n / m).divisors) :
    Nat.count (· ∣ n) d < n.divisors.card - 1 := by
  have h1 := count_dvd_lt_dm hn hm hmn hd
  have h2 := count_dm_lt_card hn hmn hd
  omega

theorem nth_succ_count_le_mul {n m d : ℕ} (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n)
    (hd : d ∈ (n / m).divisors) :
    Nat.nth (· ∣ n) (Nat.count (· ∣ n) d + 1) ≤ d * m := by
  have h1 : Nat.count (· ∣ n) d + 1 ≤ Nat.count (· ∣ n) (d * m) :=
    count_dvd_lt_dm hn hm hmn hd
  have h2 : Nat.count (· ∣ n) (d * m) < n.divisors.card :=
    count_dm_lt_card hn hmn hd
  have h3 := nth_dvd_le_of_le hn h1 h2
  have hd_dvd_div : d ∣ n / m := (Nat.mem_divisors.mp hd).1
  have hdm_dvd_n : d * m ∣ n := by
    rcases hd_dvd_div with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc n = (n / m) * m := (Nat.div_mul_cancel hmn).symm
      _ = (d * k) * m := by rw [hk]
      _ = (d * m) * k := by ring
  rw [Nat.nth_count (p := (· ∣ n)) hdm_dvd_n] at h3
  exact h3

theorem G_le_divisors_card {n : ℕ} (hn : 0 < n) : G n ≤ n.divisors.card := by
  unfold G
  have hterm : ∀ i : Fin (n.divisors.card - 1),
      (Nat.nth (· ∣ n) (i : ℕ) : ℝ) / (Nat.nth (· ∣ n) ((i : ℕ) + 1) : ℝ) ≤ 1 := by
    intro i
    have hk : (i : ℕ) + 1 < n.divisors.card := by omega
    have hlt := nth_dvd_lt_of_lt hn (Nat.lt_succ_self (i : ℕ)) hk
    have hle : (Nat.nth (· ∣ n) (i : ℕ) : ℝ) ≤ (Nat.nth (· ∣ n) ((i : ℕ) + 1) : ℝ) := by
      exact_mod_cast le_of_lt hlt
    have hpos : (0 : ℝ) < (Nat.nth (· ∣ n) ((i : ℕ) + 1) : ℝ) := by
      exact_mod_cast nth_dvd_pos hn hk
    exact (div_le_one hpos).mpr hle
  have hsum : ∑ i : Fin (n.divisors.card - 1),
      (Nat.nth (· ∣ n) (i : ℕ) : ℝ) / (Nat.nth (· ∣ n) ((i : ℕ) + 1) : ℝ) ≤
      ∑ _i : Fin (n.divisors.card - 1), (1 : ℝ) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hcard_le : ((n.divisors.card - 1 : ℕ) : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast Nat.sub_le n.divisors.card 1
  linarith

theorem divisors_card_div_le_G {n m : ℕ} (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :
    ((n / m).divisors.card : ℝ) / m ≤ G n := by
  unfold G
  let f : (n / m).divisors → Fin (n.divisors.card - 1) := fun d =>
    ⟨Nat.count (· ∣ n) d.1, count_dvd_lt_sub_one hn hm hmn d.2⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hce : Nat.count (· ∣ n) a.1 = Nat.count (· ∣ n) b.1 := congrArg Fin.val hab
    have ha_dvd : a.1 ∣ n := dvd_trans ((Nat.mem_divisors.mp a.2).1) (Nat.div_dvd_of_dvd hmn)
    have hb_dvd : b.1 ∣ n := dvd_trans ((Nat.mem_divisors.mp b.2).1) (Nat.div_dvd_of_dvd hmn)
    have hnth : Nat.nth (· ∣ n) (Nat.count (· ∣ n) a.1) = Nat.nth (· ∣ n) (Nat.count (· ∣ n) b.1) := by
      rw [hce]
    rw [Nat.nth_count (p := (· ∣ n)) ha_dvd, Nat.nth_count (p := (· ∣ n)) hb_dvd] at hnth
    exact Subtype.ext hnth
  let term : Fin (n.divisors.card - 1) → ℝ := fun i =>
    (Nat.nth (· ∣ n) (i : ℕ) : ℝ) / (Nat.nth (· ∣ n) ((i : ℕ) + 1) : ℝ)
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin (n.divisors.card - 1))), 0 ≤ term i := by
    intro i _
    dsimp [term]
    positivity
  have hsub_sum : ∑ d : (n / m).divisors, term (f d) ≤ ∑ i : Fin (n.divisors.card - 1), term i := by
    rw [← Finset.sum_image (f := term) (g := f) (fun x _ y _ hxy => hf_inj hxy)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i hi _ => hterm_nonneg i hi)
  have hterm_ge : ∀ d : (n / m).divisors, (1 : ℝ) / (m : ℝ) ≤ term (f d) := by
    intro d
    dsimp [term, f]
    have hd_dvd_div : d.1 ∣ n / m := (Nat.mem_divisors.mp d.2).1
    have hd_dvd_n : d.1 ∣ n := dvd_trans hd_dvd_div (Nat.div_dvd_of_dvd hmn)
    have hn_div_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hmn) (by omega)
    have hd_pos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd_dvd_div hn_div_pos
    have hnum : Nat.nth (· ∣ n) (Nat.count (· ∣ n) d.1) = d.1 := Nat.nth_count (p := (· ∣ n)) hd_dvd_n
    have hden_le : Nat.nth (· ∣ n) (Nat.count (· ∣ n) d.1 + 1) ≤ d.1 * m :=
      nth_succ_count_le_mul hn hm hmn d.2
    have hden_pos_nat : 0 < Nat.nth (· ∣ n) (Nat.count (· ∣ n) d.1 + 1) := by
      have hk : Nat.count (· ∣ n) d.1 + 1 < n.divisors.card := by
        have := count_dvd_lt_sub_one hn hm hmn d.2
        omega
      exact nth_dvd_pos hn hk
    have hden_pos : (0 : ℝ) < (Nat.nth (· ∣ n) (Nat.count (· ∣ n) d.1 + 1) : ℝ) := by
      exact_mod_cast hden_pos_nat
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hd_pos_real : (0 : ℝ) < (d.1 : ℝ) := by exact_mod_cast hd_pos
    rw [hnum, div_le_div_iff₀ hm_pos hden_pos, one_mul]
    have hden_le_real : (Nat.nth (· ∣ n) (Nat.count (· ∣ n) d.1 + 1) : ℝ) ≤ (d.1 : ℝ) * (m : ℝ) := by
      exact_mod_cast hden_le
    linarith
  have hlow : ∑ _d : (n / m).divisors, (1 : ℝ) / (m : ℝ) ≤ ∑ d : (n / m).divisors, term (f d) :=
    Finset.sum_le_sum (fun d _ => hterm_ge d)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hlow
  rw [mul_one_div] at hlow
  exact le_trans hlow hsub_sum

theorem erdos_673.variants.tao (n m : ℕ) (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :
    ((n / m).divisors.card : ℝ) / m ≤ G n ∧ G n ≤ n.divisors.card :=
  ⟨divisors_card_div_le_G hn hm hmn, G_le_divisors_card hn⟩

end Erdos673
