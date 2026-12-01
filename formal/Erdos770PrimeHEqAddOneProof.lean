import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic

open Set ENat Filter Polynomial

namespace Erdos770

noncomputable def h (n : ℕ) : ℕ∞ := sInf {m | 2 < m ∧
  ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1}

private lemma cast_pow_sub_one {q i n : ℕ} (hi : 1 ≤ i) : (((i ^ n - 1 : ℕ) : ZMod q)) = (i : ZMod q) ^ n - 1 := by
  have h1 : 1 ≤ i ^ n := Nat.one_le_pow n i hi
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]

private lemma dvd_pow_sub_one_iff_zmod {q i n : ℕ} (hi : 1 ≤ i) :
    q ∣ (i ^ n - 1) ↔ (i : ZMod q) ^ n = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, cast_pow_sub_one hi, sub_eq_zero]

private lemma gcd_icc_eq_one_of_prime {n : ℕ} (hn : 2 < n) :
    ((Finset.Icc 2 (n + 1)).image fun i => (i ^ n - 1)).gcd id = 1 := by
  classical
  set g := ((Finset.Icc 2 (n + 1)).image fun i => (i ^ n - 1)).gcd id
  by_contra hg_ne1
  obtain ⟨q, hq_prime, hq_dvd_g⟩ := Nat.exists_prime_and_dvd hg_ne1
  have hq_dvd_all : ∀ i ∈ Finset.Icc 2 (n + 1), q ∣ (i ^ n - 1) := by
    intro i hi
    exact dvd_trans hq_dvd_g (Finset.gcd_dvd (Finset.mem_image_of_mem _ hi))
  rcases le_or_gt q (n + 1) with hq_le | hq_gt
  · have hq_mem : q ∈ Finset.Icc 2 (n + 1) := Finset.mem_Icc.mpr ⟨hq_prime.two_le, hq_le⟩
    have hq_dvd_qn1 : q ∣ (q ^ n - 1) := hq_dvd_all q hq_mem
    have hq_dvd_qn : q ∣ q ^ n := dvd_pow_self q (by omega : n ≠ 0)
    have h1_le : 1 ≤ q ^ n := Nat.one_le_pow n q hq_prime.pos
    have hq_dvd_1 : q ∣ 1 := by
      have hsub := Nat.dvd_sub hq_dvd_qn hq_dvd_qn1
      have heq : q ^ n - (q ^ n - 1) = 1 := by omega
      rwa [heq] at hsub
    exact hq_prime.not_dvd_one hq_dvd_1
  · have _ : Fact q.Prime := ⟨hq_prime⟩
    let P : Polynomial (ZMod q) := (X : Polynomial (ZMod q)) ^ n - C (1 : ZMod q)
    have hP_deg : P.natDegree = n := Polynomial.natDegree_X_pow_sub_C (1 : ZMod q)
    have hP_ne0 : P ≠ 0 := by
      intro h0
      have hd : P.natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
      omega
    let S : Finset (ZMod q) := (Finset.Icc 1 (n + 1)).image (fun i : ℕ => (i : ZMod q))
    have hS_card : S.card = n + 1 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
        have ha_lt : a < q := by omega
        have hb_lt : b < q := by omega
        have hval := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      dsimp [P]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rcases eq_or_ne i 1 with rfl | hi_ne1
      · simp
      · have hi_mem := Finset.mem_Icc.mp hi
        have hi2 : i ∈ Finset.Icc 2 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, hi_mem.2⟩
        have hpow1 : (i : ZMod q) ^ n = 1 :=
          (dvd_pow_sub_one_iff_zmod (by omega)).mp (hq_dvd_all i hi2)
        rw [hpow1, sub_self]
    have hcard_le1 : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hS_sub
    have hcard_le2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega

theorem Nat.Prime.h_eq_add_one {n : ℕ} (hn : 2 < n) : h n = n + 1 ↔ (n + 1).Prime := by
  have hto_n1 : ((n : ℕ∞) + 1).toNat = n + 1 := by
    change (((n + 1 : ℕ) : ℕ∞)).toNat = n + 1
    rfl
  constructor
  · intro hh
    by_contra hnot_prime
    let a : ℕ := (n + 1).minFac
    have ha_prime : _root_.Nat.Prime a := _root_.Nat.minFac_prime (by omega : n + 1 ≠ 1)
    have ha_dvd : a ∣ (n + 1) := _root_.Nat.minFac_dvd (n + 1)
    rcases ha_dvd with ⟨b, hab_symm⟩
    have hab : a * b = n + 1 := hab_symm.symm
    have ha_ge2 : 2 ≤ a := ha_prime.two_le
    have hb_ne0 : b ≠ 0 := by
      intro hb0
      rw [hb0, mul_zero] at hab
      omega
    have hb_ne1 : b ≠ 1 := by
      intro hb1
      rw [hb1, mul_one] at hab
      rw [← hab] at hnot_prime
      exact hnot_prime ha_prime
    have hb_ge2 : 2 ≤ b := by omega
    have ha_le_n : a ≤ n := by
      have hlt : a < n + 1 := by
        calc a = a * 1 := (mul_one a).symm
          _ < a * b := _root_.Nat.mul_lt_mul_of_pos_left (by omega : 1 < b) (by omega : 0 < a)
          _ = n + 1 := hab
      omega
    have hb_le_n : b ≤ n := by
      have hlt : b < n + 1 := by
        calc b = 1 * b := (one_mul b).symm
          _ < a * b := _root_.Nat.mul_lt_mul_of_pos_right (by omega : 1 < a) (by omega : 0 < b)
          _ = n + 1 := hab
      omega
    let S_set : Set ℕ∞ := {m | 2 < m ∧ ((Finset.Icc 2 m.toNat).image fun i => (i ^ n - 1)).gcd id = 1}
    have hn_not_mem : (n : ℕ∞) ∉ S_set := by
      intro hmem
      have hle : h n ≤ (n : ℕ∞) := sInf_le hmem
      rw [hh] at hle
      have hle' : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hle
      have hcast : n + 1 ≤ n := ENat.natCast_le_natCast.mp hle'
      omega
    have h2_lt_n : (2 : ℕ∞) < (n : ℕ∞) := by exact_mod_cast hn
    have hgcd_n_ne1 : ((Finset.Icc 2 n).image fun i => (i ^ n - 1)).gcd id ≠ 1 := by
      intro h1
      apply hn_not_mem
      exact ⟨h2_lt_n, h1⟩
    obtain ⟨q, hq_prime, hq_dvd_gn⟩ := _root_.Nat.exists_prime_and_dvd hgcd_n_ne1
    have _ : Fact q.Prime := ⟨hq_prime⟩
    have hq_all_n : ∀ i ∈ Finset.Icc 2 n, (i : ZMod q) ^ n = 1 := by
      intro i hi
      have hd : q ∣ (i ^ n - 1) := dvd_trans hq_dvd_gn (Finset.gcd_dvd (Finset.mem_image_of_mem _ hi))
      exact (dvd_pow_sub_one_iff_zmod (by have := (Finset.mem_Icc.mp hi).1; omega)).mp hd
    have ha_pow : (a : ZMod q) ^ n = 1 := hq_all_n a (Finset.mem_Icc.mpr ⟨ha_ge2, ha_le_n⟩)
    have hb_pow : (b : ZMod q) ^ n = 1 := hq_all_n b (Finset.mem_Icc.mpr ⟨hb_ge2, hb_le_n⟩)
    have hn1_pow : (((n + 1 : ℕ) : ZMod q)) ^ n = 1 := by
      have hcast_ab : ((n + 1 : ℕ) : ZMod q) = (a : ZMod q) * (b : ZMod q) := by
        rw [← hab, _root_.Nat.cast_mul]
      rw [hcast_ab, mul_pow, ha_pow, hb_pow, mul_one]
    have hq_dvd_n1 : q ∣ ((n + 1) ^ n - 1) :=
      (dvd_pow_sub_one_iff_zmod (by omega)).mpr hn1_pow
    have h_ge_n2 : ((n + 2 : ℕ) : ℕ∞) ≤ h n := by
      unfold h
      apply le_sInf
      rintro m ⟨hm2, hmgcd⟩
      rcases m with _ | m_nat
      · exact le_top
      · by_contra hnot_le
        have hm_le : m_nat ≤ n + 1 := by
          have hlt' : m_nat < n + 2 := ENat.natCast_lt_natCast.mp (lt_of_not_ge hnot_le)
          omega
        have hq_dvd_m : q ∣ ((Finset.Icc 2 m_nat).image fun i => (i ^ n - 1)).gcd id := by
          apply Finset.dvd_gcd
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
          have hi_mem := Finset.mem_Icc.mp hi
          rcases eq_or_ne i (n + 1) with rfl | hi_ne
          · exact hq_dvd_n1
          · have hi_le : i ≤ n := by omega
            exact dvd_trans hq_dvd_gn (Finset.gcd_dvd (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hi_mem.1, hi_le⟩)))
        have hm_gcd : ((Finset.Icc 2 m_nat).image fun i => (i ^ n - 1)).gcd id = 1 := hmgcd
        rw [hm_gcd] at hq_dvd_m
        exact hq_prime.not_dvd_one hq_dvd_m
    rw [hh] at h_ge_n2
    have h_ge_n2' : ((n + 2 : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := h_ge_n2
    have hbad : n + 2 ≤ n + 1 := ENat.natCast_le_natCast.mp h_ge_n2'
    omega
  · intro hp
    have _ : Fact (n + 1).Prime := ⟨hp⟩
    apply le_antisymm
    · unfold h
      apply sInf_le
      refine ⟨?_, ?_⟩
      · change ((2 : ℕ) : ℕ∞) < ((n + 1 : ℕ) : ℕ∞)
        exact ENat.natCast_lt_natCast.mpr (by omega)
      · rw [hto_n1]
        exact gcd_icc_eq_one_of_prime hn
    · unfold h
      apply le_sInf
      rintro m ⟨hm2, hmgcd⟩
      rcases m with _ | m_nat
      · exact le_top
      · by_contra hnot_le
        have hm_le : m_nat ≤ n := by
          have hlt' : m_nat < n + 1 := ENat.natCast_lt_natCast.mp (lt_of_not_ge hnot_le)
          omega
        have hp_dvd_gm : (n + 1) ∣ ((Finset.Icc 2 m_nat).image fun i => (i ^ n - 1)).gcd id := by
          apply Finset.dvd_gcd
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
          have hi_mem := Finset.mem_Icc.mp hi
          have hi_lt : i < n + 1 := by omega
          have hi_ne0 : (i : ZMod (n + 1)) ≠ 0 := by
            intro h0
            have hdvd := (ZMod.natCast_eq_zero_iff i (n + 1)).mp h0
            have hle := _root_.Nat.le_of_dvd (by omega) hdvd
            omega
          have hfermat : (i : ZMod (n + 1)) ^ n = 1 := by
            simpa using ZMod.pow_card_sub_one_eq_one hi_ne0
          exact (dvd_pow_sub_one_iff_zmod (by omega)).mpr hfermat
        have hmgcd' : ((Finset.Icc 2 m_nat).image fun i => (i ^ n - 1)).gcd id = 1 := hmgcd
        rw [hmgcd'] at hp_dvd_gm
        exact hp.not_dvd_one hp_dvd_gm

end Erdos770
