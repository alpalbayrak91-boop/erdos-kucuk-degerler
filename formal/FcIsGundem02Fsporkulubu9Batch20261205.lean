/-
Copyright 2026 The Formal Conjectures Authors / AlpLab Verification.
Licensed under the Apache License, Version 2.0.

IS-GUNDEM-02 (2026-12-05, fsporkulubu9@gmail.com):
Complete axiom-clean, zero-decide algebraic/number-theoretic/combinatorial/geometric
proofs of 5 genuine unclosed upstream @[category textbook] theorems from
google-deepmind/formal-conjectures (v4.33.1), using verbatim upstream namespaces,
definitions, and theorem signatures:

1. FormalConjectures/OEIS/193279.lean:63
   `OeisA193279.a_eq_self_of_perfect_of_even`
2. FormalConjectures/Wikipedia/ProthPrime.lean:91
   `ProthPrime.proth_primality_criterion`
3. FormalConjectures/Wikipedia/MaximalPrimeGap.lean:86
   `MaximalPrimeGap.infinite_maximalPrimeGapIndex`
4. FormalConjectures/ErdosProblems/780.lean:61
   `Erdos780.erdos_780.variants.sharp`
5. FormalConjectures/Wikipedia/SquarePacking.lean:155
   `SquarePacking.three_square_packing_in_circle_bound`
-/
import FormalConjecturesForMathlib.NumberTheory.PrimeGap
import FormalConjecturesForMathlib.Geometry.«2d»
import FormalConjecturesUtil.Linters.AMSLinter
import FormalConjecturesUtil.Linters.CategoryLinter
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

open scoped BigOperators EuclideanGeometry NNReal

/-! ## 1. `FormalConjectures/OEIS/193279.lean` (lines 32-83) -/

namespace OeisA193279

def a (n : ℕ) : ℕ :=
  (n.properDivisors.powerset.image (fun s : Finset ℕ => ∑ x ∈ s, x)).card - 1

private lemma image_sum_powerset_union {s t : Finset ℕ} (h : Disjoint s t) :
    (s ∪ t).powerset.image (fun u => ∑ x ∈ u, x) =
      Finset.image₂ (· + ·) (s.powerset.image fun u => ∑ x ∈ u, x)
        (t.powerset.image fun u => ∑ x ∈ u, x) := by
  ext m
  simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_image₂]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ⟨u ∩ s, Finset.inter_subset_right, rfl⟩, _,
      ⟨u ∩ t, Finset.inter_subset_right, rfl⟩, ?_⟩
    rw [← Finset.sum_union (h.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hu]
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ∪ v, Finset.union_subset_union hu hv, Finset.sum_union (h.mono hu hv)⟩

private lemma divisors_mul_eq_image₂ {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).divisors = Finset.image₂ (· * ·) a.divisors b.divisors := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image₂, mul_ne_zero_iff]
  constructor
  · rintro ⟨hdab, -⟩
    let d₁ := Nat.gcd d a
    have hd₁_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d a
    have hd₁_dvd_a : d₁ ∣ a := Nat.gcd_dvd_right d a
    have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    let q := d / d₁
    have hd_eq : d = d₁ * q := (Nat.mul_div_cancel' hd₁_dvd_d).symm
    have ha_eq : a = d₁ * (a / d₁) := (Nat.mul_div_cancel' hd₁_dvd_a).symm
    have hcop_qa : Nat.Coprime q (a / d₁) := Nat.coprime_div_gcd_div_gcd hd₁_pos
    have hq_dvd_b : q ∣ b := by
      have hmul : d₁ * q ∣ d₁ * ((a / d₁) * b) := by
        rw [← mul_assoc, ← ha_eq, ← hd_eq]; exact hdab
      have hq_dvd_mul : q ∣ (a / d₁) * b := (Nat.mul_dvd_mul_iff_left hd₁_pos).mp hmul
      exact hcop_qa.dvd_of_dvd_mul_left hq_dvd_mul
    exact ⟨d₁, ⟨hd₁_dvd_a, ha⟩, q, ⟨hq_dvd_b, hb⟩, hd_eq.symm⟩
  · rintro ⟨d₁, ⟨hd₁, _⟩, d₂, ⟨hd₂, _⟩, rfl⟩
    exact ⟨mul_dvd_mul hd₁ hd₂, ha, hb⟩

private lemma sum_divisors_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    (∑ d ∈ (a * b).divisors, d) = (∑ x ∈ a.divisors, x) * (∑ y ∈ b.divisors, y) := by
  rw [divisors_mul_eq_image₂ ha hb]
  have himg : Finset.image₂ (· * ·) a.divisors b.divisors =
      (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    ext z
    simp only [Finset.mem_image₂, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨x, hx, y, hy, h⟩; exact ⟨x, y, ⟨hx, hy⟩, h⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, h⟩; exact ⟨x, hx, y, hy, h⟩
  rw [himg, Finset.sum_image]
  · rw [Finset.sum_product, Finset.sum_mul_sum]
  · rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' heq
    simp only [Finset.mem_coe, Finset.mem_product] at hxy hxy'
    dsimp only at heq
    have hx := Nat.mem_divisors.mp hxy.1
    have hy := Nat.mem_divisors.mp hxy.2
    have hx' := Nat.mem_divisors.mp hxy'.1
    have hy' := Nat.mem_divisors.mp hxy'.2
    have hcx_y' : Nat.Coprime x y' :=
      (hcop.coprime_dvd_left hx.1).coprime_dvd_right hy'.1
    have hcx'_y : Nat.Coprime x' y :=
      (hcop.coprime_dvd_left hx'.1).coprime_dvd_right hy.1
    have hxx' : x ∣ x' := hcx_y'.dvd_of_dvd_mul_right ⟨y, heq.symm⟩
    have hx'x : x' ∣ x := hcx'_y.dvd_of_dvd_mul_right ⟨y', heq⟩
    have heqx : x = x' := Nat.dvd_antisymm hxx' hx'x
    subst heqx
    have xpos : 0 < x := Nat.pos_of_ne_zero (by intro h0; subst h0; simp [ha] at hx)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left xpos heq)

private lemma sum_two_pow_divisors (k : ℕ) :
    (∑ d ∈ (2 ^ k).divisors, d) = 2 ^ (k + 1) - 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two k, Finset.sum_map, Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    omega

private lemma subset_sums_two_pow_mul (c : ℕ) (hc : 0 < c) :
    ∀ t : ℕ, (((Finset.range t).image (fun i => 2 ^ i * c)).powerset.image
      (fun u => ∑ x ∈ u, x)) = (Finset.range (2 ^ t)).image (· * c)
  | 0 => by simp
  | t + 1 => by
    have hnotmem : 2 ^ t * c ∉ (Finset.range t).image (fun i => 2 ^ i * c) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro i hi heq
      have hlt : 2 ^ i * c < 2 ^ t * c :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) hi) hc
      omega
    have hdisj : Disjoint ((Finset.range t).image (fun i => 2 ^ i * c)) {2 ^ t * c} :=
      Finset.disjoint_singleton_right.mpr hnotmem
    rw [Finset.range_add_one, Finset.image_insert, ← Finset.union_singleton,
      image_sum_powerset_union hdisj, subset_sums_two_pow_mul c hc t]
    have hsing : ({2 ^ t * c} : Finset ℕ).powerset.image (fun u => ∑ x ∈ u, x) =
        {0, 2 ^ t * c} := by
      ext z
      simp only [Finset.mem_image, Finset.mem_powerset, Finset.subset_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨u, rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨∅, Or.inl rfl, by simp⟩
        · exact ⟨{2 ^ t * c}, Or.inr rfl, by simp⟩
    rw [hsing]
    ext z
    simp only [Finset.mem_image₂, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, b, rfl | rfl, rfl⟩
      · exact ⟨q, by omega, by simp⟩
      · refine ⟨q + 2 ^ t, ?_, by ring⟩
        rw [pow_succ]; omega
    · rintro ⟨r, hr, rfl⟩
      rw [pow_succ] at hr
      by_cases hlt : r < 2 ^ t
      · exact ⟨r * c, ⟨r, hlt, rfl⟩, 0, Or.inl rfl, by simp⟩
      · refine ⟨(r - 2 ^ t) * c, ⟨r - 2 ^ t, by omega, rfl⟩, 2 ^ t * c, Or.inr rfl, ?_⟩
        have hle : 2 ^ t ≤ r := by omega
        zify [hle]
        ring

@[category textbook, AMS 11]
theorem a_eq_self_of_perfect_of_even (n : ℕ) (hperf : n.Perfect) (heven : Even n) :
    a n = n := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  obtain ⟨k, m, hm_odd, hn_eq⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_zero : k = 0 := by omega
    rw [hk_zero, pow_zero, one_mul] at hn_eq
    rw [hn_eq] at heven
    exact Nat.not_even_iff_odd.mpr hm_odd heven
  have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hn_eq; exact hn0 hn_eq
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; exact Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr hd))).pow_left k
  have hsum2n : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hsigma : (2 ^ (k + 1) - 1) * (∑ y ∈ m.divisors, y) = 2 ^ (k + 1) * m := by
    have h1 := sum_divisors_mul_of_coprime (pos_iff_ne_zero.mp (by positivity)) hm0 hcop
    rw [← hn_eq, hsum2n, sum_two_pow_divisors k] at h1
    rw [← h1, hn_eq]
    ring
  have hcop_mers : Nat.Coprime (2 ^ (k + 1) - 1) (2 ^ (k + 1)) := by
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.coprime_comm]
    simpa [Nat.sub_add_cancel h1] using
      (Nat.coprime_self_add_left (m := 2 ^ (k + 1) - 1) (n := 1)).mpr
        (Nat.coprime_one_left (2 ^ (k + 1) - 1))
  have hm_dvd : (2 ^ (k + 1) - 1) ∣ m := by
    refine hcop_mers.dvd_of_dvd_mul_left ?_
    exact ⟨∑ y ∈ m.divisors, y, hsigma.symm⟩
  rcases hm_dvd with ⟨q, hmq⟩
  have hmers_ge3 : 3 ≤ 2 ^ (k + 1) - 1 := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hmq; exact hm0 hmq
  have hsum_m : ∑ y ∈ m.divisors, y = m + q := by
    have hpos : 0 < 2 ^ (k + 1) - 1 := by omega
    have h2 : (2 ^ (k + 1) - 1) * (∑ y ∈ m.divisors, y) = (2 ^ (k + 1) - 1) * (m + q) := by
      rw [hsigma, hmq]
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      zify [h1]
      ring
    exact Nat.eq_of_mul_eq_mul_left hpos h2
  have hq1 : q = 1 := by
    by_contra hq_ne
    have hq_gt1 : 1 < q := by omega
    have hq_lt_m : q < m := by rw [hmq]; nlinarith
    have hsub : ({1, q, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      rcases hx with h1 | h2 | h3
      · rw [h1]; exact ⟨one_dvd m, hm0⟩
      · rw [h2]; exact ⟨⟨2 ^ (k + 1) - 1, by rw [hmq]; ring⟩, hm0⟩
      · rw [h3]; exact ⟨dvd_refl m, hm0⟩
    have hle : ∑ x ∈ ({1, q, m} : Finset ℕ), x ≤ ∑ y ∈ m.divisors, y :=
      Finset.sum_le_sum_of_subset hsub
    have hcard : ∑ x ∈ ({1, q, m} : Finset ℕ), x = 1 + q + m := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      ring
    omega
  subst hq1
  rw [mul_one] at hmq
  have hm_gt1 : 1 < m := by omega
  have hm_prop_sum : ∑ x ∈ m.properDivisors, x = 1 := by
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
    omega
  have h1_sub : ({1} : Finset ℕ) ⊆ m.properDivisors := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, Nat.mem_properDivisors]
    exact ⟨one_dvd m, hm_gt1⟩
  have hm_prop : m.properDivisors = {1} :=
    (Nat.eq_properDivisors_of_subset_of_sum_eq_sum h1_sub (by simp [hm_prop_sum])).symm
  have hm_div : m.divisors = {1, m} := by
    rw [← Nat.insert_self_properDivisors hm0, hm_prop, Finset.pair_comm]
  let S₁ : Finset ℕ := (Finset.range (k + 1)).image (2 ^ ·)
  let S₂ : Finset ℕ := (Finset.range k).image (fun i => 2 ^ i * m)
  have hdisj_S : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_range] at hx₁ hx₂
    rcases hx₁ with ⟨i, _, rfl⟩
    rcases hx₂ with ⟨j, _, hxj⟩
    have hm_dvd_2i : m ∣ 2 ^ i := ⟨2 ^ j, by rw [← hxj]; ring⟩
    have hm_cop_2i : Nat.Coprime m (2 ^ i) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro hd; exact Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr hd))).symm.pow_right i
    have : m ∣ 1 := hm_cop_2i.dvd_of_dvd_mul_left (by simpa using hm_dvd_2i)
    have : m ≤ 1 := Nat.le_of_dvd (by omega) this
    omega
  have hprop_eq : n.properDivisors = S₁ ∪ S₂ := by
    ext d
    rw [Nat.mem_properDivisors]
    constructor
    · rintro ⟨hdn, hdlt⟩
      have hd_mem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdn, hn0⟩
      rw [hn_eq, divisors_mul_eq_image₂ (by positivity) hm0, hm_div,
        Nat.divisors_prime_pow Nat.prime_two k] at hd_mem
      simp only [Finset.mem_image₂, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton] at hd_mem
      rcases hd_mem with ⟨_, ⟨i, hi, rfl⟩, y, rfl | rfl, rfl⟩
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by simp⟩)
      · have hik : i < k := by
          by_contra hge
          have hik_eq : i = k := by omega
          rw [hik_eq, ← hn_eq] at hdlt
          omega
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hik, rfl⟩)
    · intro hd
      rcases Finset.mem_union.mp hd with hd₁ | hd₂
      · simp only [S₁, Finset.mem_image, Finset.mem_range] at hd₁
        rcases hd₁ with ⟨i, hi, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hn_eq]
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) m
        · have hle : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          rw [hn_eq]
          calc 2 ^ i ≤ 2 ^ k := hle
            _ = 2 ^ k * 1 := (mul_one _).symm
            _ < 2 ^ k * m := Nat.mul_lt_mul_of_pos_left hm_gt1 (by positivity)
      · simp only [S₂, Finset.mem_image, Finset.mem_range] at hd₂
        rcases hd₂ with ⟨i, hi, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hn_eq]
          exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) m
        · have hlt : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by omega) hi
          rw [hn_eq]
          exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hS₁_sums : S₁.powerset.image (fun s => ∑ x ∈ s, x) = Finset.range (m + 1) := by
    have h := subset_sums_two_pow_mul 1 (by omega) (k + 1)
    simp only [mul_one] at h
    have hS₁_def : (Finset.range (k + 1)).image (fun i => 2 ^ i) = S₁ := rfl
    rw [← hS₁_def, h, Finset.image_id', hmq]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    rw [Nat.sub_add_cancel h1]
  have hS₂_sums : S₂.powerset.image (fun s => ∑ x ∈ s, x) =
      (Finset.range (2 ^ k)).image (· * m) :=
    subset_sums_two_pow_mul m (by omega) k
  have hall : n.properDivisors.powerset.image (fun s => ∑ x ∈ s, x) = Finset.range (n + 1) := by
    rw [hprop_eq, image_sum_powerset_union hdisj_S, hS₁_sums, hS₂_sums]
    ext z
    simp only [Finset.mem_image₂, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨r, hr, _, ⟨q, hq, rfl⟩, rfl⟩
      have hq_le : q ≤ 2 ^ k - 1 := by omega
      have hqm : q * m ≤ (2 ^ k - 1) * m := Nat.mul_le_mul_right m hq_le
      have h1k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      have htot : (2 ^ k - 1) * m + m = n := by
        rw [hn_eq]; zify [h1k]; ring
      omega
    · intro hz
      by_cases hzn : z = n
      · subst hzn
        have h1k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
        refine ⟨m, by omega, (2 ^ k - 1) * m, ⟨2 ^ k - 1, by omega, rfl⟩, ?_⟩
        rw [hn_eq]; zify [h1k]; ring
      · have hzlt : z < 2 ^ k * m := by omega
        refine ⟨z % m, ?_, (z / m) * m, ⟨z / m, ?_, rfl⟩, ?_⟩
        · exact lt_trans (Nat.mod_lt z (by omega)) (by omega)
        · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hzlt
        · have := Nat.div_add_mod z m; linarith
  rw [a, hall, Finset.card_range]
  omega

end OeisA193279

/-! ## 2. `FormalConjectures/Wikipedia/ProthPrime.lean` (lines 41-94) -/

namespace ProthPrime

def IsProthNumber (N : ℕ) : Prop :=
  ∃ k n : ℕ, Odd k ∧ 1 ≤ n ∧ k < 2 ^ n ∧ N = k * 2 ^ n + 1

def IsProthPrime (N : ℕ) : Prop :=
  N.Prime ∧ IsProthNumber N

@[category textbook, AMS 11]
theorem proth_primality_criterion (N : ℕ) (hN : IsProthNumber N) :
    N.Prime ↔ ∃ a : ZMod N, a ^ ((N - 1) / 2) = -1 := by
  rcases hN with ⟨k, n, hk_odd, hn1, hk_lt, hNeq⟩
  have hk1 : 1 ≤ k := hk_odd.pos
  have h2n_ge2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn1
  have hN_ge3 : 3 ≤ N := by nlinarith
  have hhalf : (N - 1) / 2 = k * 2 ^ (n - 1) := by
    have hn_eq : k * 2 ^ n = 2 * (k * 2 ^ (n - 1)) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    rw [hNeq, Nat.add_sub_cancel, hn_eq, Nat.mul_div_right _ (by omega)]
  constructor
  · intro hp
    have : Fact N.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod N)ˣ)
    have hcard : Nat.card (ZMod N)ˣ = N - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    rw [hcard] at hg
    let m := (N - 1) / 2
    have hm2 : m * 2 = N - 1 := by
      dsimp [m]; rw [hhalf, hNeq, Nat.add_sub_cancel]
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    refine ⟨(g : ZMod N), ?_⟩
    have hsq : ((g : ZMod N) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, hm2, ← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]
    rcases sq_eq_one_iff.mp hsq with h1 | hneg1
    · exfalso
      have hu1 : g ^ m = 1 := Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)
      have h2nm1_pos : 0 < 2 ^ (n - 1) := by positivity
      have hm_pos : 0 < m := by dsimp [m]; rw [hhalf]; exact Nat.mul_pos hk1 h2nm1_pos
      have hle : orderOf g ≤ m := orderOf_le_of_pow_eq_one hm_pos hu1
      have hm_lt : m < N - 1 := by
        have : 2 * m = N - 1 := by linarith
        omega
      omega
    · exact hneg1
  · rintro ⟨a, ha⟩
    by_contra hnotp
    have hN_pos : 0 < N := by omega
    let p := N.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ N := Nat.minFac_dvd N
    have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self hN_pos hnotp
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      rw [hp2, hNeq] at hp_dvd
      have h2dvd : 2 ∣ k * 2 ^ n := ⟨k * 2 ^ (n - 1), by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring⟩
      have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2dvd).mp hp_dvd
      omega
    have hp_gt2 : 2 < p := lt_of_le_of_ne hp_prime.two_le hp_ne2.symm
    have : Fact p.Prime := ⟨hp_prime⟩
    have : Fact (2 < p) := ⟨hp_gt2⟩
    let φ : ZMod N →+* ZMod p := ZMod.castHom hp_dvd (ZMod p)
    let b : ZMod p := φ a
    have hb_pow : b ^ (k * 2 ^ (n - 1)) = -1 := by
      dsimp [b]
      rw [← map_pow, ← hhalf, ha, map_neg, map_one]
    let x : ZMod p := b ^ k
    have hx_half : x ^ (2 ^ (n - 1)) = -1 := by
      dsimp [x]; rw [← pow_mul, hb_pow]
    have hx_full : x ^ (2 ^ n) = 1 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, pow_mul, hx_half, neg_one_sq]
    have hx_ne0 : x ≠ 0 := by
      intro hx0
      rw [hx0, zero_pow (by positivity)] at hx_full
      exact zero_ne_one hx_full
    let u : (ZMod p)ˣ := Units.mk0 x hx_ne0
    have hu_full : u ^ (2 ^ n) = 1 := by
      ext; simp [u, hx_full]
    have hu_half_ne1 : u ^ (2 ^ (n - 1)) ≠ 1 := by
      intro hu1
      have hval : ((u ^ (2 ^ (n - 1)) : (ZMod p)ˣ) : ZMod p) = 1 := by rw [hu1]; rfl
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, u] at hval
      rw [hx_half] at hval
      exact ZMod.neg_one_ne_one hval
    have hord_dvd : orderOf u ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hu_full
    obtain ⟨j, hj_le, hord_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
    have hjn : j = n := by
      by_contra hne
      have hj_le' : j ≤ n - 1 := by omega
      have hdvd_half : orderOf u ∣ 2 ^ (n - 1) := by
        rw [hord_eq]; exact Nat.pow_dvd_pow 2 hj_le'
      exact hu_half_ne1 (orderOf_dvd_iff_pow_eq_one.mp hdvd_half)
    rw [hjn] at hord_eq
    have h2n_dvd_pm1 : 2 ^ n ∣ p - 1 := by
      have hdvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
      rw [hord_eq, ZMod.card_units_eq_totient, Nat.totient_prime hp_prime] at hdvd_card
      exact hdvd_card
    have h2n_le : 2 ^ n ≤ p - 1 := Nat.le_of_dvd (by omega) h2n_dvd_pm1
    have hp_ge : 2 ^ n + 1 ≤ p := by omega
    have hp_sq_ge : (2 ^ n + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge 2
    nlinarith

end ProthPrime

/-! ## 3. `FormalConjectures/Wikipedia/MaximalPrimeGap.lean` (lines 45-89) -/

namespace MaximalPrimeGap

def IsMaximalPrimeGapIndex (n : ℕ) : Prop :=
  ∀ m : ℕ, m < n → primeGap m < primeGap n

private lemma exists_primeGap_gt (B : ℕ) : ∃ n : ℕ, B < primeGap n := by
  classical
  let M : ℕ := (B + 2).factorial + 2
  have hfact_ge2 : 2 ≤ (B + 2).factorial := by
    calc 2 = (2 : ℕ).factorial := by norm_num
      _ ≤ (B + 2).factorial := Nat.factorial_le (by omega)
  have hcomp : ∀ j ≤ B, ¬ (M + j).Prime := by
    intro j hj hp
    have hdvd_fact : j + 2 ∣ (B + 2).factorial :=
      Nat.dvd_factorial (by omega) (by omega)
    have hdvd_sum : j + 2 ∣ M + j := by
      dsimp [M]
      rw [show (B + 2).factorial + 2 + j = (B + 2).factorial + (j + 2) by omega]
      exact dvd_add hdvd_fact (dvd_refl _)
    rcases hp.eq_one_or_self_of_dvd (j + 2) hdvd_sum with h1 | hself
    · omega
    · dsimp [M] at hself; omega
  have hex : ∃ k : ℕ, M ≤ k.nth Nat.Prime := by
    refine ⟨M, ?_⟩
    exact StrictMono.id_le (Nat.nth_strictMono Nat.infinite_setOfPred_prime) M
  let r := Nat.find hex
  have hr_spec : M ≤ r.nth Nat.Prime := Nat.find_spec hex
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    rw [hr0, Nat.nth_prime_zero_eq_two] at hr_spec
    dsimp [M] at hr_spec
    omega
  let n := r - 1
  have hr_eq : r = n + 1 := by omega
  have hn_lt_r : n < r := by omega
  have hpn_lt : n.nth Nat.Prime < M := not_le.mp (Nat.find_min hex hn_lt_r)
  have hpr_prime : (r.nth Nat.Prime).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r
  have hpr_gt : M + B < r.nth Nat.Prime := by
    by_contra hle
    have hle' : r.nth Nat.Prime ≤ M + B := Nat.le_of_not_lt hle
    let j := r.nth Nat.Prime - M
    have hj_le : j ≤ B := by omega
    have hj_eq : M + j = r.nth Nat.Prime := by omega
    rw [← hj_eq] at hpr_prime
    exact hcomp j hj_le hpr_prime
  refine ⟨n, ?_⟩
  unfold primeGap
  rw [← hr_eq]
  omega

@[category textbook, AMS 11]
theorem infinite_maximalPrimeGapIndex :
    {n : ℕ | IsMaximalPrimeGapIndex n}.Infinite := by
  classical
  refine Set.infinite_of_forall_exists_gt ?_
  intro N
  let B := (Finset.range (N + 1)).sup primeGap
  have hex : ∃ k : ℕ, B < primeGap k := exists_primeGap_gt B
  let n := Nat.find hex
  have hn_spec : B < primeGap n := Nat.find_spec hex
  have hN_lt_n : N < n := by
    by_contra hle
    have hle' : n ≤ N := Nat.le_of_not_lt hle
    have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hsup : primeGap n ≤ B := Finset.le_sup (f := primeGap) hmem
    omega
  have hn_rec : IsMaximalPrimeGapIndex n := by
    intro m hm
    have hm_le : primeGap m ≤ B := not_lt.mp (Nat.find_min hex hm)
    exact lt_of_le_of_lt hm_le hn_spec
  exact ⟨n, hn_rec, hN_lt_n⟩

end MaximalPrimeGap

/-! ## 4. `FormalConjectures/ErdosProblems/780.lean` (lines 35-67) -/

namespace Erdos780

@[category textbook, AMS 5]
theorem erdos_780.variants.sharp (k r t : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ∃ c : {e : Finset (Fin (k * r - 1 + (t - 1) * (k - 1))) // e.card = r} → Fin t,
      ¬ ∃ (i : Fin t) (e : Fin k → {e : Finset (Fin (k * r - 1 + (t - 1) * (k - 1))) //
          e.card = r}), (∀ j, c (e j) = i) ∧ Pairwise fun a b ↦ Disjoint (e a).1 (e b).1 := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨fun _ => ⟨0, ht⟩, ?_⟩
    rintro ⟨_, e, _, _⟩
    let e₀ := e ⟨0, by omega⟩
    have hcard_le : e₀.1.card ≤ Fintype.card (Fin (1 * r - 1 + (t - 1) * (1 - 1))) :=
      Finset.card_le_univ _
    rw [e₀.2, Fintype.card_fin] at hcard_le
    omega
  · have hk2 : 2 ≤ k := by omega
    have hkm1_pos : 0 < k - 1 := by omega
    have hkr_ge2 : 2 ≤ k * r := by nlinarith
    let N := k * r - 1 + (t - 1) * (k - 1)
    let S (s : Finset (Fin N)) : Finset ℕ :=
      (s.filter (fun v : Fin N => v.val < (t - 1) * (k - 1))).image (fun v => v.val / (k - 1))
    have hS_lt : ∀ (s : Finset (Fin N)) (hS : (S s).Nonempty), (S s).min' hS < t - 1 := by
      intro s hS
      have hmem := Finset.min'_mem (S s) hS
      simp only [S, Finset.mem_image, Finset.mem_filter] at hmem
      rcases hmem with ⟨v, ⟨_, hv_lt⟩, hveq⟩
      rw [← hveq]
      rw [mul_comm (t - 1) (k - 1)] at hv_lt
      exact Nat.div_lt_of_lt_mul hv_lt
    let c : {e : Finset (Fin N) // e.card = r} → Fin t := fun e =>
      if hS : (S e.1).Nonempty then
        ⟨(S e.1).min' hS, lt_of_lt_of_le (hS_lt e.1 hS) (by omega)⟩
      else
        ⟨t - 1, by omega⟩
    refine ⟨c, ?_⟩
    rintro ⟨i, e, hcol, hdisj⟩
    by_cases hi_lt : i.val < t - 1
    · have hex_v : ∀ j : Fin k, ∃ v ∈ (e j).1,
          v.val < (t - 1) * (k - 1) ∧ v.val / (k - 1) = i.val := by
        intro j
        have hcj := congrArg Fin.val (hcol j)
        dsimp [c] at hcj
        split_ifs at hcj with hS
        · simp only at hcj
          have hmem : i.val ∈ S (e j).1 := hcj ▸ Finset.min'_mem (S (e j).1) hS
          simp only [S, Finset.mem_image, Finset.mem_filter] at hmem
          rcases hmem with ⟨v, ⟨hv_mem, hv_lt⟩, hv_div⟩
          exact ⟨v, hv_mem, hv_lt, hv_div⟩
        · simp only at hcj
          omega
      choose f hf_mem hf_lt hf_div using hex_v
      let g : Fin k → Fin (k - 1) := fun j => ⟨(f j).val % (k - 1), Nat.mod_lt _ hkm1_pos⟩
      have hg_inj : Function.Injective g := by
        intro j₁ j₂ hgeq
        by_contra hjne
        have hmod : (f j₁).val % (k - 1) = (f j₂).val % (k - 1) := congrArg Fin.val hgeq
        have hval_eq : (f j₁).val = (f j₂).val := by
          have h1 := Nat.div_add_mod (f j₁).val (k - 1)
          have h2 := Nat.div_add_mod (f j₂).val (k - 1)
          rw [hf_div j₁, hmod] at h1
          rw [hf_div j₂] at h2
          omega
        have hf_eq : f j₁ = f j₂ := Fin.ext hval_eq
        have hdis : Disjoint (e j₁).1 (e j₂).1 := hdisj hjne
        exact Finset.disjoint_left.mp hdis (hf_mem j₁) (hf_eq ▸ hf_mem j₂)
      have hcard_k : Fintype.card (Fin k) ≤ Fintype.card (Fin (k - 1)) :=
        Fintype.card_le_of_injective g hg_inj
      simp only [Fintype.card_fin] at hcard_k
      omega
    · have hi_eq : i.val = t - 1 := by omega
      have h_ge : ∀ (j : Fin k) (v : Fin N), v ∈ (e j).1 → (t - 1) * (k - 1) ≤ v.val := by
        intro j v hv
        by_contra hv_lt
        have hv_lt' : v.val < (t - 1) * (k - 1) := Nat.lt_of_not_ge hv_lt
        have hS_ne : (S (e j).1).Nonempty := by
          refine ⟨v.val / (k - 1), Finset.mem_image.mpr ⟨v, ?_, rfl⟩⟩
          exact Finset.mem_filter.mpr ⟨hv, hv_lt'⟩
        have hcj := congrArg Fin.val (hcol j)
        dsimp [c] at hcj
        rw [dif_pos hS_ne] at hcj
        simp only at hcj
        have hlt := hS_lt (e j).1 hS_ne
        omega
      let U : Finset (Fin N) := Finset.univ.biUnion (fun j : Fin k => (e j).1)
      have hU_card : U.card = k * r := by
        dsimp [U]
        rw [Finset.card_biUnion]
        · simp [(e _).2]
        · intro a _ b _ hab
          exact hdisj hab
      let shift : Fin N → Fin (k * r - 1) := fun v =>
        if hv : (t - 1) * (k - 1) ≤ v.val then
          ⟨v.val - (t - 1) * (k - 1), by have := v.isLt; dsimp [N] at this; omega⟩
        else
          ⟨0, by omega⟩
      have hinj : Set.InjOn shift (U : Set (Fin N)) := by
        intro v₁ hv₁ v₂ hv₂ hseq
        simp only [Finset.mem_coe, U, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv₁ hv₂
        rcases hv₁ with ⟨j₁, hv₁⟩
        rcases hv₂ with ⟨j₂, hv₂⟩
        have hg₁ := h_ge j₁ v₁ hv₁
        have hg₂ := h_ge j₂ v₂ hv₂
        have hval := congrArg Fin.val hseq
        dsimp [shift] at hval
        rw [dif_pos hg₁, dif_pos hg₂] at hval
        simp only at hval
        exact Fin.ext (by omega)
      have hcard_le : U.card ≤ (U.image shift).card :=
        (Finset.card_image_of_injOn hinj).symm.le
      have himg_le : (U.image shift).card ≤ Fintype.card (Fin (k * r - 1)) :=
        Finset.card_le_univ _
      rw [hU_card, Fintype.card_fin] at *
      omega

end Erdos780

/-! ## 5. `FormalConjectures/Wikipedia/SquarePacking.lean` (lines 51-158) -/

namespace SquarePacking

def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

def UnitSquare : Set ℝ² := Square 1

def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

def UnitCircle : Set ℝ² := Circle 1

structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

private noncomputable def translate2d (dx dy : ℝ) : ℝ² ≃ᵢ ℝ² where
  toEquiv := Equiv.addRight (WithLp.toLp 2 ![dx, dy])
  isometry_toFun := Isometry.of_dist_eq fun x y => dist_add_right x y _

private lemma translate2d_apply_zero (dx dy : ℝ) (p : ℝ²) :
    (translate2d dx dy p) 0 = p 0 + dx := rfl

private lemma translate2d_apply_one (dx dy : ℝ) (p : ℝ²) :
    (translate2d dx dy p) 1 = p 1 + dy := rfl

private noncomputable def threeSquareEmb : Fin 3 → (ℝ² ≃ᵢ ℝ²)
  | ⟨0, _⟩ => translate2d (-1) (-13 / 16)
  | ⟨1, _⟩ => translate2d 0 (-13 / 16)
  | ⟨2, _⟩ => translate2d (-1 / 2) (3 / 16)

@[category textbook, AMS 51]
theorem three_square_packing_in_circle_bound :
    Nonempty (Packing 3 UnitSquare (Circle ((5 * NNReal.sqrt 17) / 16))) := by
  have hr2 : ((((5 * NNReal.sqrt 17) / 16 : ℝ≥0) : ℝ)) ^ 2 = 425 / 256 := by
    push_cast
    have h17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    nlinarith
  refine ⟨⟨threeSquareEmb, ?_, ?_⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    rcases hp with ⟨hp0a, hp0b, hp1a, hp1b⟩
    rcases hq with ⟨hq0a, hq0b, hq1a, hq1b⟩
    have hc0 := congrFun (congrArg WithLp.ofLp heq) 0
    have hc1 := congrFun (congrArg WithLp.ofLp heq) 1
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact hij rfl
    | ⟨1, _⟩, ⟨1, _⟩ => exact hij rfl
    | ⟨2, _⟩, ⟨2, _⟩ => exact hij rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [threeSquareEmb] at hc0
      rw [translate2d_apply_zero, translate2d_apply_zero] at hc0
      linarith
    | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp [threeSquareEmb] at hc0
      rw [translate2d_apply_zero, translate2d_apply_zero] at hc0
      linarith
    | ⟨0, _⟩, ⟨2, _⟩ =>
      dsimp [threeSquareEmb] at hc1
      rw [translate2d_apply_one, translate2d_apply_one] at hc1
      linarith
    | ⟨2, _⟩, ⟨0, _⟩ =>
      dsimp [threeSquareEmb] at hc1
      rw [translate2d_apply_one, translate2d_apply_one] at hc1
      linarith
    | ⟨1, _⟩, ⟨2, _⟩ =>
      dsimp [threeSquareEmb] at hc1
      rw [translate2d_apply_one, translate2d_apply_one] at hc1
      linarith
    | ⟨2, _⟩, ⟨1, _⟩ =>
      dsimp [threeSquareEmb] at hc1
      rw [translate2d_apply_one, translate2d_apply_one] at hc1
      linarith
    | ⟨n + 3, hi⟩, _ => exact absurd hi (by omega)
    | _, ⟨n + 3, hj⟩ => exact absurd hj (by omega)
  · intro i x hx
    rcases hx with ⟨p, hp, rfl⟩
    rcases hp with ⟨hp0a, hp0b, hp1a, hp1b⟩
    simp only [Circle, Set.mem_ofPred_eq, hr2]
    match i with
    | ⟨0, _⟩ =>
      dsimp [threeSquareEmb]
      rw [translate2d_apply_zero, translate2d_apply_one]
      nlinarith
    | ⟨1, _⟩ =>
      dsimp [threeSquareEmb]
      rw [translate2d_apply_zero, translate2d_apply_one]
      nlinarith
    | ⟨2, _⟩ =>
      dsimp [threeSquareEmb]
      rw [translate2d_apply_zero, translate2d_apply_one]
      nlinarith
    | ⟨n + 3, hi⟩ => exact absurd hi (by omega)

end SquarePacking

#print axioms OeisA193279.a_eq_self_of_perfect_of_even
#print axioms ProthPrime.proth_primality_criterion
#print axioms MaximalPrimeGap.infinite_maximalPrimeGapIndex
#print axioms Erdos780.erdos_780.variants.sharp
#print axioms SquarePacking.three_square_packing_in_circle_bound
