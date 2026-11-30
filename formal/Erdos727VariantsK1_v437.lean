import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

open scoped Nat

namespace Erdos727

private lemma nat_div_eq_of_bounds {a b q : ℕ} (hb : 0 < b)
    (h1 : q * b ≤ a) (h2 : a < (q + 1) * b) : a / b = q := by
  have hle : q ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr h1
  have hlt : a / b < q + 1 := (Nat.div_lt_iff_lt_mul hb).mpr h2
  omega

private lemma two_mul_div_le_div_two_mul (n d : ℕ) : 2 * (n / d) ≤ (2 * n) / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)]
    calc 2 * (n / d) * d = 2 * (d * (n / d)) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.mul_div_le n d)

private lemma pow_dvd_centralBinom_of_carries {p n : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS_pos : ∀ i ∈ S, 1 ≤ i)
    (hS_carry : ∀ i ∈ S, 2 * (n / p ^ i) + 1 ≤ (2 * n) / p ^ i) :
    p ^ S.card ∣ (2 * n).choose n := by
  have : Fact p.Prime := ⟨hp⟩
  have hch_pos : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [multiplicity_dvd_iff_le hch_pos]
  have hfac : (2 * n).choose n * n ! * n ! = (2 * n)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    simpa [show 2 * n - n = n by omega] using this
  have hval : multiplicity p ((2 * n).choose n) + 2 * multiplicity p (n !) = multiplicity p ((2 * n)!) := by
    have h1 := Nat.multiplicity_mul (p := p) (mul_ne_zero hch_pos (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n)
    have h2 := Nat.multiplicity_mul (p := p) hch_pos (Nat.factorial_ne_zero n)
    rw [← hfac, h1, h2]; ring
  let b := max (Nat.log p (2 * n) + 1) (S.sup id + 1)
  have hb2 : Nat.log p (2 * n) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hb1 : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb2
  have hS_sub : S ⊆ Finset.Ico 1 b := by
    intro i hi
    rw [Finset.mem_Ico]
    refine ⟨hS_pos i hi, ?_⟩
    have hle : i ≤ S.sup id := Finset.le_sup (f := id) hi
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  rw [multiplicity_factorial hb2, multiplicity_factorial hb1] at hval
  have hsum : ∑ i ∈ Finset.Ico 1 b, (2 * (n / p ^ i)) + S.card ≤ ∑ i ∈ Finset.Ico 1 b, ((2 * n) / p ^ i) := by
    have hsplit : ∑ i ∈ Finset.Ico 1 b, ((2 * n) / p ^ i) =
        ∑ i ∈ S, ((2 * n) / p ^ i) + ∑ i ∈ Finset.Ico 1 b \ S, ((2 * n) / p ^ i) := by
      rw [← Finset.sum_sdiff hS_sub]; ring
    have hsplit2 : ∑ i ∈ Finset.Ico 1 b, (2 * (n / p ^ i)) =
        ∑ i ∈ S, (2 * (n / p ^ i)) + ∑ i ∈ Finset.Ico 1 b \ S, (2 * (n / p ^ i)) := by
      rw [← Finset.sum_sdiff hS_sub]; ring
    rw [hsplit, hsplit2]
    have hA : ∑ i ∈ S, (2 * (n / p ^ i)) + S.card ≤ ∑ i ∈ S, ((2 * n) / p ^ i) := by
      calc ∑ i ∈ S, (2 * (n / p ^ i)) + S.card
          = ∑ i ∈ S, (2 * (n / p ^ i) + 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ S, ((2 * n) / p ^ i) := Finset.sum_le_sum (fun i hi => hS_carry i hi)
    have hB : ∑ i ∈ Finset.Ico 1 b \ S, (2 * (n / p ^ i)) ≤ ∑ i ∈ Finset.Ico 1 b \ S, ((2 * n) / p ^ i) :=
      Finset.sum_le_sum (fun i _ => two_mul_div_le_div_two_mul n (p ^ i))
    omega
  rw [← Finset.mul_sum] at hsum
  omega

private lemma factorial_sq_dvd_of_choose_dvd {n : ℕ} (h : (n + 1) ^ 2 ∣ (2 * n).choose n) :
    (n + 1)! ^ 2 ∣ (2 * n)! := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hfac : (2 * n).choose n * n ! * n ! = (2 * n)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    simpa [show 2 * n - n = n by omega] using this
  rw [← hfac, hc, Nat.factorial_succ]
  ring

private lemma pq_works {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (h1 : 3 * p < 2 * q) (h2 : q < 2 * p) :
    (p * q - 1 + 1)! ^ 2 ∣ (2 * (p * q - 1))! := by
  have hpq_pos : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  have hsub : p * q - 1 + 1 = p * q := Nat.sub_add_cancel hpq_pos
  have hlt : p < q := by omega
  have hne : p ≠ q := ne_of_lt hlt
  have hcop : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow 2 2
  apply factorial_sq_dvd_of_choose_dvd
  rw [hsub, mul_pow]
  apply hcop.mul_dvd_of_dvd_of_dvd
  · -- p^2 ∣ choose (2n) n
    have hcard : ({1, 2} : Finset ℕ).card = 2 := by decide
    have hres := pow_dvd_centralBinom_of_carries (n := p * q - 1) hp {1, 2}
      (by intro i hi; simp at hi; omega)
      (by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · simp only [pow_one]
          have hd1 : (p * q - 1) / p = q - 1 := by
            apply nat_div_eq_of_bounds hp.pos
            · have : (q - 1) * p + p = p * q := by
                have : 1 ≤ q := by omega
                zify [this]; ring
              omega
            · have : (q - 1 + 1) * p = p * q := by
                have : 1 ≤ q := by omega
                zify [this]; ring
              omega
          have hd2 : (2 * (p * q - 1)) / p = 2 * q - 1 := by
            apply nat_div_eq_of_bounds hp.pos
            · have : (2 * q - 1) * p + p = 2 * (p * q) := by
                have : 1 ≤ 2 * q := by omega
                zify [this]; ring
              omega
            · have : (2 * q - 1 + 1) * p = 2 * (p * q) := by
                have : 1 ≤ 2 * q := by omega
                zify [this]; ring
              omega
          omega
        · have hd1 : (p * q - 1) / p ^ 2 = 1 := by
            apply nat_div_eq_of_bounds (pow_pos hp.pos 2) <;> nlinarith only [hp3, h1, h2, hsub]
          have hd2 : 3 ≤ (2 * (p * q - 1)) / p ^ 2 := by
            rw [Nat.le_div_iff_mul_le (pow_pos hp.pos 2)]
            have h2sub : 2 * (p * q - 1) + 2 = 2 * (p * q) := by omega
            nlinarith only [hp3, h1, h2sub]
          omega)
    rwa [hcard] at hres
  · -- q^2 ∣ choose (2n) n
    have hcard : ({1, 2} : Finset ℕ).card = 2 := by decide
    have hres := pow_dvd_centralBinom_of_carries (n := p * q - 1) hq {1, 2}
      (by intro i hi; simp at hi; omega)
      (by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · simp only [pow_one]
          have hd1 : (p * q - 1) / q = p - 1 := by
            apply nat_div_eq_of_bounds hq.pos
            · have : (p - 1) * q + q = p * q := by
                have : 1 ≤ p := by omega
                zify [this]; ring
              omega
            · have : (p - 1 + 1) * q = p * q := by
                have : 1 ≤ p := by omega
                zify [this]; ring
              omega
          have hd2 : (2 * (p * q - 1)) / q = 2 * p - 1 := by
            apply nat_div_eq_of_bounds hq.pos
            · have : (2 * p - 1) * q + q = 2 * (p * q) := by
                have : 1 ≤ 2 * p := by omega
                zify [this]; ring
              omega
            · have : (2 * p - 1 + 1) * q = 2 * (p * q) := by
                have : 1 ≤ 2 * p := by omega
                zify [this]; ring
              omega
          omega
        · have hd1 : (p * q - 1) / q ^ 2 = 0 := by
            apply Nat.div_eq_of_lt
            nlinarith only [hlt, hsub, hp3]
          have hd2 : 1 ≤ (2 * (p * q - 1)) / q ^ 2 := by
            rw [Nat.le_div_iff_mul_le (pow_pos hq.pos 2)]
            have h2sub : 2 * (p * q - 1) + 2 = 2 * (p * q) := by omega
            nlinarith only [hp3, hlt, h2, h2sub]
          omega)
    rwa [hcard] at hres

private lemma four_pq_works {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp11 : 11 ≤ p) (h1 : 11 * p < 8 * q) (h2 : 2 * q < 3 * p)
    (hnotpow : ∀ m : ℕ, p * q ≠ 2 ^ m + 1) :
    (4 * p * q - 1 + 1)! ^ 2 ∣ (2 * (4 * p * q - 1))! := by
  have hq11 : 11 ≤ q := by omega
  have hpq_ge : 121 ≤ p * q := by nlinarith only [hp11, hq11]
  have hpq_pos : 1 ≤ 4 * p * q := by nlinarith only [hpq_ge]
  have hsub : 4 * p * q - 1 + 1 = 4 * p * q := Nat.sub_add_cancel hpq_pos
  have hlt : p < q := by omega
  have hne : p ≠ q := ne_of_lt hlt
  have hcop_pq : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((Nat.coprime_primes hp hq).mpr hne).pow 2 2
  have hcop_2p : Nat.Coprime (2 ^ 4) (p ^ 2) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow 4 2
  have hcop_2q : Nat.Coprime (2 ^ 4) (q ^ 2) :=
    ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow 4 2
  have hcop_2pq : Nat.Coprime (2 ^ 4) (p ^ 2 * q ^ 2) := hcop_2p.mul_right hcop_2q
  apply factorial_sq_dvd_of_choose_dvd
  rw [hsub]
  have hpow_eq : (4 * p * q) ^ 2 = 2 ^ 4 * (p ^ 2 * q ^ 2) := by ring
  rw [hpow_eq]
  apply hcop_2pq.mul_dvd_of_dvd_of_dvd
  · -- 2^4 ∣ choose (2n) n
    let k := p * q - 1
    have hk_def : k = p * q - 1 := rfl
    have hk_ge : 120 ≤ k := by omega
    have hk_ne : k ≠ 0 := by omega
    have hn_eq : 4 * p * q - 1 = 4 * k + 3 := by
      have : 4 * p * q = 4 * (p * q) := by ring
      omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let a := multiplicity 2 k
    let b := Nat.log 2 k
    have ha_dvd : 2 ^ a ∣ k := pow_multiplicity_dvd 2 k
    have ha_odd : (k / 2 ^ a) % 2 = 1 := by
      have hndvd : ¬ 2 ^ (a + 1) ∣ k := by
        rw [multiplicity_dvd_iff_le hk_ne]; omega
      have h1 : ¬ 2 ∣ (k / 2 ^ a) := by
        intro hd
        apply hndvd
        rcases ha_dvd with ⟨c, hc⟩
        rw [hc, Nat.mul_div_cancel_left c (by positivity)] at hd
        rcases hd with ⟨d, rfl⟩
        exact ⟨d, by rw [hc, pow_succ]; ring⟩
      omega
    have ha_le_b : a ≤ b := by
      have hle : 2 ^ a ≤ k := Nat.le_of_dvd (by omega) ha_dvd
      exact Nat.le_log_of_pow_le (by omega) hle
    have hab : a < b := by
      by_contra hge
      have heq : a = b := by omega
      have hlt_pow : k < 2 ^ (a + 1) := by
        rw [heq]; exact Nat.lt_pow_succ_log_self (by omega) k
      rcases ha_dvd with ⟨c, hc⟩
      have hc1 : c = 1 := by
        have : 2 ^ a * c < 2 ^ a * 2 := by rw [← hc, ← pow_succ]; exact hlt_pow
        have hc_lt : c < 2 := Nat.lt_of_mul_lt_mul_left this
        have hc_pos : 0 < c := by
          rcases Nat.eq_zero_or_pos c with rfl | hpos
          · simp at hc; omega
          · exact hpos
        omega
      have hk_pow : k = 2 ^ a := by rw [hc, hc1, mul_one]
      have : p * q = 2 ^ a + 1 := by omega
      exact hnotpow a this
    let S : Finset ℕ := {1, 2, a + 3, b + 3}
    have hcard : S.card = 4 := by
      have h1 : (1 : ℕ) ∉ ({2, a + 3, b + 3} : Finset ℕ) := by simp
      have h2 : (2 : ℕ) ∉ ({a + 3, b + 3} : Finset ℕ) := by simp
      have h3 : (a + 3 : ℕ) ∉ ({b + 3} : Finset ℕ) := by simp; omega
      simp only [S, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_singleton]
    have hres := pow_dvd_centralBinom_of_carries (n := 4 * p * q - 1) Nat.prime_two S
      (by intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi; omega)
      (by
        intro i hi
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
        rw [hn_eq]
        rcases hi with rfl | rfl | rfl | rfl
        · omega
        · omega
        · -- i = a + 3
          have hpow : 2 ^ (a + 3) = 4 * 2 ^ (a + 1) := by rw [show a + 3 = (a + 1) + 2 by omega, pow_add]; ring
          have hdiv1 : (4 * k + 3) / 2 ^ (a + 3) = k / 2 ^ (a + 1) := by
            rw [hpow, ← Nat.div_div_eq_div_mul]
            have : (4 * k + 3) / 4 = k := by omega
            rw [this]
          have hdiv2 : (2 * (4 * k + 3)) / 2 ^ (a + 3) = (2 * k + 1) / 2 ^ (a + 1) := by
            rw [hpow, ← Nat.div_div_eq_div_mul]
            have : (2 * (4 * k + 3)) / 4 = 2 * k + 1 := by omega
            rw [this]
          rw [hdiv1, hdiv2]
          have hmod : k % 2 ^ (a + 1) ≥ 2 ^ a := by
            have hdiv_step : k / 2 ^ a = 2 * (k / 2 ^ (a + 1)) + (k / 2 ^ a) % 2 := by
              rw [pow_succ, ← Nat.div_div_eq_div_mul]
              exact (Nat.div_add_mod (k / 2 ^ a) 2).symm
            have hdm := Nat.div_add_mod k (2 ^ (a + 1))
            have hdm2 : 2 ^ a * (k / 2 ^ a) ≤ k := Nat.mul_div_le k (2 ^ a)
            rw [ha_odd] at hdiv_step
            have h2a : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
            have hstep_eq : 2 ^ (a + 1) * (k / 2 ^ (a + 1)) + 2 ^ a = 2 ^ a * (k / 2 ^ a) := by rw [hdiv_step, h2a]; ring
            omega
          have hdm := Nat.div_add_mod k (2 ^ (a + 1))
          rw [Nat.le_div_iff_mul_le (by positivity)]
          have h2a : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
          nlinarith only [hmod, hdm, h2a]
        · -- i = b + 3
          have hpow : 2 ^ (b + 3) = 4 * 2 ^ (b + 1) := by rw [show b + 3 = (b + 1) + 2 by omega, pow_add]; ring
          have hdiv1 : (4 * k + 3) / 2 ^ (b + 3) = k / 2 ^ (b + 1) := by
            rw [hpow, ← Nat.div_div_eq_div_mul]
            have : (4 * k + 3) / 4 = k := by omega
            rw [this]
          have hdiv2 : (2 * (4 * k + 3)) / 2 ^ (b + 3) = (2 * k + 1) / 2 ^ (b + 1) := by
            rw [hpow, ← Nat.div_div_eq_div_mul]
            have : (2 * (4 * k + 3)) / 4 = 2 * k + 1 := by omega
            rw [this]
          rw [hdiv1, hdiv2]
          have hk_lt : k < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) k
          have hk_ge2 : 2 ^ b ≤ k := Nat.pow_log_le_self 2 hk_ne
          have hq0 : k / 2 ^ (b + 1) = 0 := Nat.div_eq_of_lt hk_lt
          have hq1 : 1 ≤ (2 * k + 1) / 2 ^ (b + 1) := by
            rw [Nat.le_div_iff_mul_le (by positivity)]
            have : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
            omega
          omega)
    rwa [hcard] at hres
  · apply hcop_pq.mul_dvd_of_dvd_of_dvd
    · -- p^2 ∣ choose (2n) n
      have hcard : ({1, 2} : Finset ℕ).card = 2 := by decide
      have hres := pow_dvd_centralBinom_of_carries (n := 4 * p * q - 1) hp {1, 2}
        (by intro i hi; simp at hi; omega)
        (by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · simp only [pow_one]
            have hd1 : (4 * p * q - 1) / p = 4 * q - 1 := by
              apply nat_div_eq_of_bounds hp.pos
              · have : (4 * q - 1) * p + p = 4 * p * q := by
                  have : 1 ≤ 4 * q := by omega
                  zify [this]; ring
                omega
              · have : (4 * q - 1 + 1) * p = 4 * p * q := by
                  have : 1 ≤ 4 * q := by omega
                  zify [this]; ring
                omega
            have hd2 : (2 * (4 * p * q - 1)) / p = 8 * q - 1 := by
              apply nat_div_eq_of_bounds hp.pos
              · have : (8 * q - 1) * p + p = 2 * (4 * p * q) := by
                  have : 1 ≤ 8 * q := by omega
                  zify [this]; ring
                omega
              · have : (8 * q - 1 + 1) * p = 2 * (4 * p * q) := by
                  have : 1 ≤ 8 * q := by omega
                  zify [this]; ring
                omega
            omega
          · have hd1 : (4 * p * q - 1) / p ^ 2 = 5 := by
              apply nat_div_eq_of_bounds (pow_pos hp.pos 2) <;> nlinarith only [hp11, h1, h2, hsub]
            have hd2 : 11 ≤ (2 * (4 * p * q - 1)) / p ^ 2 := by
              rw [Nat.le_div_iff_mul_le (pow_pos hp.pos 2)]
              have h2sub : 2 * (4 * p * q - 1) + 2 = 8 * p * q := by zify [hpq_pos]; ring
              nlinarith only [hp11, h1, h2sub]
            omega)
      rwa [hcard] at hres
    · -- q^2 ∣ choose (2n) n
      have hcard : ({1, 2} : Finset ℕ).card = 2 := by decide
      have hres := pow_dvd_centralBinom_of_carries (n := 4 * p * q - 1) hq {1, 2}
        (by intro i hi; simp at hi; omega)
        (by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · simp only [pow_one]
            have hd1 : (4 * p * q - 1) / q = 4 * p - 1 := by
              apply nat_div_eq_of_bounds hq.pos
              · have : (4 * p - 1) * q + q = 4 * p * q := by
                  have : 1 ≤ 4 * p := by omega
                  zify [this]; ring
                omega
              · have : (4 * p - 1 + 1) * q = 4 * p * q := by
                  have : 1 ≤ 4 * p := by omega
                  zify [this]; ring
                omega
            have hd2 : (2 * (4 * p * q - 1)) / q = 8 * p - 1 := by
              apply nat_div_eq_of_bounds hq.pos
              · have : (8 * p - 1) * q + q = 2 * (4 * p * q) := by
                  have : 1 ≤ 8 * p := by omega
                  zify [this]; ring
                omega
              · have : (8 * p - 1 + 1) * q = 2 * (4 * p * q) := by
                  have : 1 ≤ 8 * p := by omega
                  zify [this]; ring
                omega
            omega
          · have hd1 : (4 * p * q - 1) / q ^ 2 = 2 := by
              apply nat_div_eq_of_bounds (pow_pos hq.pos 2) <;> nlinarith only [hp11, hq11, h1, h2, hsub]
            have hd2 : 5 ≤ (2 * (4 * p * q - 1)) / q ^ 2 := by
              rw [Nat.le_div_iff_mul_le (pow_pos hq.pos 2)]
              have h2sub : 2 * (4 * p * q - 1) + 2 = 8 * p * q := by zify [hpq_pos]; ring
              nlinarith only [hp11, hq11, h2, h2sub]
            omega)
      rwa [hcard] at hres

private lemma exists_prev_prime {q p0 : ℕ} (hp0 : p0.Prime) (hlt : p0 < q) :
    ∃ p : ℕ, p.Prime ∧ p0 ≤ p ∧ p < q ∧ ∀ r : ℕ, r.Prime → p < r → q ≤ r := by
  classical
  let S := (Finset.range q).filter Nat.Prime
  have hne : S.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp0⟩⟩
  let p := S.max' hne
  have hp_mem : p ∈ S := Finset.max'_mem S hne
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
  have hp_lt : p < q := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
  have hp0_le : p0 ≤ p := Finset.le_max' S p0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp0⟩)
  refine ⟨p, hp_prime, hp0_le, hp_lt, ?_⟩
  intro r hr hpr
  by_contra hlt_rq
  have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr⟩
  have : r ≤ p := Finset.le_max' S r hr_mem
  omega

private lemma bertrand_strict {p q : ℕ} (hp3 : 3 ≤ p)
    (hnext : ∀ r : ℕ, r.Prime → p < r → q ≤ r) : q < 2 * p := by
  obtain ⟨r, hr, hpr, hr2p⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
  have hqr : q ≤ r := hnext r hr hpr
  have hne : r ≠ 2 * p := by
    intro heq
    have h2 : 2 ∣ r := ⟨p, heq⟩
    rcases hr.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  omega

private lemma exists_prime_ratio_11_8 (p0 : ℕ) (hp0 : p0.Prime) (h11 : 11 ≤ p0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p0 ≤ p ∧ 11 * p < 8 * q ∧ q < 2 * p := by
  classical
  have hex : ∃ q : ℕ, q.Prime ∧ 11 * p0 < 8 * q := by
    obtain ⟨q, hq_ge, hq_p⟩ := Nat.exists_infinite_primes (2 * p0)
    exact ⟨q, hq_p, by omega⟩
  let q := Nat.find hex
  have hq_spec : q.Prime ∧ 11 * p0 < 8 * q := Nat.find_spec hex
  have hq_min : ∀ r : ℕ, r < q → ¬(r.Prime ∧ 11 * p0 < 8 * r) := fun r hr => Nat.find_min hex hr
  have hp0_lt_q : p0 < q := by omega
  obtain ⟨p, hp_prime, hp0_le, hp_lt, hnext⟩ := exists_prev_prime hp0 hp0_lt_q
  have hq_lt_2p : q < 2 * p := bertrand_strict (by omega) hnext
  have hp_le : 8 * p ≤ 11 * p0 := by
    by_contra hgt
    exact hq_min p hp_lt ⟨hp_prime, by omega⟩
  by_cases hcase : q < 2 * p0
  · exact ⟨p0, q, hp0, hq_spec.1, le_rfl, hq_spec.2, hcase⟩
  · refine ⟨p, q, hp_prime, hq_spec.1, hp0_le, ?_, hq_lt_2p⟩
    omega

private lemma four_pow_mod_three (m : ℕ) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pow_two_plus_one_even_exp {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp11 : 11 ≤ p) (hq11 : 11 ≤ q) (heq : p * q = 2 ^ k + 1) :
    ∃ m : ℕ, k = 2 * m := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m, by omega⟩
  · exfalso
    have h3dvd : 3 ∣ 2 ^ (2 * m + 1) + 1 := by
      have hmod : (2 ^ (2 * m + 1) + 1) % 3 = 0 := by
        have h4 := four_pow_mod_three m
        rw [pow_succ, pow_mul]
        have : (2 ^ 2) ^ m = 4 ^ m := rfl
        rw [this]
        omega
      exact Nat.dvd_of_mod_eq_zero hmod
    rw [← hm, ← heq] at h3dvd
    rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h3dvd with h3p | h3q
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p; omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q; omega

private lemma not_pow_two_plus_one_between {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp11 : 11 ≤ p) (hq11 : 11 ≤ q)
    (hlo : 2 ^ (2 * m) + 1 < p * q) (hhi : p * q < 2 ^ (2 * (m + 1)) + 1) :
    ∀ k : ℕ, p * q ≠ 2 ^ k + 1 := by
  intro k heq
  obtain ⟨j, rfl⟩ := pow_two_plus_one_even_exp hp hq hp11 hq11 heq
  have hlt1 : 2 ^ (2 * m) < 2 ^ (2 * j) := by omega
  have hlt2 : 2 ^ (2 * j) < 2 ^ (2 * (m + 1)) := by omega
  have hm1 : 2 * m < 2 * j := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt1
  have hm2 : 2 * j < 2 * (m + 1) := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt2
  omega

theorem erdos_727.variants.k_1 :
    letI k := 1
    Set.Infinite {n : ℕ | (n + k)! ^ 2 ∣ (2 * n)!} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p0, hp0_ge, hp0_prime⟩ := Nat.exists_infinite_primes (max N 11 + 1)
  have hp0_11 : 11 ≤ p0 := by omega
  have hp0_gt : N < p0 := by omega
  obtain ⟨p1, q1, hp1, hq1, hp0_le, h11_1, h2_1⟩ := exists_prime_ratio_11_8 p0 hp0_prime hp0_11
  have hp1_11 : 11 ≤ p1 := by omega
  have hq1_11 : 11 ≤ q1 := by omega
  by_cases h32_1 : 3 * p1 < 2 * q1
  · refine ⟨p1 * q1 - 1, pq_works hp1 hq1 (by omega) h32_1 h2_1, ?_⟩
    have : N + 1 < p1 * q1 := by nlinarith only [hp0_gt, hp0_le, hq1_11]
    omega
  · have h2q1_lt : 2 * q1 < 3 * p1 := by
      have hne : 2 * q1 ≠ 3 * p1 := by
        intro heq
        have h2p : 2 ∣ 3 * p1 := ⟨q1, heq.symm⟩
        have h2p1 : 2 ∣ p1 := (Nat.Prime.dvd_mul Nat.prime_two |>.mp h2p).resolve_left (by decide)
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp1).mp h2p1; omega
      omega
    by_cases hpow1 : ∀ k : ℕ, p1 * q1 ≠ 2 ^ k + 1
    · refine ⟨4 * p1 * q1 - 1, four_pq_works hp1 hq1 hp1_11 h11_1 h2q1_lt hpow1, ?_⟩
      have : N + 1 < 4 * p1 * q1 := by nlinarith only [hp0_gt, hp0_le, hq1_11]
      omega
    · push Not at hpow1
      obtain ⟨k0, hk0⟩ := hpow1
      obtain ⟨m, rfl⟩ := pow_two_plus_one_even_exp hp1 hq1 hp1_11 hq1_11 hk0
      have he_pos : 120 ≤ 2 ^ (2 * m) := by nlinarith only [hk0, hp1_11, hq1_11]
      have hp1_lt_2m : p1 < 2 ^ m := by
        have hsq : p1 * p1 < p1 * q1 := Nat.mul_lt_mul_of_pos_left (by omega) hp1.pos
        have h2m_sq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
        rw [hk0, h2m_sq] at hsq
        have hle : p1 ≤ 2 ^ m := by
          by_contra hgt
          have := Nat.mul_lt_mul'' (by omega : 2 ^ m < p1) (by omega : 2 ^ m < p1)
          omega
        have hne : p1 ≠ 2 ^ m := by
          intro heq
          have h2dvd : 2 ∣ p1 := by
            rw [heq]; exact dvd_pow_self 2 (by
              rcases eq_or_ne m 0 with rfl | hm0
              · simp at heq; omega
              · exact hm0)
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp1).mp h2dvd; omega
        omega
      have hex_r : ∃ r : ℕ, r.Prime ∧ 3 * p1 < 2 * r := by
        obtain ⟨r, hr_ge, hr_p⟩ := Nat.exists_infinite_primes (2 * p1)
        exact ⟨r, hr_p, by omega⟩
      let r := Nat.find hex_r
      have hr_spec : r.Prime ∧ 3 * p1 < 2 * r := Nat.find_spec hex_r
      have hr_min : ∀ x : ℕ, x < r → ¬(x.Prime ∧ 3 * p1 < 2 * x) := fun x hx => Nat.find_min hex_r hx
      have hq1_lt_r : q1 < r := by omega
      obtain ⟨s, hs_prime, hq1_le_s, hs_lt_r, hnext_r⟩ := exists_prev_prime hq1 hq1_lt_r
      have hr_lt_2s : r < 2 * s := bertrand_strict (by omega) hnext_r
      have hs_11 : 11 ≤ s := by omega
      have hr_11 : 11 ≤ r := by omega
      have h2s_lt : 2 * s < 3 * p1 := by
        have hle : 2 * s ≤ 3 * p1 := by
          by_contra hgt; exact hr_min s hs_lt_r ⟨hs_prime, by omega⟩
        have hne : 2 * s ≠ 3 * p1 := by
          intro heq
          have h2p : 2 ∣ 3 * p1 := ⟨s, heq.symm⟩
          have h2p1 : 2 ∣ p1 := (Nat.Prime.dvd_mul Nat.prime_two |>.mp h2p).resolve_left (by decide)
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp1).mp h2p1; omega
        omega
      by_cases hr_lt_2p1 : r < 2 * p1
      · refine ⟨p1 * r - 1, pq_works hp1 hr_spec.1 (by omega) hr_spec.2 hr_lt_2p1, ?_⟩
        have : N + 1 < p1 * r := by nlinarith only [hp0_gt, hp0_le, hr_11]
        omega
      · by_cases h3s_lt_2r : 3 * s < 2 * r
        · refine ⟨s * r - 1, pq_works hs_prime hr_spec.1 (by omega) h3s_lt_2r hr_lt_2s, ?_⟩
          have : N + 1 < s * r := by nlinarith only [hp0_gt, hp0_le, h11_1, hq1_le_s, hr_11]
          omega
        · have h2r_lt_3s : 2 * r < 3 * s := by
            have hne : 2 * r ≠ 3 * s := by
              intro heq
              have h2s_d : 2 ∣ 3 * s := ⟨r, heq.symm⟩
              have h2s' : 2 ∣ s := (Nat.Prime.dvd_mul Nat.prime_two |>.mp h2s_d).resolve_left (by decide)
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs_prime).mp h2s'; omega
            omega
          by_cases hq1_lt_s : q1 < s
          · have hnotpow_ps : ∀ k : ℕ, p1 * s ≠ 2 ^ k + 1 := by
              apply not_pow_two_plus_one_between hp1 hs_prime hp1_11 hs_11
              · rw [← hk0]; exact Nat.mul_lt_mul_of_pos_left hq1_lt_s hp1.pos
              · have h2m_sq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
                have h2m1 : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
                  rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
                have hp1_sq : p1 * p1 < 2 ^ m * 2 ^ m := Nat.mul_lt_mul'' hp1_lt_2m hp1_lt_2m
                have hps_2 : 2 * (p1 * s) < 3 * (p1 * p1) := by nlinarith only [h2s_lt, hp1_11]
                linarith only [hp1_sq, hps_2, h2m_sq, h2m1, he_pos]
            refine ⟨4 * p1 * s - 1, four_pq_works hp1 hs_prime hp1_11 (by omega) h2s_lt hnotpow_ps, ?_⟩
            have : N + 1 < 4 * p1 * s := by nlinarith only [hp0_gt, hp0_le, hs_11]
            omega
          · have hs_eq : s = q1 := by omega
            subst s
            by_cases h11q1_lt_8r : 11 * q1 < 8 * r
            · have hnotpow_qr : ∀ k : ℕ, q1 * r ≠ 2 ^ k + 1 := by
                apply not_pow_two_plus_one_between hq1 hr_spec.1 hq1_11 hr_11
                · rw [← hk0]; nlinarith only [h11_1, hq1_lt_r, hp1_11, hq1_11]
                · have h2m1 : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
                    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
                  have hq1_sq : 2 * (q1 * q1) < 3 * (p1 * q1) := by nlinarith only [h2q1_lt, hq1_11]
                  have hqr_2 : 2 * (q1 * r) < 3 * (q1 * q1) := by nlinarith only [h2r_lt_3s, hq1_11]
                  linarith only [hk0, hq1_sq, hqr_2, h2m1, he_pos]
              refine ⟨4 * q1 * r - 1, four_pq_works hq1 hr_spec.1 hq1_11 h11q1_lt_8r h2r_lt_3s hnotpow_qr, ?_⟩
              have : N + 1 < 4 * q1 * r := by nlinarith only [hp0_gt, hp0_le, h11_1, hr_11]
              omega
            · have hex_t : ∃ t : ℕ, t.Prime ∧ 3 * q1 < 2 * t := by
                obtain ⟨t, ht_ge, ht_p⟩ := Nat.exists_infinite_primes (2 * q1)
                exact ⟨t, ht_p, by omega⟩
              let t := Nat.find hex_t
              have ht_spec : t.Prime ∧ 3 * q1 < 2 * t := Nat.find_spec hex_t
              have ht_min : ∀ x : ℕ, x < t → ¬(x.Prime ∧ 3 * q1 < 2 * x) := fun x hx => Nat.find_min hex_t hx
              have hr_lt_t : r < t := by omega
              obtain ⟨u, hu_prime, hr_le_u, hu_lt_t, hnext_t⟩ := exists_prev_prime hr_spec.1 hr_lt_t
              have ht_lt_2u : t < 2 * u := bertrand_strict (by omega) hnext_t
              have hu_11 : 11 ≤ u := by omega
              have ht_11 : 11 ≤ t := by omega
              have h2u_lt : 2 * u < 3 * q1 := by
                have hle : 2 * u ≤ 3 * q1 := by
                  by_contra hgt; exact ht_min u hu_lt_t ⟨hu_prime, by omega⟩
                have hne : 2 * u ≠ 3 * q1 := by
                  intro heq
                  have h2q : 2 ∣ 3 * q1 := ⟨u, heq.symm⟩
                  have h2q' : 2 ∣ q1 := (Nat.Prime.dvd_mul Nat.prime_two |>.mp h2q).resolve_left (by decide)
                  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq1).mp h2q'; omega
                omega
              by_cases ht_lt_2q1 : t < 2 * q1
              · refine ⟨q1 * t - 1, pq_works hq1 ht_spec.1 (by omega) ht_spec.2 ht_lt_2q1, ?_⟩
                have : N + 1 < q1 * t := by nlinarith only [hp0_gt, hp0_le, h11_1, ht_11]
                omega
              · by_cases h3u_lt_2t : 3 * u < 2 * t
                · refine ⟨u * t - 1, pq_works hu_prime ht_spec.1 (by omega) h3u_lt_2t ht_lt_2u, ?_⟩
                  have : N + 1 < u * t := by nlinarith only [hp0_gt, hp0_le, h11_1, hq1_lt_r, hr_le_u, ht_11]
                  omega
                · have h2t_lt_3u : 2 * t < 3 * u := by
                    have hne : 2 * t ≠ 3 * u := by
                      intro heq
                      have h2u_d : 2 ∣ 3 * u := ⟨t, heq.symm⟩
                      have h2u' : 2 ∣ u := (Nat.Prime.dvd_mul Nat.prime_two |>.mp h2u_d).resolve_left (by decide)
                      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hu_prime).mp h2u'; omega
                    omega
                  by_cases h11q1_lt_8u : 11 * q1 < 8 * u
                  · have hnotpow_qu : ∀ k : ℕ, q1 * u ≠ 2 ^ k + 1 := by
                      apply not_pow_two_plus_one_between hq1 hu_prime hq1_11 hu_11
                      · rw [← hk0]; nlinarith only [h11_1, hq1_lt_r, hr_le_u, hp1_11, hq1_11]
                      · have h2m1 : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
                          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
                        have hq1_sq : 2 * (q1 * q1) < 3 * (p1 * q1) := by nlinarith only [h2q1_lt, hq1_11]
                        have hqu_2 : 2 * (q1 * u) < 3 * (q1 * q1) := by nlinarith only [h2u_lt, hq1_11]
                        linarith only [hk0, hq1_sq, hqu_2, h2m1, he_pos]
                    refine ⟨4 * q1 * u - 1, four_pq_works hq1 hu_prime hq1_11 h11q1_lt_8u h2u_lt hnotpow_qu, ?_⟩
                    have : N + 1 < 4 * q1 * u := by nlinarith only [hp0_gt, hp0_le, h11_1, hu_11]
                    omega
                  · have h11u_lt_8t : 11 * u < 8 * t := by omega
                    have hnotpow_ut : ∀ k : ℕ, u * t ≠ 2 ^ k + 1 := by
                      apply not_pow_two_plus_one_between hu_prime ht_spec.1 hu_11 ht_11 (m := m + 1)
                      · have h2m1 : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
                          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
                        have hr_ge : 2 * p1 ≤ r := by omega
                        have ht_ge : 2 * q1 ≤ t := by omega
                        nlinarith only [hk0, hr_ge, hr_le_u, ht_ge, h2m1]
                      · have h2m2 : 2 ^ (2 * (m + 1 + 1)) = 16 * 2 ^ (2 * m) := by
                          rw [show 2 * (m + 1 + 1) = 2 * m + 4 by omega, pow_add]; ring
                        have hu_le : 8 * u ≤ 11 * q1 := by omega
                        have hq1_sq : 2 * (q1 * q1) < 3 * (p1 * q1) := by nlinarith only [h2q1_lt, hq1_11]
                        have hu_sq : 64 * (u * u) ≤ 121 * (q1 * q1) := by nlinarith only [hu_le]
                        have hut_2 : 2 * (u * t) < 3 * (u * u) := by nlinarith only [h2t_lt_3u, hu_11]
                        linarith only [hk0, hq1_sq, hu_sq, hut_2, h2m2, he_pos]
                    refine ⟨4 * u * t - 1, four_pq_works hu_prime ht_spec.1 hu_11 h11u_lt_8t h2t_lt_3u hnotpow_ut, ?_⟩
                    have : N + 1 < 4 * u * t := by nlinarith only [hp0_gt, hp0_le, h11_1, hq1_lt_r, hr_le_u, ht_11]
                    omega

end Erdos727
