import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Nat ArithmeticFunction Chebyshev

namespace Erdos727

/-! ### Part 1: Balakram's criterion for `((n+1)!)^2 ∣ (2n)!` -/

private lemma two_mul_div_le_div_two_mul (n d : ℕ) : 2 * (n / d) ≤ (2 * n) / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)]
    have h := Nat.div_mul_le_self n d
    calc
      2 * (n / d) * d = 2 * ((n / d) * d) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 h

private lemma multiplicity_centralBinom_ge_two_of_two_steps {n r : ℕ} (hr : r.Prime)
    (h1 : 2 * (n / r) + 1 ≤ (2 * n) / r)
    (h2 : 2 * (n / r ^ 2) + 1 ≤ (2 * n) / r ^ 2) :
    r ^ 2 ∣ Nat.choose (2 * n) n := by
  have : Fact r.Prime := ⟨hr⟩
  let b : ℕ := max 3 (Nat.log r (2 * n) + 1)
  have hb_2n : Nat.log r (2 * n) < b := by omega
  have hb_n : Nat.log r n < b := by
    have hmono : Nat.log r n ≤ Nat.log r (2 * n) := Nat.log_mono_right (by omega)
    omega
  have hm_2n : multiplicity r ((2 * n)!) = ∑ i ∈ Finset.Ico 1 b, (2 * n) / r ^ i :=
    multiplicity_factorial hb_2n
  have hm_n : multiplicity r (n !) = ∑ i ∈ Finset.Ico 1 b, n / r ^ i :=
    multiplicity_factorial hb_n
  have hsum_ge : 2 * (∑ i ∈ Finset.Ico 1 b, n / r ^ i) + 2 ≤
      ∑ i ∈ Finset.Ico 1 b, (2 * n) / r ^ i := by
    have hsplit : ∀ s : Finset ℕ, ∑ i ∈ s, 2 * (n / r ^ i) = 2 * ∑ i ∈ s, n / r ^ i :=
      fun s => (Finset.mul_sum s _ 2).symm
    rw [← hsplit]
    have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 b := by simp [b]
    have h2_mem : (2 : ℕ) ∈ Finset.Ico 1 b := by simp [b]
    have hpair : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 b := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hrest : ∑ i ∈ Finset.Ico 1 b \ {1, 2}, 2 * (n / r ^ i) ≤
        ∑ i ∈ Finset.Ico 1 b \ {1, 2}, (2 * n) / r ^ i :=
      Finset.sum_le_sum fun i _ => two_mul_div_le_div_two_mul n (r ^ i)
    have hsub1 := Finset.sum_sdiff hpair (f := fun i => 2 * (n / r ^ i))
    have hsub2 := Finset.sum_sdiff hpair (f := fun i => (2 * n) / r ^ i)
    have hpair1 : ∑ i ∈ ({1, 2} : Finset ℕ), 2 * (n / r ^ i) =
        2 * (n / r) + 2 * (n / r ^ 2) := by
      simp [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hpair2 : ∑ i ∈ ({1, 2} : Finset ℕ), (2 * n) / r ^ i =
        (2 * n) / r + (2 * n) / r ^ 2 := by
      simp [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    omega
  have hfact_eq : Nat.choose (2 * n) n * (n ! * n !) = (2 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith
  have hne_choose : Nat.choose (2 * n) n ≠ 0 :=
    Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hne_fact : n ! ≠ 0 := Nat.factorial_ne_zero n
  have hfm_c : FiniteMultiplicity r (Nat.choose (2 * n) n) :=
    FiniteMultiplicity.of_prime_left hr.prime hne_choose
  have hfm_ff : FiniteMultiplicity r (n ! * n !) :=
    FiniteMultiplicity.of_prime_left hr.prime (mul_ne_zero hne_fact hne_fact)
  have hfm_2n : FiniteMultiplicity r (Nat.choose (2 * n) n * (n ! * n !)) :=
    FiniteMultiplicity.of_prime_left hr.prime (mul_ne_zero hne_choose (mul_ne_zero hne_fact hne_fact))
  have h1m : multiplicity r (Nat.choose (2 * n) n * (n ! * n !)) =
      multiplicity r (Nat.choose (2 * n) n) + multiplicity r (n ! * n !) :=
    multiplicity_mul hr.prime hfm_2n
  have h2m : multiplicity r (n ! * n !) = multiplicity r (n !) + multiplicity r (n !) :=
    multiplicity_mul hr.prime hfm_ff
  have hmul_mult : multiplicity r ((2 * n)!) =
      multiplicity r (Nat.choose (2 * n) n) + 2 * multiplicity r (n !) := by
    rw [← hfact_eq, h1m, h2m]
    omega
  have hle : 2 ≤ multiplicity r (Nat.choose (2 * n) n) := by omega
  exact hfm_c.pow_dvd_iff_le_multiplicity.mpr hle

private lemma balakram_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h1 : 3 * p < 2 * q) (h2 : q < 2 * p) :
    let n := p * q - 1
    (n + 1)! ^ 2 ∣ (2 * n)! := by
  intro n
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    by_contra hlt
    have : p = 2 := by omega
    omega
  have hp_pos : 0 < p := hp.pos
  have hq_pos : 0 < q := hq.pos
  have hlt_pq : p < q := by omega
  have hq3 : 3 ≤ q := by omega
  have hpq_pos : 1 ≤ p * q := by nlinarith
  have hn1 : n + 1 = p * q := by dsimp [n]; omega
  have hne_pq : p ≠ q := ne_of_lt hlt_pq
  have hcop : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((Nat.coprime_primes hp hq).mpr hne_pq).pow 2 2
  have hq_step1 : 2 * (n / q) + 1 ≤ (2 * n) / q := by
    have hnq : n / q = p - 1 := by
      apply Nat.div_eq_of_lt_le
      · have hsub : (p - 1) * q + q = p * q := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      · have hsub : (p - 1 + 1) * q = p * q := by
          rw [Nat.sub_add_cancel (by omega)]
        omega
    have h2nq : (2 * n) / q = 2 * p - 1 := by
      apply Nat.div_eq_of_lt_le
      · have hsub : (2 * p - 1) * q + q = 2 * (p * q) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega), mul_assoc]
        omega
      · have hsub : (2 * p - 1 + 1) * q = 2 * (p * q) := by
          rw [Nat.sub_add_cancel (by omega), mul_assoc]
        omega
    omega
  have hq_step2 : 2 * (n / q ^ 2) + 1 ≤ (2 * n) / q ^ 2 := by
    have hnq2 : n / q ^ 2 = 0 := by
      apply Nat.div_eq_of_lt
      dsimp [n]; nlinarith
    have h2nq2 : 1 ≤ (2 * n) / q ^ 2 := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      dsimp [n]; nlinarith
    omega
  have hp_step1 : 2 * (n / p) + 1 ≤ (2 * n) / p := by
    have hnp : n / p = q - 1 := by
      apply Nat.div_eq_of_lt_le
      · have hsub : (q - 1) * p + p = p * q := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega), mul_comm]
        omega
      · have hsub : (q - 1 + 1) * p = p * q := by
          rw [Nat.sub_add_cancel (by omega), mul_comm]
        omega
    have h2np : (2 * n) / p = 2 * q - 1 := by
      apply Nat.div_eq_of_lt_le
      · have hsub : (2 * q - 1) * p + p = 2 * (p * q) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          ring
        omega
      · have hsub : (2 * q - 1 + 1) * p = 2 * (p * q) := by
          rw [Nat.sub_add_cancel (by omega)]
          ring
        omega
    omega
  have hp_step2 : 2 * (n / p ^ 2) + 1 ≤ (2 * n) / p ^ 2 := by
    have hnp2 : n / p ^ 2 = 1 := by
      apply Nat.div_eq_of_lt_le
      · dsimp [n]; nlinarith
      · dsimp [n]; nlinarith
    have h2np2 : 3 ≤ (2 * n) / p ^ 2 := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      dsimp [n]; nlinarith
    omega
  have hdvd_p : p ^ 2 ∣ Nat.choose (2 * n) n :=
    multiplicity_centralBinom_ge_two_of_two_steps hp hp_step1 hp_step2
  have hdvd_q : q ^ 2 ∣ Nat.choose (2 * n) n :=
    multiplicity_centralBinom_ge_two_of_two_steps hq hq_step1 hq_step2
  have hdvd_pq : (p * q) ^ 2 ∣ Nat.choose (2 * n) n := by
    rw [mul_pow]
    exact hcop.mul_dvd_of_dvd_of_dvd hdvd_p hdvd_q
  have hfact_eq : Nat.choose (2 * n) n * (n ! ^ 2) = (2 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith
  have hlhs : (n + 1)! ^ 2 = (p * q) ^ 2 * n ! ^ 2 := by
    rw [Nat.factorial_succ, hn1, mul_pow]
  rw [hlhs, ← hfact_eq]
  exact mul_dvd_mul_right hdvd_pq (n ! ^ 2)

/-! ### Part 2: Elementary Chebyshev bounds for a prime in `(x, 4/3 * x]` -/

private lemma log_factorial_ge (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log m - m + 1 ≤ Real.log ((m ! : ℕ) : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hfact : Real.log ((((k + 1)! : ℕ) : ℝ)) =
        Real.log ((k ! : ℕ) : ℝ) + Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      ring
    rw [hfact]
    have hlog_step : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      rw [← Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)]
      have := mul_le_mul_of_nonneg_left hlog_step (le_of_lt hk_pos)
      have hcancel : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
      linarith
    push_cast at *
    linarith

private lemma log_factorial_le (m : ℕ) (hm : 1 ≤ m) :
    Real.log ((m ! : ℕ) : ℝ) ≤ ((m : ℝ) + 1) * Real.log m - m + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hfact : Real.log ((((k + 1)! : ℕ) : ℝ)) =
        Real.log ((k ! : ℕ) : ℝ) + Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      ring
    rw [hfact]
    have hlog_step : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ -(1 / ((k + 1 : ℕ) : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      have heq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    have hmul : 1 ≤ ((k + 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
      have hneg : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          -(Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
        rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)]; ring
      have hpos_step : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        linarith
      have := mul_le_mul_of_nonneg_left hpos_step (le_of_lt hk1_pos)
      have hcancel : ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) = 1 := by field_simp
      linarith
    push_cast at *
    linarith

private noncomputable def T (x : ℝ) : ℝ := Real.log ((⌊x⌋₊ ! : ℕ) : ℝ)

private lemma T_ge {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x + 1 ≤ T x := by
  unfold T
  set m := ⌊x⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : (0 : ℝ) < x := by linarith
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hbase := log_factorial_ge m hm1
  have hlog_ratio : (m : ℝ) * (Real.log x - Real.log (m : ℝ)) ≤ x - (m : ℝ) := by
    rw [← Real.log_div (ne_of_gt hx_pos) (ne_of_gt hm_pos)]
    have h := Real.log_le_sub_one_of_pos (div_pos hx_pos hm_pos)
    have := mul_le_mul_of_nonneg_left h (le_of_lt hm_pos)
    have hcancel : (m : ℝ) * (x / (m : ℝ) - 1) = x - (m : ℝ) := by field_simp
    linarith
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hdiff : (x - (m : ℝ)) * Real.log x ≤ Real.log x := by nlinarith
  nlinarith

private lemma T_le {x : ℝ} (hx : 1 ≤ x) :
    T x ≤ x * Real.log x - x + Real.log x + 2 := by
  unfold T
  set m := ⌊x⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hbase := log_factorial_le m hm1
  have hlog_le : Real.log (m : ℝ) ≤ Real.log x := Real.log_le_log hm_pos hm_le
  have hlog_m_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  have hmul : ((m : ℝ) + 1) * Real.log (m : ℝ) ≤ (x + 1) * Real.log x := by nlinarith
  linarith

private lemma log_factorial_eq_sum_vonMangoldt (m : ℕ) :
    Real.log ((m ! : ℕ) : ℝ) = ∑ d ∈ Finset.Ioc 0 m, Λ d * ((m / d : ℕ) : ℝ) := by
  have hprod : Real.log ((m ! : ℕ) : ℝ) = ∑ j ∈ Finset.Ioc 0 m, Real.log (j : ℝ) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le k), ← ih, Nat.factorial_succ,
        Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]
  rw [hprod]
  have hstep1 : ∑ j ∈ Finset.Ioc 0 m, Real.log (j : ℝ) =
      ∑ j ∈ Finset.Ioc 0 m, ∑ d ∈ j.divisors, Λ d := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact ArithmeticFunction.vonMangoldt_sum.symm
  rw [hstep1]
  have hstep2 : ∑ j ∈ Finset.Ioc 0 m, ∑ d ∈ j.divisors, Λ d =
      ∑ j ∈ Finset.Ioc 0 m, ∑ d ∈ Finset.Ioc 0 m, if d ∣ j then Λ d else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ioc] at hj
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hdj, hj0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdj hj.1, le_trans (Nat.le_of_dvd hj.1 hdj) hj.2⟩, hdj⟩
    · rintro ⟨_, hdj⟩
      exact ⟨hdj, by omega⟩
  rw [hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Ioc] at hd
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : (Finset.filter (fun j => d ∣ j) (Finset.Ioc 0 m)).card = m / d := by
    have hbij : Finset.filter (fun j => d ∣ j) (Finset.Ioc 0 m) =
        (Finset.Ioc 0 (m / d)).image (fun k => d * k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hj0, hjm⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hd.1).mpr (by linarith)
      · rintro ⟨k, ⟨hk0, hkm⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd.1 hk0, ?_⟩, ⟨k, rfl⟩⟩
        have := (Nat.le_div_iff_mul_le hd.1).mp hkm
        linarith
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hd.1 hab)]
    simp
  exact_mod_cast hcard

private noncomputable def S30 (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 30)

private def f30 (k : ℕ) : ℤ :=
  (k : ℤ) - (k / 2 : ℕ) - (k / 3 : ℕ) - (k / 5 : ℕ) + (k / 30 : ℕ)

private lemma f30_bounds (k : ℕ) : 0 ≤ f30 k ∧ f30 k ≤ 1 := by
  unfold f30; omega

private lemma f30_eq_one {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k < 6) : f30 k = 1 := by
  unfold f30; omega

private lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) {c : ℕ} (hc : 0 < c) :
    ⌊x / (c : ℝ)⌋₊ = ⌊x⌋₊ / c := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  rw [Nat.floor_eq_iff (div_nonneg hx (le_of_lt hcR))]
  constructor
  · rw [le_div_iff₀ hcR]
    have h1 : ((⌊x⌋₊ / c : ℕ) : ℝ) * (c : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ c
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    linarith
  · rw [div_lt_iff₀ hcR]
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / c + 1) * c := by
      have hd := Nat.div_add_mod ⌊x⌋₊ c
      have hm := Nat.mod_lt ⌊x⌋₊ hc
      nlinarith
    have h2R : (⌊x⌋₊ : ℝ) + 1 ≤ (((⌊x⌋₊ / c : ℕ) : ℝ) + 1) * (c : ℝ) := by
      exact_mod_cast h2
    linarith

private lemma S30_eq_sum (x : ℝ) (hx : 0 ≤ x) :
    S30 x = ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, Λ d * ((f30 (⌊x⌋₊ / d) : ℤ) : ℝ) := by
  unfold S30 T
  set m := ⌊x⌋₊
  have hdiv : ∀ c : ℕ, 0 < c → ⌊x / (c : ℝ)⌋₊ = m / c := fun c hc => by
    simpa [m] using floor_div_nat hx hc
  have h2 : ⌊x / (2 : ℝ)⌋₊ = m / 2 := by simpa using hdiv 2 (by norm_num)
  have h3 : ⌊x / (3 : ℝ)⌋₊ = m / 3 := by simpa using hdiv 3 (by norm_num)
  have h5 : ⌊x / (5 : ℝ)⌋₊ = m / 5 := by simpa using hdiv 5 (by norm_num)
  have h30 : ⌊x / (30 : ℝ)⌋₊ = m / 30 := by simpa using hdiv 30 (by norm_num)
  rw [h2, h3, h5, h30]
  rw [log_factorial_eq_sum_vonMangoldt m, log_factorial_eq_sum_vonMangoldt (m / 2),
    log_factorial_eq_sum_vonMangoldt (m / 3), log_factorial_eq_sum_vonMangoldt (m / 5),
    log_factorial_eq_sum_vonMangoldt (m / 30)]
  have hext : ∀ c : ℕ, 0 < c →
      ∑ d ∈ Finset.Ioc 0 (m / c), Λ d * (((m / c) / d : ℕ) : ℝ) =
      ∑ d ∈ Finset.Ioc 0 m, Λ d * (((m / d) / c : ℕ) : ℝ) := by
    intro c hc
    have hsub : Finset.Ioc 0 (m / c) ⊆ Finset.Ioc 0 m := Finset.Ioc_subset_Ioc_right (Nat.div_le_self m c)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm c d]
    · intro d hd hnot
      rw [Finset.mem_Ioc] at hd hnot
      have hgt : m / c < d := by omega
      have hzero : (m / d) / c = 0 := by
        rw [Nat.div_div_eq_div_mul, mul_comm d c, ← Nat.div_div_eq_div_mul]
        exact Nat.div_eq_of_lt hgt
      simp [hzero]
  rw [hext 2 (by norm_num), hext 3 (by norm_num), hext 5 (by norm_num), hext 30 (by norm_num)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold f30
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

private lemma S30_le_psi {x : ℝ} (hx : 0 ≤ x) : S30 x ≤ ψ x := by
  rw [S30_eq_sum x hx, Chebyshev.psi]
  refine Finset.sum_le_sum fun d _ => ?_
  have hnn : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  have hle : ((f30 (⌊x⌋₊ / d) : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (f30_bounds _).2
  nlinarith

private lemma psi_sub_psi_div_six_le_S30 {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 6) ≤ S30 x := by
  rw [S30_eq_sum x hx, Chebyshev.psi, Chebyshev.psi]
  set m := ⌊x⌋₊
  have h6 : ⌊x / (6 : ℝ)⌋₊ = m / 6 := by
    simpa [m] using floor_div_nat hx (by norm_num : 0 < 6)
  rw [h6]
  have hsub : Finset.Ioc 0 (m / 6) ⊆ Finset.Ioc 0 m :=
    Finset.Ioc_subset_Ioc_right (Nat.div_le_self m 6)
  have hdiff : (∑ d ∈ Finset.Ioc 0 m, Λ d) - (∑ d ∈ Finset.Ioc 0 (m / 6), Λ d) =
      ∑ d ∈ Finset.Ioc 0 m \ Finset.Ioc 0 (m / 6), Λ d := by
    linarith [Finset.sum_sdiff hsub (f := fun d => Λ d)]
  rw [hdiff]
  calc
    ∑ d ∈ Finset.Ioc 0 m \ Finset.Ioc 0 (m / 6), Λ d
      = ∑ d ∈ Finset.Ioc 0 m \ Finset.Ioc 0 (m / 6), Λ d * ((f30 (m / d) : ℤ) : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_Ioc] at hd
          have hd_pos : 0 < d := hd.1.1
          have hdm : d ≤ m := hd.1.2
          have hd_gt : m / 6 < d := by omega
          have hk1 : 1 ≤ m / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
          have hk6 : m / d < 6 := by
            rw [Nat.div_lt_iff_lt_mul hd_pos]
            have := Nat.div_add_mod m 6
            have := Nat.mod_lt m (by norm_num : 0 < 6)
            omega
          rw [f30_eq_one hk1 hk6]
          simp
    _ ≤ ∑ d ∈ Finset.Ioc 0 m, Λ d * ((f30 (m / d) : ℤ) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun d _ _ => ?_
          have hnn : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
          have hfnn : (0 : ℝ) ≤ ((f30 (m / d) : ℤ) : ℝ) := by exact_mod_cast (f30_bounds _).1
          exact mul_nonneg hnn hfnn

private noncomputable def A30 : ℝ :=
  (1 / 2 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + (1 / 5 : ℝ) * Real.log 5 -
    (1 / 30 : ℝ) * Real.log 30

private lemma half_le_A30 : (1 / 2 : ℝ) ≤ A30 := by
  have h30 : 30 * A30 = Real.log ((2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5) := by
    unfold A30
    have hl30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
      have h : (30 : ℝ) = 2 * 3 * 5 := by norm_num
      rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    rw [hl30, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hexp : Real.exp 15 ≤ (2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5 := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h15 : Real.exp 15 = Real.exp 1 ^ 15 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [h15]
    have hpow : Real.exp 1 ^ 15 ≤ (3 : ℝ) ^ 15 :=
      pow_le_pow_left₀ (by positivity) h1 15
    have hnum : (3 : ℝ) ^ 15 ≤ (2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5 := by norm_num
    linarith
  have hlog : (15 : ℝ) ≤ Real.log ((2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5) := by
    rw [← Real.log_exp 15]
    exact Real.log_le_log (Real.exp_pos 15) hexp
  linarith

private lemma S30_main_identity {x : ℝ} (hx : 0 < x) :
    (x * Real.log x - x) -
    ((x / 2) * Real.log (x / 2) - x / 2) -
    ((x / 3) * Real.log (x / 3) - x / 3) -
    ((x / 5) * Real.log (x / 5) - x / 5) +
    ((x / 30) * Real.log (x / 30) - x / 30) = A30 * x := by
  rw [Real.log_div (ne_of_gt hx) (by norm_num),
    Real.log_div (ne_of_gt hx) (by norm_num),
    Real.log_div (ne_of_gt hx) (by norm_num),
    Real.log_div (ne_of_gt hx) (by norm_num)]
  unfold A30
  ring

private lemma S30_ge {x : ℝ} (hx : 30 ≤ x) :
    A30 * x - 5 * Real.log x - 4 ≤ S30 x := by
  unfold S30
  have hx0 : 0 < x := by linarith
  have h1 := T_ge (x := x) (by linarith)
  have h2 := T_le (x := x / 2) (by linarith)
  have h3 := T_le (x := x / 3) (by linarith)
  have h5 := T_le (x := x / 5) (by linarith)
  have h30 := T_ge (x := x / 30) (by linarith)
  have hl2 : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl3 : Real.log (x / 3) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl5 : Real.log (x / 5) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl30 : Real.log (x / 30) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hid := S30_main_identity hx0
  linarith

private lemma S30_le {x : ℝ} (hx : 30 ≤ x) :
    S30 x ≤ A30 * x + 5 * Real.log x + 1 := by
  unfold S30
  have hx0 : 0 < x := by linarith
  have h1 := T_le (x := x) (by linarith)
  have h2 := T_ge (x := x / 2) (by linarith)
  have h3 := T_ge (x := x / 3) (by linarith)
  have h5 := T_ge (x := x / 5) (by linarith)
  have h30 := T_le (x := x / 30) (by linarith)
  have hl2 : Real.log (x / 2) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl3 : Real.log (x / 3) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl5 : Real.log (x / 5) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hl30 : Real.log (x / 30) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  have hid := S30_main_identity hx0
  linarith

private lemma psi_upper_bound :
    ∀ (N : ℕ) (x : ℝ), 1 ≤ x → ⌊x⌋₊ ≤ N →
      ψ x ≤ (6 / 5 : ℝ) * A30 * x + 5 * (Real.log x) ^ 2 + 200 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro x hx hxN
    by_cases h30 : x < 30
    · have hpsi := Chebyshev.psi_le_const_mul_self (x := x) (by linarith)
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
          nlinarith
        rw [← Real.log_exp 2]
        exact Real.log_le_log (by norm_num) h4
      have hA : 0 ≤ A30 := by linarith [half_le_A30]
      have hsq : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
      nlinarith
    · push Not at h30
      have hx6_ge : 1 ≤ x / 6 := by linarith
      have hx6_lt : ⌊x / 6⌋₊ < N := by
        have h1 : ⌊x / 6⌋₊ = ⌊x⌋₊ / 6 := by
          simpa using floor_div_nat (by linarith : 0 ≤ x) (by norm_num : 0 < 6)
        have h30m : 30 ≤ ⌊x⌋₊ := Nat.le_floor h30
        omega
      have hih := ih ⌊x / 6⌋₊ hx6_lt (x / 6) hx6_ge (le_refl _)
      have hstep := psi_sub_psi_div_six_le_S30 (x := x) (by linarith)
      have hS := S30_le h30
      have hlog6_ge : (3 / 2 : ℝ) ≤ Real.log 6 := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h3 : Real.exp 3 ≤ 36 := by
          have he : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [he]
          have hpow : Real.exp 1 ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          linarith
        have hlog36 : (3 : ℝ) ≤ Real.log (6 ^ 2 : ℝ) := by
          rw [← Real.log_exp 3]
          exact Real.log_le_log (Real.exp_pos 3) (by norm_num; linarith)
        rw [Real.log_pow] at hlog36
        push_cast at hlog36
        linarith
      have hlog6_le : Real.log 6 ≤ 2 := by
        have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : (6 : ℝ) ≤ Real.exp 2 := by
          have he : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [he]; nlinarith
        rw [← Real.log_exp 2]
        exact Real.log_le_log (by norm_num) h2
      have hlogx_ge : (3 : ℝ) ≤ Real.log x := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h3 : Real.exp 3 ≤ x := by
          have he : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [he]
          have hpow : Real.exp 1 ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          linarith
        rw [← Real.log_exp 3]
        exact Real.log_le_log (Real.exp_pos 3) h3
      have hlog_div : Real.log (x / 6) = Real.log x - Real.log 6 :=
        Real.log_div (by linarith) (by norm_num)
      rw [hlog_div] at hih
      have hquad : 5 * Real.log x + 1 + 5 * (Real.log x - Real.log 6) ^ 2 ≤ 5 * (Real.log x) ^ 2 := by
        nlinarith
      linarith

private lemma log_le_four_mul_rpow_quarter {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have hy4 : 0 < y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hy (1 / 4)
  have h := Real.log_le_sub_one_of_pos hy4
  rw [Real.log_rpow hy] at h
  linarith

private lemma exists_prime_in_four_thirds (M : ℕ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ M ≤ p ∧ 3 * p < 2 * q ∧ q < 2 * p := by
  let B : ℕ := max (M + 1) (10 ^ 9)
  obtain ⟨p, hBp, hp⟩ := Nat.exists_infinite_primes B
  have hpM : M ≤ p := by omega
  have hpB : 10 ^ 9 ≤ p := by omega
  let x : ℝ := (3 / 2 : ℝ) * (p : ℝ)
  let y : ℝ := (2 : ℝ) * (p : ℝ)
  have hpR : (10 ^ 9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpB
  have hx30 : 30 ≤ x := by dsimp [x]; linarith
  have hy30 : 30 ≤ y := by dsimp [y]; linarith
  have hy_eq : y = (4 / 3 : ℝ) * x := by dsimp [x, y]; ring
  have hpsi_y : A30 * y - 5 * Real.log y - 4 ≤ ψ y :=
    le_trans (S30_ge hy30) (S30_le_psi (by linarith))
  have hpsi_x : ψ x ≤ (6 / 5 : ℝ) * A30 * x + 5 * (Real.log x) ^ 2 + 200 :=
    psi_upper_bound ⌊x⌋₊ x (by linarith) (le_refl _)
  have hsub_y : ψ y - θ y ≤ 2 * Real.sqrt y * Real.log y :=
    Chebyshev.psi_sub_theta_le (by linarith)
  have htheta_x : θ x ≤ ψ x := Chebyshev.theta_le_psi x
  have hlog_y : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := log_le_four_mul_rpow_quarter (by linarith)
  have hlog_x : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) (by linarith)
  have hlog_x_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog_y_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  set t : ℝ := y ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) (1 / 4)
  have ht4 : t ^ 4 = y := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hsqrt_y : Real.sqrt y = t ^ 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by linarith) (by positivity)]
    have : (t ^ 2) ^ 2 = t ^ 4 := by ring
    linarith
  have ht_ge : (200 : ℝ) ≤ t := by
    by_contra hlt
    push Not at hlt
    have hpow : t ^ 4 < (200 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt (le_of_lt ht_pos) (by norm_num)
    have hy_ge : (2 * 10 ^ 9 : ℝ) ≤ y := by dsimp [y]; linarith
    norm_num at hpow
    linarith
  have hA : (1 / 2 : ℝ) ≤ A30 := half_le_A30
  have htheta_lt : θ x < θ y := by
    have hmain : (1 / 20 : ℝ) * y ≤ (A30 * y - (6 / 5 : ℝ) * A30 * x) := by
      have : A30 * y - (6 / 5 : ℝ) * A30 * x = (1 / 10 : ℝ) * A30 * y := by
        rw [hy_eq]; ring
      rw [this]
      nlinarith
    have h1 : 2 * Real.sqrt y * Real.log y ≤ 8 * t ^ 3 := by
      rw [hsqrt_y]; nlinarith
    have h2 : 5 * (Real.log x) ^ 2 ≤ 80 * t ^ 2 := by
      have hsq : (Real.log x) ^ 2 ≤ (4 * t) ^ 2 := by nlinarith
      nlinarith
    have h3 : 5 * Real.log y ≤ 20 * t := by nlinarith
    have hpoly : 8 * t ^ 3 + 80 * t ^ 2 + 20 * t + 204 < (1 / 20 : ℝ) * t ^ 4 := by
      set s : ℝ := t - 200
      have hs : 0 ≤ s := by linarith
      have ht_eq : t = s + 200 := by linarith
      rw [ht_eq]
      have h1s : 0 ≤ s ^ 2 := sq_nonneg s
      have h2s : 0 ≤ s ^ 3 := by positivity
      have h3s : 0 ≤ s ^ 4 := by positivity
      linarith [show (1 / 20 : ℝ) * (s + 200) ^ 4 - (8 * (s + 200) ^ 3 + 80 * (s + 200) ^ 2 + 20 * (s + 200) + 204) =
        (1 / 20 : ℝ) * s ^ 4 + 32 * s ^ 3 + 7120 * s ^ 2 + 607980 * s + 12795796 by ring]
    linarith
  have hsum_lt : ∑ r ∈ Nat.primesLE ⌊x⌋₊, Real.log (r : ℝ) <
      ∑ r ∈ Nat.primesLE ⌊y⌋₊, Real.log (r : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log,
      ← Chebyshev.theta_eq_theta_coe_floor, ← Chebyshev.theta_eq_theta_coe_floor]
    exact htheta_lt
  have hex_q : ∃ q ∈ Nat.primesLE ⌊y⌋₊, q ∉ Nat.primesLE ⌊x⌋₊ := by
    by_contra hnone
    push Not at hnone
    have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ := hnone
    have hle : ∑ r ∈ Nat.primesLE ⌊y⌋₊, Real.log (r : ℝ) ≤
        ∑ r ∈ Nat.primesLE ⌊x⌋₊, Real.log (r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr _ => by
        have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by
          have hrp : r.Prime := (Nat.mem_primesLE.mp hr).2
          exact_mod_cast le_trans (by norm_num) hrp.two_le
        exact Real.log_nonneg hr_ge
    linarith
  obtain ⟨q, hqy, hqx⟩ := hex_q
  have hq_prime : q.Prime := (Nat.mem_primesLE.mp hqy).2
  have hq_le_y : q ≤ ⌊y⌋₊ := (Nat.mem_primesLE.mp hqy).1
  have hq_gt_x : ⌊x⌋₊ < q := by
    by_contra hle
    push Not at hle
    exact hqx (Nat.mem_primesLE.mpr ⟨hle, hq_prime⟩)
  have h3p_lt_2q : 3 * p < 2 * q := by
    have hx_le : x < (q : ℝ) := by
      have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_gt_x
      linarith
    dsimp [x] at hx_le
    have : (3 * p : ℝ) < (2 * q : ℝ) := by linarith
    exact_mod_cast this
  have hq_le_2p : q ≤ 2 * p := by
    have hy_floor : ⌊y⌋₊ = 2 * p := by
      dsimp [y]
      exact_mod_cast Nat.floor_natCast (2 * p)
    omega
  have hq_lt_2p : q < 2 * p := by
    by_contra hge
    have hq_eq : q = 2 * p := by omega
    have h2dvd : 2 ∣ q := ⟨p, hq_eq⟩
    rcases (Nat.dvd_prime hq_prime).mp h2dvd with h21 | h2q
    · omega
    · omega
  exact ⟨p, q, hp, hq_prime, hpM, h3p_lt_2q, hq_lt_2p⟩

/-! ### Part 3: Main Theorem (`FormalConjectures/ErdosProblems/727.lean`) -/

theorem erdos_727.variants.k_1 :
    letI k := 1
    Set.Infinite {n : ℕ | (n + k)! ^ 2 ∣ (2 * n)!} := by
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨p, q, hp, hq, hMp, h3p, h2p⟩ := exists_prime_in_four_thirds (M + 2)
  refine ⟨p * q - 1, ?_, ?_⟩
  · exact balakram_pq hp hq h3p h2p
  · have hq2 := hq.two_le
    have hmul : 2 * p ≤ p * q := by nlinarith
    omega

end Erdos727
