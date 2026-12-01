import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

open Filter Real

namespace Erdos945

abbrev τ := fun (n : ℕ) => n.divisors.card

noncomputable def F (x : ℝ) : ℕ :=
  sSup {k | ∃ (n : ℕ), n + k ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ}

def Erdos945Prop : Prop := ∃ O : ℝ → ℝ, O =O[atTop] (1 : ℝ → ℝ) ∧ ∀ᶠ x in atTop, F x ≤ log x ^ O x

def Erdos945Constant : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
    ∃ a b : ℕ, a ≠ b ∧
    ↑a ∈ Set.Icc x (x + log x ^ C) ∧
    ↑b ∈ Set.Icc x (x + log x ^ C) ∧
    τ a = τ b

private lemma bddAbove_F_set (x : ℝ) :
    BddAbove {k : ℕ | ∃ (n : ℕ), (n : ℝ) + (k : ℝ) ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ} := by
  refine ⟨Nat.floor (max x 0), ?_⟩
  rintro k ⟨n, hnk, _⟩
  apply Nat.le_floor
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact le_trans (by linarith) (le_max_left x 0)

private lemma zero_mem_F_set {x : ℝ} (hx : 0 ≤ x) :
    0 ∈ {k : ℕ | ∃ (n : ℕ), (n : ℝ) + (k : ℝ) ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ} :=
  ⟨0, by simpa using hx, by simp⟩

private lemma eventually_log_rpow_le_self (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, log x ^ C ≤ x := by
  let N : ℕ := Nat.ceil C
  have hCN : C ≤ (N : ℝ) := Nat.le_ceil C
  let B : ℝ := max ((N + 1).factorial : ℝ) 2
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop B, eventually_ge_atTop (4 : ℝ)] with x hlog hx4
  have hx_pos : 0 < x := by linarith
  have hlog_ge2 : 2 ≤ log x := le_trans (le_max_right _ _) hlog
  have hlog_ge1 : 1 ≤ log x := by linarith
  have hlog_nonneg : 0 ≤ log x := by linarith
  have hrpow_le : log x ^ C ≤ (log x) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 hCN
  have hfact_le : ((N + 1).factorial : ℝ) ≤ log x := le_trans (le_max_left _ _) hlog
  have hfact_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (N + 1))
  have hpow_le_div : (log x) ^ N ≤ (log x) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
    rw [le_div_iff₀ hfact_pos, pow_succ]
    exact mul_le_mul_of_nonneg_left hfact_le (pow_nonneg hlog_nonneg N)
  have hdiv_le_exp : (log x) ^ (N + 1) / ((N + 1).factorial : ℝ) ≤ Real.exp (log x) :=
    Real.pow_div_factorial_le_exp (log x) hlog_nonneg (N + 1)
  rw [Real.exp_log hx_pos] at hdiv_le_exp
  exact le_trans hrpow_le (le_trans hpow_le_div hdiv_le_exp)

theorem erdos_945.variants.equivalence : Erdos945Prop ↔ Erdos945Constant := by
  constructor
  · rintro ⟨O, hO_bigO, hF_ev⟩
    rw [Asymptotics.isBigO_iff] at hO_bigO
    rcases hO_bigO with ⟨M₀, hO_ev⟩
    let M : ℝ := max M₀ 1
    have hM_ge1 : 1 ≤ M := le_max_right M₀ 1
    have hM_pos : 0 < M := by linarith
    let C : ℝ := M + 1
    have hC_pos : 0 < C := by linarith
    refine ⟨C, hC_pos, ?_⟩
    rcases Filter.eventually_atTop.mp hO_ev with ⟨X₁, hX₁⟩
    rcases Filter.eventually_atTop.mp hF_ev with ⟨X₂, hX₂⟩
    rcases Filter.eventually_atTop.mp (eventually_log_rpow_le_self C) with ⟨X₃, hX₃⟩
    let L₀ : ℝ := max ((2 : ℝ) ^ M + 4) 4
    rcases Filter.eventually_atTop.mp (tendsto_log_atTop.eventually_ge_atTop L₀) with ⟨X₄, hX₄⟩
    rw [Filter.eventually_atTop]
    refine ⟨max (max X₁ X₂) (max X₃ (max X₄ 4)), ?_⟩
    intro x hx_all
    have hx₁ : X₁ ≤ x := le_trans (le_trans (le_max_left X₁ X₂) (le_max_left _ _)) hx_all
    have hx₂ : X₂ ≤ x := le_trans (le_trans (le_max_right X₁ X₂) (le_max_left _ _)) hx_all
    have hx₃ : X₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx_all
    have hx₄ : X₄ ≤ x := le_trans (le_trans (le_max_left X₄ 4) (le_trans (le_max_right _ _) (le_max_right _ _))) hx_all
    have hx4 : 4 ≤ x := le_trans (le_trans (le_max_right X₄ 4) (le_trans (le_max_right _ _) (le_max_right _ _))) hx_all
    have hlog_ge : L₀ ≤ log x := hX₄ x hx₄
    have hlog_ge4 : 4 ≤ log x := le_trans (le_max_right _ _) hlog_ge
    have hlog_pos : 0 < log x := by linarith
    have hlogC_pos : 0 < log x ^ C := Real.rpow_pos_of_pos hlog_pos C
    let y : ℝ := x + log x ^ C
    have hxy : x ≤ y := by dsimp [y]; linarith
    have hy_le_sq : y ≤ x ^ 2 := by
      have h1 : log x ^ C ≤ x := hX₃ x hx₃
      have h2 : 2 * x ≤ x * x := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ x) (by linarith : 0 ≤ x)
      have hsq : x * x = x ^ 2 := (sq x).symm
      dsimp [y]; linarith
    have hy_pos : 0 < y := by linarith
    have hlog_y_le : log y ≤ 2 * log x := by
      have hsq : log (x ^ 2) = 2 * log x := by
        rw [Real.log_pow]
        ring
      rw [← hsq]
      exact Real.log_le_log hy_pos hy_le_sq
    have hOy_le : O y ≤ M := by
      have hnorm := hX₁ y (le_trans hx₁ hxy)
      simp only [Pi.one_apply, Real.norm_eq_abs, abs_one, mul_one] at hnorm
      exact le_trans (le_abs_self (O y)) (le_trans hnorm (le_max_left M₀ 1))
    have hlog_y_ge1 : 1 ≤ log y := by
      have : log x ≤ log y := Real.log_le_log (by linarith) hxy
      linarith
    have hFy_le : (F y : ℝ) ≤ (2 * log x) ^ M := by
      have hFy1 : (F y : ℝ) ≤ log y ^ O y := hX₂ y (le_trans hx₂ hxy)
      have hFy2 : log y ^ O y ≤ log y ^ M := Real.rpow_le_rpow_of_exponent_le hlog_y_ge1 hOy_le
      have hFy3 : log y ^ M ≤ (2 * log x) ^ M :=
        Real.rpow_le_rpow (by linarith) hlog_y_le (le_of_lt hM_pos)
      exact le_trans hFy1 (le_trans hFy2 hFy3)
    have h2logM_eq : (2 * log x) ^ M = (2 : ℝ) ^ M * log x ^ M :=
      Real.mul_rpow (by linarith) (le_of_lt hlog_pos)
    have hlogC_eq : log x ^ C = log x ^ M * log x := by
      dsimp [C]
      rw [Real.rpow_add hlog_pos M 1, Real.rpow_one]
    have hlogM_ge1 : 1 ≤ log x ^ M := by
      have h0 : (1 : ℝ) = log x ^ (0 : ℝ) := (Real.rpow_zero _).symm
      rw [h0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_of_lt hM_pos)
    have h2M_pos : 0 < (2 : ℝ) ^ M := Real.rpow_pos_of_pos (by linarith) M
    have h_gap : (2 * log x) ^ M + 3 ≤ log x ^ C := by
      have hlog_2M : (2 : ℝ) ^ M + 4 ≤ log x := le_trans (le_max_left _ _) hlog_ge
      have hmul : log x ^ M * ((2 : ℝ) ^ M + 4) ≤ log x ^ M * log x :=
        mul_le_mul_of_nonneg_left hlog_2M (by linarith)
      have hexp : log x ^ M * ((2 : ℝ) ^ M + 4) = (2 : ℝ) ^ M * log x ^ M + 4 * log x ^ M := by ring
      rw [h2logM_eq, hlogC_eq]
      linarith
    let n : ℕ := Nat.floor x
    let k : ℕ := Nat.floor (log x ^ C) - 1
    have hlogC_ge3 : 3 ≤ log x ^ C := by linarith
    have hfloor_ge3 : 3 ≤ Nat.floor (log x ^ C) := (Nat.le_floor_iff (by linarith)).mpr hlogC_ge3
    have hk_cast : (k : ℝ) + 2 ≥ log x ^ C := by
      have hlt : log x ^ C < (Nat.floor (log x ^ C) : ℝ) + 1 := Nat.lt_floor_add_one (log x ^ C)
      have hsub : ((Nat.floor (log x ^ C) - 1 : ℕ) : ℝ) = (Nat.floor (log x ^ C) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      dsimp [k]; linarith
    have hnk_le_y : (n : ℝ) + (k : ℝ) ≤ y := by
      have hn_le : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hk_le : (k : ℝ) ≤ log x ^ C := by
        have hfl : (Nat.floor (log x ^ C) : ℝ) ≤ log x ^ C := Nat.floor_le (by linarith)
        have hsub : ((Nat.floor (log x ^ C) - 1 : ℕ) : ℝ) = (Nat.floor (log x ^ C) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        dsimp [k]; linarith
      dsimp [y]; linarith
    have h_not_inj : ¬ (Set.Ioc n (n + k)).InjOn τ := by
      intro hinj
      have hk_mem : k ∈ {m : ℕ | ∃ n₀ : ℕ, (n₀ : ℝ) + (m : ℝ) ≤ y ∧ (Set.Ioc n₀ (n₀ + m)).InjOn τ} :=
        ⟨n, hnk_le_y, hinj⟩
      have hk_le_Fy : k ≤ F y := le_csSup (bddAbove_F_set y) hk_mem
      have hk_le_R : (k : ℝ) ≤ (F y : ℝ) := by exact_mod_cast hk_le_Fy
      linarith
    have h_exists : ∃ a ∈ Set.Ioc n (n + k), ∃ b ∈ Set.Ioc n (n + k), τ a = τ b ∧ a ≠ b := by
      by_contra hno
      apply h_not_inj
      intro a ha b hb htau
      by_contra hne
      exact hno ⟨a, ha, b, hb, htau, hne⟩
    rcases h_exists with ⟨a, ha_ioc, b, hb_ioc, htau, hab_ne⟩
    refine ⟨a, b, hab_ne, ?_, ?_, htau⟩
    · simp only [Set.mem_Ioc] at ha_ioc
      simp only [Set.mem_Icc]
      have hlt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
      have ha_ge : (n : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show n + 1 ≤ a by omega)
      have ha_le : (a : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast ha_ioc.2
      exact ⟨by linarith, by linarith⟩
    · simp only [Set.mem_Ioc] at hb_ioc
      simp only [Set.mem_Icc]
      have hlt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
      have hb_ge : (n : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show n + 1 ≤ b by omega)
      have hb_le : (b : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast hb_ioc.2
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨C, hC_pos, hC_ev⟩
    rcases Filter.eventually_atTop.mp hC_ev with ⟨Y₀, hY₀⟩
    let O : ℝ → ℝ := fun _ => C + 1
    have hO_bigO : O =O[atTop] (1 : ℝ → ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨|C + 1| + 1, Filter.Eventually.of_forall fun x => ?_⟩
      simp only [O, Pi.one_apply, Real.norm_eq_abs, abs_one, mul_one]
      linarith
    refine ⟨O, hO_bigO, ?_⟩
    let m₀ : ℕ := max (Nat.ceil Y₀) 3
    let y₀ : ℝ := (m₀ : ℝ)
    have hy₀_ge_Y₀ : Y₀ ≤ y₀ := le_trans (Nat.le_ceil Y₀) (Nat.cast_le.mpr (le_max_left _ 3))
    have hm₀_ge3 : 3 ≤ m₀ := le_max_right _ 3
    have hy₀_ge3 : 3 ≤ y₀ := by dsimp [y₀]; exact_mod_cast hm₀_ge3
    have hlog_y₀_pos : 0 < log y₀ := Real.log_pos (by linarith)
    have hlog_y₀C_pos : 0 < log y₀ ^ C := Real.rpow_pos_of_pos hlog_y₀_pos C
    let L₁ : ℝ := max (y₀ + log y₀ ^ C + 2) 4
    rcases Filter.eventually_atTop.mp (tendsto_log_atTop.eventually_ge_atTop L₁) with ⟨X₁, hX₁⟩
    rw [Filter.eventually_atTop]
    refine ⟨max X₁ (max y₀ 4), ?_⟩
    intro x hx_all
    have hx₁ : X₁ ≤ x := le_trans (le_max_left _ _) hx_all
    have hx_ge4 : 4 ≤ x := le_trans (le_trans (le_max_right y₀ 4) (le_max_right _ _)) hx_all
    have hlog_ge : L₁ ≤ log x := hX₁ x hx₁
    have hlog_ge4 : 4 ≤ log x := le_trans (le_max_right _ _) hlog_ge
    have hlog_ge_y0 : y₀ + log y₀ ^ C + 2 ≤ log x := le_trans (le_max_left _ _) hlog_ge
    have hlog_pos : 0 < log x := by linarith
    have hlogC_ge1 : 1 ≤ log x ^ C := by
      have h0 : (1 : ℝ) = log x ^ (0 : ℝ) := (Real.rpow_zero _).symm
      rw [h0]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_of_lt hC_pos)
    have hlogC1_eq : log x ^ O x = log x ^ C * log x := by
      dsimp [O]
      rw [Real.rpow_add hlog_pos C 1, Real.rpow_one]
    have hbound1 : y₀ + log y₀ ^ C + 2 ≤ log x ^ O x := by
      have h1 : 1 * (y₀ + log y₀ ^ C + 2) ≤ log x ^ C * log x :=
        mul_le_mul hlogC_ge1 hlog_ge_y0 (by linarith) (by linarith)
      rw [hlogC1_eq]
      linarith
    have hbound2 : log x ^ C + 2 ≤ log x ^ O x := by
      have h2 : log x ^ C * 4 ≤ log x ^ C * log x :=
        mul_le_mul_of_nonneg_left hlog_ge4 (by linarith)
      rw [hlogC1_eq]
      linarith
    have hF_bound_nat : ∀ k ∈ {m : ℕ | ∃ n : ℕ, (n : ℝ) + (m : ℝ) ≤ x ∧ (Set.Ioc n (n + m)).InjOn τ},
        (k : ℝ) ≤ log x ^ O x := by
      rintro k ⟨n, hnk, hinj⟩
      rcases eq_or_ne k 0 with rfl | hk_ne0
      · simp only [Nat.cast_zero]
        linarith
      · rcases le_or_gt m₀ (n + 1) with h_large | h_small
        · let y : ℝ := ((n + 1 : ℕ) : ℝ)
          have hy_ge_y₀ : y₀ ≤ y := Nat.cast_le.mpr h_large
          have hy_ge_Y₀ : Y₀ ≤ y := le_trans hy₀_ge_Y₀ hy_ge_y₀
          have hk_ge1 : 1 ≤ k := by omega
          have hy_le_x : y ≤ x := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
            have hy_eq : y = (n : ℝ) + 1 := by dsimp [y]; push_cast; ring
            linarith
          by_contra h_not_le
          have hk_gt : log y ^ C + 1 < (k : ℝ) := by
            have hlog_y_le : log y ≤ log x := Real.log_le_log (by linarith) hy_le_x
            have hlog_y_nonneg : 0 ≤ log y := Real.log_nonneg (by linarith)
            have hrpow_le : log y ^ C ≤ log x ^ C :=
              Real.rpow_le_rpow hlog_y_nonneg hlog_y_le (le_of_lt hC_pos)
            linarith
          rcases hY₀ y hy_ge_Y₀ with ⟨a, b, hab_ne, ha_icc, hb_icc, htau⟩
          simp only [Set.mem_Icc] at ha_icc hb_icc
          have hy_eq : y = (n : ℝ) + 1 := by dsimp [y]; push_cast; ring
          have ha_ioc : a ∈ Set.Ioc n (n + k) := by
            simp only [Set.mem_Ioc]
            have ha1_nat : n + 1 ≤ a := Nat.cast_le.mp ha_icc.1
            have ha2 : (a : ℝ) ≤ ((n + k : ℕ) : ℝ) := by
              push_cast
              linarith [ha_icc.2]
            have ha2_nat : a ≤ n + k := by exact_mod_cast ha2
            exact ⟨by omega, ha2_nat⟩
          have hb_ioc : b ∈ Set.Ioc n (n + k) := by
            simp only [Set.mem_Ioc]
            have hb1_nat : n + 1 ≤ b := Nat.cast_le.mp hb_icc.1
            have hb2 : (b : ℝ) ≤ ((n + k : ℕ) : ℝ) := by
              push_cast
              linarith [hb_icc.2]
            have hb2_nat : b ≤ n + k := by exact_mod_cast hb2
            exact ⟨by omega, hb2_nat⟩
          exact hab_ne (hinj ha_ioc hb_ioc htau)
        · by_contra h_not_le
          have hnk_gt : y₀ + log y₀ ^ C < ((n + k : ℕ) : ℝ) := by
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            push_cast
            linarith
          rcases hY₀ y₀ hy₀_ge_Y₀ with ⟨a, b, hab_ne, ha_icc, hb_icc, htau⟩
          simp only [Set.mem_Icc] at ha_icc hb_icc
          have ha_ioc : a ∈ Set.Ioc n (n + k) := by
            simp only [Set.mem_Ioc]
            have ha1_nat : m₀ ≤ a := Nat.cast_le.mp ha_icc.1
            have ha2_nat : a ≤ n + k := by
              have : (a : ℝ) ≤ ((n + k : ℕ) : ℝ) := by linarith [ha_icc.2]
              exact_mod_cast this
            exact ⟨by omega, ha2_nat⟩
          have hb_ioc : b ∈ Set.Ioc n (n + k) := by
            simp only [Set.mem_Ioc]
            have hb1_nat : m₀ ≤ b := Nat.cast_le.mp hb_icc.1
            have hb2_nat : b ≤ n + k := by
              have : (b : ℝ) ≤ ((n + k : ℕ) : ℝ) := by linarith [hb_icc.2]
              exact_mod_cast this
            exact ⟨by omega, hb2_nat⟩
          exact hab_ne (hinj ha_ioc hb_ioc htau)
    have hF_le_floor : F x ≤ Nat.floor (log x ^ O x) := by
      unfold F
      apply csSup_le ⟨0, zero_mem_F_set (by linarith)⟩
      intro k hk
      exact Nat.le_floor (hF_bound_nat k hk)
    exact le_trans (by exact_mod_cast hF_le_floor) (Nat.floor_le (by linarith))

end Erdos945
