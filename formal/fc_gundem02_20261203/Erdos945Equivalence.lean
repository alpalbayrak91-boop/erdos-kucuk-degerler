/-
# Erdos945.erdos_945.variants.equivalence (IS-GUNDEM-02 / SAAT-mahokardas1-202612030250)

* Upstream target: google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/945.lean
* What this file proves: Bidirectional equivalence `erdos_945.variants.equivalence : Erdos945Prop ↔ Erdos945Constant`
  between the O(1) exponent bound F(x) <= (log x)^O(x) and the existence of a constant C > 0 guaranteeing equal-divisor pairs
  in every large interval [x, x + (log x)^C].
* What this file does NOT prove: Does NOT prove the open conjecture `erdos_945` or the Erdos-Mirsky bounds.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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

private lemma F_bddAbove (x : ℝ) :
    BddAbove {k : ℕ | ∃ (n : ℕ), (n : ℝ) + (k : ℝ) ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ} := by
  refine ⟨Nat.floor (max x 0), ?_⟩
  rintro k ⟨n, hnk, -⟩
  have hk : (k : ℝ) ≤ max x 0 := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact le_trans (by linarith) (le_max_left x 0)
  exact Nat.le_floor hk

private lemma log_add_rpow_le_two_log (C : ℝ) (_hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, log (x + log x ^ C) ≤ 2 * log x := by
  have h_little : (fun x : ℝ => log x ^ C) =o[atTop] (fun x : ℝ => x) := by
    simpa [Real.rpow_one] using isLittleO_log_rpow_rpow_atTop C one_pos
  filter_upwards [h_little.bound (show (0 : ℝ) < 1 by norm_num), eventually_gt_atTop (2 : ℝ)] with x hx hx2
  have hxpos : 0 < x := by linarith
  have hlog_pos : 0 < log x := Real.log_pos (by linarith)
  have hpow_nonneg : 0 ≤ log x ^ C := Real.rpow_nonneg hlog_pos.le C
  have hle_x : log x ^ C ≤ x := by
    rw [Real.norm_of_nonneg hpow_nonneg, Real.norm_of_nonneg hxpos.le, one_mul] at hx
    exact hx
  have hle_x2 : x + log x ^ C ≤ x ^ 2 := by nlinarith
  calc log (x + log x ^ C)
      ≤ log (x ^ 2) := Real.log_le_log (by linarith) hle_x2
    _ = 2 * log x := by rw [Real.log_pow]; norm_num

theorem erdos_945.variants.equivalence : Erdos945Prop ↔ Erdos945Constant := by
  constructor
  · -- Forward direction: F x ≤ log x ^ O(x) implies collision in [x, x + log x ^ C]
    rintro ⟨O, hO, hF⟩
    rw [Asymptotics.isBigO_iff] at hO
    rcases hO with ⟨M, hM⟩
    set C0 : ℝ := max M 1
    have hC0_pos : 0 < C0 := lt_of_lt_of_le one_pos (le_max_right M 1)
    refine ⟨C0 + 1, by linarith, ?_⟩
    have hlog_tend : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have h_ev1 : ∀ᶠ x : ℝ in atTop, F (x + log x ^ (C0 + 1)) ≤ log (x + log x ^ (C0 + 1)) ^ O (x + log x ^ (C0 + 1)) := by
      have h_tend : Tendsto (fun x : ℝ => x + log x ^ (C0 + 1)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ tendsto_id
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        have hlog : 0 ≤ log x := Real.log_nonneg hx.le
        have hp : 0 ≤ log x ^ (C0 + 1) := Real.rpow_nonneg hlog (C0 + 1)
        dsimp only [id]; linarith
      exact h_tend.eventually hF
    have h_evO : ∀ᶠ x : ℝ in atTop, ‖O (x + log x ^ (C0 + 1))‖ ≤ M * ‖(1 : ℝ)‖ := by
      have h_tend : Tendsto (fun x : ℝ => x + log x ^ (C0 + 1)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ tendsto_id
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        have hlog : 0 ≤ log x := Real.log_nonneg hx.le
        have hp : 0 ≤ log x ^ (C0 + 1) := Real.rpow_nonneg hlog (C0 + 1)
        dsimp only [id]; linarith
      exact h_tend.eventually hM
    have h_log_big : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ^ C0 + 3 < log x := by
      exact hlog_tend.eventually (eventually_gt_atTop ((2 : ℝ) ^ C0 + 3))
    filter_upwards [h_ev1, h_evO, log_add_rpow_le_two_log (C0 + 1) (by linarith), h_log_big,
      eventually_gt_atTop (Real.exp 1)] with x hxF hxO hxlog hxlogbig hxe
    have hlog_ge1 : 1 < log x := by
      have := Real.log_lt_log (Real.exp_pos 1) hxe
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < log x := by linarith
    have hO_le : O (x + log x ^ (C0 + 1)) ≤ C0 := by
      simp only [norm_one, mul_one, Real.norm_eq_abs] at hxO
      exact le_trans (le_abs_self _) (le_trans hxO (le_max_left M 1))
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hxe
    have hpow_pos : 0 < log x ^ (C0 + 1) := Real.rpow_pos_of_pos hlog_pos (C0 + 1)
    have hlog_y_ge1 : 1 ≤ log (x + log x ^ (C0 + 1)) := by
      exact le_trans hlog_ge1.le (Real.log_le_log hx_pos (by linarith))
    have hF_le : (F (x + log x ^ (C0 + 1)) : ℝ) ≤ (2 * log x) ^ C0 := by
      calc (F (x + log x ^ (C0 + 1)) : ℝ)
          ≤ log (x + log x ^ (C0 + 1)) ^ O (x + log x ^ (C0 + 1)) := hxF
        _ ≤ log (x + log x ^ (C0 + 1)) ^ C0 := Real.rpow_le_rpow_of_exponent_le hlog_y_ge1 hO_le
        _ ≤ (2 * log x) ^ C0 := Real.rpow_le_rpow (by linarith) hxlog hC0_pos.le
    -- Show (2 * log x)^C0 + 2 < log x ^ (C0 + 1)
    have h_gap : (2 * log x) ^ C0 + 2 < log x ^ (C0 + 1) := by
      have h1 : (2 * log x) ^ C0 = (2 : ℝ) ^ C0 * log x ^ C0 := Real.mul_rpow (by norm_num) hlog_pos.le
      have h2 : log x ^ (C0 + 1) = log x ^ C0 * log x := by
        rw [Real.rpow_add hlog_pos, Real.rpow_one]
      have h3 : (1 : ℝ) ≤ log x ^ C0 := Real.one_le_rpow hlog_ge1.le hC0_pos.le
      rw [h1, h2]
      nlinarith
    set n0 : ℕ := Nat.floor x
    set y : ℝ := x + log x ^ (C0 + 1)
    set m : ℕ := Nat.floor y
    have hn0_le : (n0 : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hx_lt_n0 : x < (n0 : ℝ) + 1 := Nat.lt_floor_add_one x
    have hm_le : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
    have hy_lt_m : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
    have hn0_lt_m : n0 < m := by
      have : (n0 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    set k : ℕ := m - n0
    have h_not_inj : ¬ (Set.Ioc n0 (n0 + k)).InjOn τ := by
      intro hinj
      have hnk_eq : n0 + k = m := Nat.add_sub_of_le hn0_lt_m.le
      have hkle : k ≤ F y := by
        unfold F
        refine le_csSup (F_bddAbove y) ⟨n0, ?_, hinj⟩
        have : ((n0 + k : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hnk_eq
        push_cast at this
        linarith
      have hkR : (k : ℝ) ≤ (F y : ℝ) := by exact_mod_cast hkle
      have hm_sub : (k : ℝ) = (m : ℝ) - (n0 : ℝ) := by
        have : (n0 : ℝ) + (k : ℝ) = (m : ℝ) := by exact_mod_cast hnk_eq
        linarith
      linarith
    unfold Set.InjOn at h_not_inj
    push Not at h_not_inj
    rcases h_not_inj with ⟨a, ha, b, hb, htau, hab⟩
    refine ⟨a, b, hab, ?_, ?_, htau⟩
    · simp only [Set.mem_Ioc] at ha
      have hnk_eq : n0 + k = m := Nat.add_sub_of_le hn0_lt_m.le
      rw [hnk_eq] at ha
      constructor
      · have : (n0 : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha.1
        linarith
      · have : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha.2
        linarith
    · simp only [Set.mem_Ioc] at hb
      have hnk_eq : n0 + k = m := Nat.add_sub_of_le hn0_lt_m.le
      rw [hnk_eq] at hb
      constructor
      · have : (n0 : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hb.1
        linarith
      · have : (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hb.2
        linarith
  · -- Backward direction: collision in [x, x + log x ^ C] implies F x ≤ log x ^ (C + 1)
    rintro ⟨C, hC, hcol⟩
    rw [eventually_atTop] at hcol
    rcases hcol with ⟨x0, hx0⟩
    set X0 : ℝ := max x0 (Real.exp 1)
    have hX0_ge_x0 : x0 ≤ X0 := le_max_left _ _
    have hX0_ge_e : Real.exp 1 ≤ X0 := le_max_right _ _
    have hX0_pos : 0 < X0 := lt_of_lt_of_le (Real.exp_pos 1) hX0_ge_e
    refine ⟨fun _ => C + 1, (Asymptotics.isBigO_iff.mpr ⟨|C + 1|, Filter.Eventually.of_forall (fun _ => by simp)⟩), ?_⟩
    have hlog_tend : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have h_ev1 : ∀ᶠ x : ℝ in atTop, X0 + log X0 ^ C + 2 < log x ^ (C + 1) := by
      have hpow_tend : Tendsto (fun x : ℝ => log x ^ (C + 1)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith : (0 : ℝ) < C + 1)).comp hlog_tend
      exact hpow_tend.eventually (eventually_gt_atTop (X0 + log X0 ^ C + 2))
    have h_ev2 : ∀ᶠ x : ℝ in atTop, (3 : ℝ) < log x := hlog_tend.eventually (eventually_gt_atTop 3)
    filter_upwards [h_ev1, h_ev2, eventually_ge_atTop X0] with x hx1 hx2 hxX0
    have hlog_pos : 0 < log x := by linarith
    have hpow_ge1 : (1 : ℝ) ≤ log x ^ C := Real.one_le_rpow (by linarith) hC.le
    have hpow_split : log x ^ (C + 1) = log x ^ C * log x := by
      rw [Real.rpow_add hlog_pos, Real.rpow_one]
    have h_C_plus_2 : log x ^ C + 2 ≤ log x ^ (C + 1) := by nlinarith
    -- Show every k in the sSup set satisfies (k : ℝ) ≤ log x ^ (C + 1)
    suffices h_bound : F x ≤ Nat.floor (log x ^ (C + 1)) by
      exact le_trans (Nat.cast_le.mpr h_bound) (Nat.floor_le (Real.rpow_nonneg hlog_pos.le _))
    unfold F
    apply csSup_le'
    rintro k ⟨n, hnk, hinj⟩
    apply Nat.le_floor
    by_cases hn_big : X0 ≤ (n : ℝ) + 1
    · -- Apply hcol at (n : ℝ) + 1
      obtain ⟨a, b, hab, ha, hb, htau⟩ := hx0 ((n : ℝ) + 1) (le_trans hX0_ge_x0 hn_big)
      by_contra hgt
      push Not at hgt
      have hlog_n_le : log ((n : ℝ) + 1) ≤ log x := by
        apply Real.log_le_log (by linarith)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
        linarith
      have hpow_n_le : log ((n : ℝ) + 1) ^ C ≤ log x ^ C := by
        apply Real.rpow_le_rpow _ hlog_n_le hC.le
        have : 1 ≤ log ((n : ℝ) + 1) := by
          exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (le_trans hX0_ge_e hn_big))
        linarith
      have ha_mem : a ∈ Set.Ioc n (n + k) := by
        refine ⟨?_, ?_⟩
        · have : (n : ℝ) + 1 ≤ (a : ℝ) := ha.1
          have : n + 1 ≤ a := by exact_mod_cast this
          omega
        · have : (a : ℝ) ≤ (n : ℝ) + 1 + log ((n : ℝ) + 1) ^ C := ha.2
          have : (a : ℝ) ≤ (n : ℝ) + (k : ℝ) := by linarith
          exact_mod_cast this
      have hb_mem : b ∈ Set.Ioc n (n + k) := by
        refine ⟨?_, ?_⟩
        · have : (n : ℝ) + 1 ≤ (b : ℝ) := hb.1
          have : n + 1 ≤ b := by exact_mod_cast this
          omega
        · have : (b : ℝ) ≤ (n : ℝ) + 1 + log ((n : ℝ) + 1) ^ C := hb.2
          have : (b : ℝ) ≤ (n : ℝ) + (k : ℝ) := by linarith
          exact_mod_cast this
      exact hab (hinj ha_mem hb_mem htau)
    · -- (n : ℝ) + 1 < X0: apply hcol at X0
      push Not at hn_big
      obtain ⟨a, b, hab, ha, hb, htau⟩ := hx0 X0 hX0_ge_x0
      by_contra hgt
      push Not at hgt
      have ha_mem : a ∈ Set.Ioc n (n + k) := by
        refine ⟨?_, ?_⟩
        · have : (n : ℝ) < (a : ℝ) := lt_of_lt_of_le (by linarith) ha.1
          exact_mod_cast this
        · have : (a : ℝ) ≤ X0 + log X0 ^ C := ha.2
          have : (a : ℝ) ≤ (n : ℝ) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact_mod_cast this
      have hb_mem : b ∈ Set.Ioc n (n + k) := by
        refine ⟨?_, ?_⟩
        · have : (n : ℝ) < (b : ℝ) := lt_of_lt_of_le (by linarith) hb.1
          exact_mod_cast this
        · have : (b : ℝ) ≤ X0 + log X0 ^ C := hb.2
          have : (b : ℝ) ≤ (n : ℝ) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact_mod_cast this
      exact hab (hinj ha_mem hb_mem htau)

end Erdos945
