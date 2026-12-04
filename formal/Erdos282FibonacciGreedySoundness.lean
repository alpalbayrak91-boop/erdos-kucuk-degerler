/-!
# Erdos Problem 282 (`Erdos282.erdos_282.variants.fibonacci`) — Universal Lean 4 Proof

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: SAAT-mahokardas1-202612040435 (KONU-3-LEAN4-META-DENETIM)
Upstream target: google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/282.lean
  (blob SHA: 1016bbcc97b9c44b08f7b401189114ddaaf479ab)

## What this file proves
- Proves `Erdos282.erdos_282.variants.fibonacci : ∀ {x : ℚ}, x ∈ Set.Ioo 0 1 →
  greedyUnitFractionRem .univ x =ᶠ[atTop] 0` universally for all rational `x ∈ (0, 1)`,
  using strong induction on `x.num.natAbs`, standard axioms only (`propext`, `Classical.choice`,
  `Quot.sound`), and no `sorry`.

## What this file does NOT prove
- Does NOT prove the open odd-denominator greedy conjecture (`erdos_282`) or Graham's variant.
- Uses narrow Mathlib imports (`Mathlib.Order.Filter.AtTopBot.Basic`, `Mathlib.Order.Lattice.Nat`,
  `Mathlib.Data.Rat.Floor`) compatible with `import Mathlib` in upstream `282.lean`.
-/

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Rat.Floor

open Filter

namespace Erdos282

noncomputable def greedyUnitFractionRem (A : Set ℕ) (x : ℚ) (t : ℕ) : ℚ :=
  if x ≤ 0 then 0 else
    let n := sInf { n | n ∈ A ∧ 1 / x ≤ n }
    let rem := x - 1 / n
    match t with
    | 0 => rem
    | t + 1 => greedyUnitFractionRem (A \ {n}) rem t

private lemma greedyUnitFractionRem_eventually_zero :
    ∀ (k : ℕ) (x : ℚ) (A : Set ℕ),
      x.num.natAbs = k →
      x ∈ Set.Ioo (0 : ℚ) 1 →
      (∀ m : ℕ, 1 / x ≤ (m : ℚ) → m ∈ A) →
      ∃ T : ℕ, ∀ t : ℕ, T ≤ t → greedyUnitFractionRem A x t = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x A hk hx hA
    have hx0 : (0 : ℚ) < x := hx.1
    have hx1 : x < 1 := hx.2
    let S : Set ℕ := { n : ℕ | n ∈ A ∧ 1 / x ≤ (n : ℚ) }
    have hS : S.Nonempty := by
      refine ⟨⌈1 / x⌉₊, hA ⌈1 / x⌉₊ (Nat.le_ceil (1 / x)), Nat.le_ceil (1 / x)⟩
    let n : ℕ := sInf S
    have hn_mem : n ∈ S := Nat.sInf_mem hS
    have hn_ge : 1 / x ≤ (n : ℚ) := hn_mem.2
    have h1x : (1 : ℚ) < 1 / x := (one_lt_div hx0).mpr hx1
    have hn_gt1 : (1 : ℚ) < (n : ℚ) := lt_of_lt_of_le h1x hn_ge
    have hn_ge2 : 2 ≤ n := by
      have : 1 < n := by exact_mod_cast hn_gt1
      omega
    have hn_pos : (0 : ℚ) < (n : ℚ) := lt_trans zero_lt_one hn_gt1
    have hn_pred : ((n - 1 : ℕ) : ℚ) < 1 / x := by
      by_contra h_not
      have h_le : 1 / x ≤ ((n - 1 : ℕ) : ℚ) := not_lt.mp h_not
      have hmem : n - 1 ∈ S := ⟨hA (n - 1) h_le, h_le⟩
      have hle : n ≤ n - 1 := Nat.sInf_le hmem
      omega
    have hn_lt : (n : ℚ) - 1 < 1 / x := by
      have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        simp
      rwa [hcast] at hn_pred
    let rem : ℚ := x - 1 / (n : ℚ)
    have h_inv : 1 / (n : ℚ) ≤ x := by
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact (div_le_iff₀ hx0).mp hn_ge
    have hrem_nonneg : 0 ≤ rem := sub_nonneg.mpr h_inv
    by_cases hrem0 : rem = 0
    · refine ⟨0, fun t _ => ?_⟩
      cases t with
      | zero =>
        simp only [greedyUnitFractionRem, not_le.mpr hx0, ↓reduceIte]
        exact hrem0
      | succ t' =>
        simp only [greedyUnitFractionRem, not_le.mpr hx0, ↓reduceIte]
        change greedyUnitFractionRem (A \ {n}) rem t' = 0
        rw [hrem0, greedyUnitFractionRem.eq_def]
        simp
    · have hrem_pos : 0 < rem := lt_of_le_of_ne hrem_nonneg (Ne.symm hrem0)
      have hmul_lt : ((n : ℚ) - 1) * x < 1 := (lt_div_iff₀ hx0).mp hn_lt
      have hnx_sub_lt : (n : ℚ) * x - 1 < x := by
        rw [sub_mul, one_mul] at hmul_lt
        exact sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact sub_lt_iff_lt_add.mp hmul_lt)
      have hn_rem_eq : (n : ℚ) * rem = (n : ℚ) * x - 1 := by
        dsimp only [rem]
        rw [mul_sub, mul_one_div_cancel hn_pos.ne']
      have hn_rem_lt_x : (n : ℚ) * rem < x := by rwa [hn_rem_eq]
      have hn_rem_lt1 : (n : ℚ) * rem < 1 := lt_trans hn_rem_lt_x hx1
      have hn_lt_inv : (n : ℚ) < 1 / rem := (lt_div_iff₀ hrem_pos).mpr hn_rem_lt1
      have hrem_lt1 : rem < 1 := lt_trans (lt_mul_of_one_lt_left hrem_pos hn_gt1) hn_rem_lt1
      have hrem_mem : rem ∈ Set.Ioo (0 : ℚ) 1 := ⟨hrem_pos, hrem_lt1⟩
      have hrem_lt_x : rem < x := sub_lt_self x (one_div_pos.mpr hn_pos)
      have hA' : ∀ m : ℕ, 1 / rem ≤ (m : ℚ) → m ∈ A \ {n} := by
        intro m hm
        refine ⟨hA m ?_, ?_⟩
        · have hinv_le : 1 / x ≤ 1 / rem := one_div_le_one_div_of_le hrem_pos (le_of_lt hrem_lt_x)
          exact le_trans hinv_le hm
        · intro hmn
          rw [Set.mem_singleton_iff] at hmn
          subst hmn
          exact absurd (lt_of_lt_of_le hn_lt_inv hm) (lt_irrefl _)
      have hnum_lt : rem.num.natAbs < k := by
        have hx_num_pos : 0 < x.num := Rat.num_pos.mpr hx0
        have hrem_num_pos : 0 < rem.num := Rat.num_pos.mpr hrem_pos
        have hx_den_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
        have hrem_den_pos : (0 : ℚ) < (rem.den : ℚ) := by exact_mod_cast rem.den_pos
        have hrat_eq : (rem.num : ℚ) / (rem.den : ℚ) =
            ((x.num * (n : ℤ) - (x.den : ℤ) : ℤ) : ℚ) / ((x.den * n : ℕ) : ℚ) := by
          calc (rem.num : ℚ) / (rem.den : ℚ)
              = rem := Rat.num_div_den rem
            _ = x - 1 / (n : ℚ) := rfl
            _ = (x.num : ℚ) / (x.den : ℚ) - 1 / (n : ℚ) := by rw [Rat.num_div_den x]
            _ = ((x.num : ℚ) * (n : ℚ) - (x.den : ℚ) * 1) / ((x.den : ℚ) * (n : ℚ)) :=
                div_sub_div _ _ hx_den_pos.ne' hn_pos.ne'
            _ = ((x.num * (n : ℤ) - (x.den : ℤ) : ℤ) : ℚ) / ((x.den * n : ℕ) : ℚ) := by
                rw [mul_one]
                push_cast
                rfl
        have hcross_q : (rem.num : ℚ) * ((x.den * n : ℕ) : ℚ) =
            ((x.num * (n : ℤ) - (x.den : ℤ) : ℤ) : ℚ) * (rem.den : ℚ) := by
          have hdn_pos : (0 : ℚ) < ((x.den * n : ℕ) : ℚ) := by
            rw [Nat.cast_mul]
            exact mul_pos hx_den_pos hn_pos
          exact (div_eq_div_iff hrem_den_pos.ne' hdn_pos.ne').mp hrat_eq
        have hcross_z : rem.num * ((x.den * n : ℕ) : ℤ) =
            (x.num * (n : ℤ) - (x.den : ℤ)) * (rem.den : ℤ) := by
          exact_mod_cast hcross_q
        have hb_pos_z : 0 < x.num * (n : ℤ) - (x.den : ℤ) := by
          have hlhs : 0 < rem.num * ((x.den * n : ℕ) : ℤ) := by
            apply mul_pos hrem_num_pos
            have : 0 < x.den * n := Nat.mul_pos x.den_pos (by omega)
            exact_mod_cast this
          rw [hcross_z] at hlhs
          have hrd : (0 : ℤ) < (rem.den : ℤ) := by exact_mod_cast rem.den_pos
          exact pos_of_mul_pos_left hlhs (le_of_lt hrd)
        have hb_lt_xnum_z : x.num * (n : ℤ) - (x.den : ℤ) < x.num := by
          have hx_mul_den : x * (x.den : ℚ) = (x.num : ℚ) := by
            calc x * (x.den : ℚ)
                = (x.num : ℚ) / (x.den : ℚ) * (x.den : ℚ) := by rw [Rat.num_div_den x]
              _ = (x.num : ℚ) := div_mul_cancel₀ _ hx_den_pos.ne'
          have hq : ((x.num * (n : ℤ) - (x.den : ℤ) : ℤ) : ℚ) < (x.num : ℚ) := by
            have h1 := mul_lt_mul_of_pos_right hnx_sub_lt hx_den_pos
            rw [sub_mul, one_mul, mul_assoc, hx_mul_den, mul_comm (n : ℚ) (x.num : ℚ)] at h1
            push_cast
            exact h1
          exact_mod_cast hq
        have hcross_nat : rem.num.natAbs * (x.den * n) =
            (x.num * (n : ℤ) - (x.den : ℤ)).natAbs * rem.den := by
          have h1 := congrArg Int.natAbs hcross_z
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
          exact h1
        have hdvd : rem.num.natAbs ∣ (x.num * (n : ℤ) - (x.den : ℤ)).natAbs := by
          have hdvd_mul : rem.num.natAbs ∣ (x.num * (n : ℤ) - (x.den : ℤ)).natAbs * rem.den :=
            ⟨x.den * n, hcross_nat.symm⟩
          exact rem.reduced.dvd_of_dvd_mul_right hdvd_mul
        have hb_pos_nat : 0 < (x.num * (n : ℤ) - (x.den : ℤ)).natAbs := by omega
        have hle_b : rem.num.natAbs ≤ (x.num * (n : ℤ) - (x.den : ℤ)).natAbs :=
          Nat.le_of_dvd hb_pos_nat hdvd
        omega
      obtain ⟨T, hT⟩ := ih rem.num.natAbs hnum_lt rem (A \ {n}) rfl hrem_mem hA'
      refine ⟨T + 1, fun t ht => ?_⟩
      cases t with
      | zero => omega
      | succ t' =>
        simp only [greedyUnitFractionRem, not_le.mpr hx0, ↓reduceIte]
        exact hT t' (by omega)

theorem erdos_282.variants.fibonacci {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    greedyUnitFractionRem .univ x =ᶠ[atTop] 0 := by
  obtain ⟨T, hT⟩ := greedyUnitFractionRem_eventually_zero x.num.natAbs x .univ rfl hx (fun _ _ => trivial)
  exact Filter.eventually_atTop.mpr ⟨T, hT⟩

#print axioms Erdos282.erdos_282.variants.fibonacci

end Erdos282
