import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upstream `google-deepmind/formal-conjectures` OEIS Hanna Exponential Series Test Proofs

## What this file proves
Proves all 30 `@[category test, AMS 11]` initial-value theorems (`a_0`..`a_4`) across six
upstream `google-deepmind/formal-conjectures` files using their verbatim upstream definitions
(`hannaLog`, `hannaExp`, `a`) and standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`):
- `FormalConjectures/OEIS/181076.lean` (`OeisA181076.a_0`..`a_4`: 1, 1, 2, 5, 20)
- `FormalConjectures/OEIS/181078.lean` (`OeisA181078.a_0`..`a_4`: 1, 1, 2, 5, 29)
- `FormalConjectures/OEIS/181082.lean` (`OeisA181082.a_0`..`a_4`: 1, 1, 2, 6, 34)
- `FormalConjectures/OEIS/181084.lean` (`OeisA181084.a_0`..`a_4`: 1, 1, 2, 10, 92)
- `FormalConjectures/OEIS/183128.lean` (`OeisA183128.a_0`..`a_4`: 1, 1, 2, 5, 131)
- `FormalConjectures/OEIS/183129.lean` (`OeisA183129.a_0`..`a_4`: 1, 1, 2, 5, 374)

In particular, all 24 `a_1`..`a_4` theorems currently have no open upstream PR on
`google-deepmind/formal-conjectures` (open PRs #8709 and #8713 only cover `a_0`).

## What this file does NOT prove
Does NOT prove the all-`m` integrality conjectures `conjecture (m : ℕ) : ∃ z : ℤ, a m = z`
(which are already linked to external Palomar proofs in upstream `formal-conjectures`).
Finite test evaluations `a_0`..`a_4` verify the upstream formal definitions at `m = 0..4` only.
-/

namespace FormalConjecturesHannaShared

open PowerSeries

private lemma constantCoeff_hannaLog (f : ℕ → ℕ → ℤ) :
    constantCoeff (mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n) = 0 := by
  simp

private lemma coeff_pow_eq_zero_of_lt {b : ℚ⟦X⟧} (hb0 : constantCoeff b = 0) :
    ∀ {d e : ℕ}, e < d → coeff e (b ^ d) = 0
  | 0, _, h => by omega
  | d + 1, e, h => by
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rcases Nat.eq_zero_or_pos x.2 with h2 | h2
    · rw [h2, coeff_zero_eq_constantCoeff, hb0, mul_zero]
    · have hx1 : x.1 < d := by
        have hsum := Finset.mem_antidiagonal.mp hx
        omega
      rw [coeff_pow_eq_zero_of_lt hb0 hx1, zero_mul]

lemma coeff_subst_exp_eq_sum {b : ℚ⟦X⟧} (hb0 : constantCoeff b = 0) (e : ℕ) :
    coeff e (subst b (exp ℚ)) =
      ∑ d ∈ Finset.range (e + 1), (1 / (d.factorial : ℚ)) * coeff e (b ^ d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hb0) (exp ℚ) e]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (e + 1))]
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp [coeff_exp]
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_iff.mpr (Nat.le_of_not_lt fun hlt =>
      hd (by simp [coeff_pow_eq_zero_of_lt hb0 hlt]))

lemma coeff_subst_exp_0 {b : ℚ⟦X⟧} (hb0 : constantCoeff b = 0) :
    coeff 0 (subst b (exp ℚ)) = 1 := by
  rw [coeff_subst_exp_eq_sum hb0 0]
  simp

lemma coeff_subst_exp_1 {b : ℚ⟦X⟧} (hb0 : constantCoeff b = 0) :
    coeff 1 (subst b (exp ℚ)) = coeff 1 b := by
  rw [coeff_subst_exp_eq_sum hb0 1]
  simp [Finset.sum_range_succ]

lemma coeff_subst_exp_2 {b : ℚ⟦X⟧} (hb0 : constantCoeff b = 0) :
    coeff 2 (subst b (exp ℚ)) = coeff 2 b + (1 / 2 : ℚ) * (coeff 1 b) ^ 2 := by
  rw [coeff_subst_exp_eq_sum hb0 2]
  simp [Finset.sum_range_succ, pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, hb0]

lemma coeff_subst_exp_3 {b : ℚ⟦X⟧} (hb0 : constantCoeff b = 0) :
    coeff 3 (subst b (exp ℚ)) =
      coeff 3 b + coeff 1 b * coeff 2 b + (1 / 6 : ℚ) * (coeff 1 b) ^ 3 := by
  rw [coeff_subst_exp_eq_sum hb0 3]
  simp [Finset.sum_range_succ, pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, hb0,
    Nat.factorial]
  ring

lemma coeff_subst_exp_4 {b : ℚ⟦X⟧} (hb0 : constantCoeff b = 0) :
    coeff 4 (subst b (exp ℚ)) =
      coeff 4 b + coeff 1 b * coeff 3 b + (1 / 2 : ℚ) * (coeff 2 b) ^ 2 +
        (1 / 2 : ℚ) * (coeff 1 b) ^ 2 * coeff 2 b + (1 / 24 : ℚ) * (coeff 1 b) ^ 4 := by
  rw [coeff_subst_exp_eq_sum hb0 4]
  simp [Finset.sum_range_succ, pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_succ, hb0,
    Nat.factorial]
  ring

end FormalConjecturesHannaShared

namespace OeisA181076
open PowerSeries FormalConjecturesHannaShared

noncomputable def hannaLog (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n

noncomputable def hannaExp (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ := subst (hannaLog f) (exp ℚ)

noncomputable def a (m : ℕ) : ℚ :=
  coeff m (hannaExp fun n k => ((n + k - 1).choose k : ℤ) ^ n)

theorem a_0 : a 0 = 1 := coeff_subst_exp_0 (by simp [hannaLog])
theorem a_1 : a 1 = 1 := by
  rw [a, hannaExp, coeff_subst_exp_1 (by simp [hannaLog]), hannaLog, coeff_mk]
  norm_num [Finset.Icc_self]
theorem a_2 : a 2 = 2 := by
  rw [a, hannaExp, coeff_subst_exp_2 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_3 : a 3 = 5 := by
  rw [a, hannaExp, coeff_subst_exp_3 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_4 : a 4 = 20 := by
  rw [a, hannaExp, coeff_subst_exp_4 (by simp [hannaLog]), hannaLog,
    coeff_mk, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]

#print axioms a_0
#print axioms a_1
#print axioms a_2
#print axioms a_3
#print axioms a_4
end OeisA181076

namespace OeisA181078
open PowerSeries FormalConjecturesHannaShared

noncomputable def hannaLog (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n

noncomputable def hannaExp (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ := subst (hannaLog f) (exp ℚ)

noncomputable def a (m : ℕ) : ℚ :=
  coeff m (hannaExp fun n k => ((n + k - 1).choose k : ℤ) ^ (n + k - 1))

theorem a_0 : a 0 = 1 := coeff_subst_exp_0 (by simp [hannaLog])
theorem a_1 : a 1 = 1 := by
  rw [a, hannaExp, coeff_subst_exp_1 (by simp [hannaLog]), hannaLog, coeff_mk]
  norm_num [Finset.Icc_self]
theorem a_2 : a 2 = 2 := by
  rw [a, hannaExp, coeff_subst_exp_2 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_3 : a 3 = 5 := by
  rw [a, hannaExp, coeff_subst_exp_3 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_4 : a 4 = 29 := by
  rw [a, hannaExp, coeff_subst_exp_4 (by simp [hannaLog]), hannaLog,
    coeff_mk, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]

#print axioms a_0
#print axioms a_1
#print axioms a_2
#print axioms a_3
#print axioms a_4
end OeisA181078

namespace OeisA181082
open PowerSeries FormalConjecturesHannaShared

noncomputable def hannaLog (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n

noncomputable def hannaExp (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ := subst (hannaLog f) (exp ℚ)

noncomputable def a (m : ℕ) : ℚ :=
  coeff m (hannaExp fun n k => if k ≤ n then (n.choose k : ℤ) ^ (n + k) else 0)

theorem a_0 : a 0 = 1 := coeff_subst_exp_0 (by simp [hannaLog])
theorem a_1 : a 1 = 1 := by
  rw [a, hannaExp, coeff_subst_exp_1 (by simp [hannaLog]), hannaLog, coeff_mk]
  norm_num [Finset.Icc_self]
theorem a_2 : a 2 = 2 := by
  rw [a, hannaExp, coeff_subst_exp_2 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_3 : a 3 = 6 := by
  rw [a, hannaExp, coeff_subst_exp_3 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_4 : a 4 = 34 := by
  rw [a, hannaExp, coeff_subst_exp_4 (by simp [hannaLog]), hannaLog,
    coeff_mk, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]

#print axioms a_0
#print axioms a_1
#print axioms a_2
#print axioms a_3
#print axioms a_4
end OeisA181082

namespace OeisA181084
open PowerSeries FormalConjecturesHannaShared

noncomputable def hannaLog (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n

noncomputable def hannaExp (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ := subst (hannaLog f) (exp ℚ)

noncomputable def a (m : ℕ) : ℚ :=
  coeff m (hannaExp fun n k => if k ≤ n then (n.choose k : ℤ) ^ (n + k + 1) else 0)

theorem a_0 : a 0 = 1 := coeff_subst_exp_0 (by simp [hannaLog])
theorem a_1 : a 1 = 1 := by
  rw [a, hannaExp, coeff_subst_exp_1 (by simp [hannaLog]), hannaLog, coeff_mk]
  norm_num [Finset.Icc_self]
theorem a_2 : a 2 = 2 := by
  rw [a, hannaExp, coeff_subst_exp_2 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_3 : a 3 = 10 := by
  rw [a, hannaExp, coeff_subst_exp_3 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_4 : a 4 = 92 := by
  rw [a, hannaExp, coeff_subst_exp_4 (by simp [hannaLog]), hannaLog,
    coeff_mk, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]

#print axioms a_0
#print axioms a_1
#print axioms a_2
#print axioms a_3
#print axioms a_4
end OeisA181084

namespace OeisA183128
open PowerSeries FormalConjecturesHannaShared

noncomputable def hannaLog (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n

noncomputable def hannaExp (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ := subst (hannaLog f) (exp ℚ)

noncomputable def a (m : ℕ) : ℚ :=
  coeff m (hannaExp fun n k => ((n + k - 1).choose k : ℤ) ^ (k ^ 2 + 1))

theorem a_0 : a 0 = 1 := coeff_subst_exp_0 (by simp [hannaLog])
theorem a_1 : a 1 = 1 := by
  rw [a, hannaExp, coeff_subst_exp_1 (by simp [hannaLog]), hannaLog, coeff_mk]
  norm_num [Finset.Icc_self]
theorem a_2 : a 2 = 2 := by
  rw [a, hannaExp, coeff_subst_exp_2 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_3 : a 3 = 5 := by
  rw [a, hannaExp, coeff_subst_exp_3 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_4 : a 4 = 131 := by
  rw [a, hannaExp, coeff_subst_exp_4 (by simp [hannaLog]), hannaLog,
    coeff_mk, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]

#print axioms a_0
#print axioms a_1
#print axioms a_2
#print axioms a_3
#print axioms a_4
end OeisA183128

namespace OeisA183129
open PowerSeries FormalConjecturesHannaShared

noncomputable def hannaLog (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n

noncomputable def hannaExp (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ := subst (hannaLog f) (exp ℚ)

noncomputable def a (m : ℕ) : ℚ :=
  coeff m (hannaExp fun n k => ((n + k - 1).choose k : ℤ) ^ (k ^ 2 + k))

theorem a_0 : a 0 = 1 := coeff_subst_exp_0 (by simp [hannaLog])
theorem a_1 : a 1 = 1 := by
  rw [a, hannaExp, coeff_subst_exp_1 (by simp [hannaLog]), hannaLog, coeff_mk]
  norm_num [Finset.Icc_self]
theorem a_2 : a 2 = 2 := by
  rw [a, hannaExp, coeff_subst_exp_2 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_3 : a 3 = 5 := by
  rw [a, hannaExp, coeff_subst_exp_3 (by simp [hannaLog]), hannaLog, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]
theorem a_4 : a 4 = 374 := by
  rw [a, hannaExp, coeff_subst_exp_4 (by simp [hannaLog]), hannaLog,
    coeff_mk, coeff_mk, coeff_mk, coeff_mk]
  norm_num [Finset.sum_Icc_succ_top]

#print axioms a_0
#print axioms a_1
#print axioms a_2
#print axioms a_3
#print axioms a_4
end OeisA183129
