import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos261

def Erdos261Prop (n : ℕ) : Prop := ∃ᵉ (t ≥ 2) (a : Fin t → ℕ), a.Injective ∧
  (1 ≤ a) ∧ n / (2 ^ n : ℚ) = ∑ k, (a k) / (2 ^ (a k) : ℚ)

theorem two_add_le_two_pow_succ (m : ℕ) : m + 2 ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    omega

theorem sum_Ioc_div_two_pow (n m : ℕ) :
    ∑ k ∈ Finset.Ioc n (n + m), (k : ℚ) / (2 ^ k : ℚ) =
      ((n : ℚ) + 2) / (2 ^ n : ℚ) - ((n : ℚ) + (m : ℚ) + 2) / (2 ^ (n + m) : ℚ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Nat.add_succ, Finset.sum_Ioc_succ_top (Nat.le_add_right n m), ih]
    have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
    have h2nm : (2 : ℚ) ^ (n + m) ≠ 0 := by positivity
    have hpow : (2 : ℚ) ^ (n + m + 1) = (2 : ℚ) ^ (n + m) * 2 := by rw [pow_succ]
    rw [hpow]
    push_cast
    field_simp
    ring

theorem erdos_261.variants.borwein_loring (m : ℕ) (hm : 0 < m) :
    let n := 2 ^ (m + 1) - m - 2
    n / (2 ^ n : ℚ) = ∑ k ∈ Finset.Ioc n (n + m), k / (2 ^ k : ℚ) := by
  have _ := hm
  intro n
  rw [sum_Ioc_div_two_pow n m]
  have hle : m + 2 ≤ 2 ^ (m + 1) := two_add_le_two_pow_succ m
  have hnm : n + m + 2 = 2 ^ (m + 1) := by
    dsimp [n]
    omega
  have hnm_rat : (n : ℚ) + (m : ℚ) + 2 = (2 : ℚ) ^ (m + 1) := by
    exact_mod_cast hnm
  rw [hnm_rat]
  have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
  have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
  have hpow1 : (2 : ℚ) ^ (m + 1) = 2 * (2 : ℚ) ^ m := by ring
  have hpow2 : (2 : ℚ) ^ (n + m) = (2 : ℚ) ^ n * (2 : ℚ) ^ m := by rw [pow_add]
  rw [hpow1, hpow2]
  field_simp
  ring

theorem sum_fin_shift_div_two_pow (n m : ℕ) :
    ∑ i : Fin m, ((n + 1 + (i : ℕ) : ℕ) : ℚ) / (2 ^ (n + 1 + (i : ℕ)) : ℚ) =
      ∑ k ∈ Finset.Ioc n (n + m), (k : ℚ) / (2 ^ k : ℚ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hrhs : n + (m + 1) = (n + m) + 1 := by omega
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, hrhs, Finset.sum_Ioc_succ_top (Nat.le_add_right n m)]
    have heq : n + 1 + m = n + m + 1 := by omega
    rw [heq]

theorem erdos_261.variants.borwein_loring_property (m : ℕ) (hm : 2 ≤ m) :
    Erdos261Prop (2 ^ (m + 1) - m - 2) := by
  let n := 2 ^ (m + 1) - m - 2
  refine ⟨m, hm, fun i => n + 1 + (i : ℕ), ?_, ?_, ?_⟩
  · intro i j hij
    ext
    dsimp at hij
    omega
  · intro i
    show 1 ≤ n + 1 + (i : ℕ)
    omega
  · rw [sum_fin_shift_div_two_pow n m]
    exact erdos_261.variants.borwein_loring m (by omega)

theorem borwein_seq_strictMono : StrictMono (fun k : ℕ => 2 ^ (k + 3) - (k + 2) - 2) := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  have hle : k + 4 ≤ 2 ^ (k + 3) := two_add_le_two_pow_succ (k + 2)
  have hpow : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by ring
  omega

theorem erdos_261.parts.i : {n : ℕ | 0 < n ∧ Erdos261Prop n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem borwein_seq_strictMono.injective (fun k => ?_)
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · have h0 : 0 < 2 ^ (0 + 3) - (0 + 2) - 2 := by decide
    exact lt_of_lt_of_le h0 (borwein_seq_strictMono.monotone (Nat.zero_le k))
  · simpa [Nat.add_assoc] using erdos_261.variants.borwein_loring_property (k + 2) (by omega)

end Erdos261
