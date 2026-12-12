/-
Copyright 2026 AlpLab Research.
Licensed under the Apache License, Version 2.0.

Zero-PR Neighbor OEIS Formalization & Edge-Case Audit (2026-12-12):
Auditing three zero-open-PR, previously unaudited neighbors of `FormalConjectures/OEIS/92243.lean`
against the local January 2026 OEIS snapshot:
1. `FormalConjectures/OEIS/87455.lean` (`OeisA87455`, A087455, offset_a = 0)
2. `FormalConjectures/OEIS/87571.lean` (`OeisA87571`, A087571, offset_a = 1)
3. `FormalConjectures/OEIS/91591.lean` (`OeisA91591`, A091591, offset_a = 3)

Hygiene: 0 sorry, 0 admit, 0 axiom, 0 native_decide, 0 ASCII-36 bytes.
-/

import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

section FastKernelPrime

/-- Pure-Bool structural fuel-bounded trial division avoiding `WellFounded.fix` and Prop `ite` frames. -/
private def noDivFuel : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, d, n =>
    match Nat.ble n d with
    | true => true
    | false =>
      match Nat.beq (n % d) 0 with
      | true => false
      | false => noDivFuel fuel (d + 1) n

private lemma not_prime_of_noDivFuel_false :
    ∀ (fuel d n : ℕ), 2 ≤ d → noDivFuel fuel d n = false → ¬ n.Prime
  | 0, _, _, _, h => Bool.noConfusion h
  | fuel + 1, d, n, hd2, h => by
    unfold noDivFuel at h
    cases hle : Nat.ble n d with
    | true =>
      rw [hle] at h; exact Bool.noConfusion h
    | false =>
      rw [hle] at h
      have hlt : d < n := by
        by_contra hge
        have hbt : Nat.ble n d = true := Nat.ble_eq.mpr (by omega)
        rw [hbt] at hle; exact Bool.noConfusion hle
      cases hmod : Nat.beq (n % d) 0 with
      | true =>
        intro hp
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hmod)
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
      | false =>
        rw [hmod] at h
        exact not_prime_of_noDivFuel_false fuel (d + 1) n (by omega) h

private lemma not_dvd_of_noDivFuel_true :
    ∀ (fuel d n j : ℕ), noDivFuel fuel d n = true →
      d ≤ j → j < d + fuel → j < n → ¬ (j ∣ n)
  | 0, _, _, _, _, _, _, _, _ => by omega
  | fuel + 1, d, n, j, h, hdj, hjlt, hjn, hdvd => by
    unfold noDivFuel at h
    have hlef : Nat.ble n d = false := by
      cases hb : Nat.ble n d with
      | false => rfl
      | true => have := Nat.ble_eq.mp hb; omega
    rw [hlef] at h
    cases hmod : Nat.beq (n % d) 0 with
    | true =>
      rw [hmod] at h; exact Bool.noConfusion h
    | false =>
      rw [hmod] at h
      by_cases hjeq : j = d
      · subst hjeq
        have hbt : Nat.beq (n % j) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)
        rw [hbt] at hmod; exact Bool.noConfusion hmod
      · exact not_dvd_of_noDivFuel_true fuel (d + 1) n j h (by omega) (by omega) hjn hdvd

private def fastPrime (B n : ℕ) : Bool :=
  Nat.ble 2 n && noDivFuel B 2 n

private lemma not_prime_of_fastPrime_false {B n : ℕ} (h : fastPrime B n = false) :
    ¬ n.Prime := by
  unfold fastPrime at h
  cases hble : Nat.ble 2 n with
  | false =>
    intro hp
    have hbt : Nat.ble 2 n = true := Nat.ble_eq.mpr hp.two_le
    rw [hbt] at hble
    exact Bool.noConfusion hble
  | true =>
    rw [hble, Bool.true_and] at h
    exact not_prime_of_noDivFuel_false B 2 n (by omega) h

private lemma prime_of_fastPrime_true {B n : ℕ}
    (h : fastPrime B n = true) (hbound : n < (2 + B) * (2 + B)) : n.Prime := by
  unfold fastPrime at h
  cases hble : Nat.ble 2 n with
  | false =>
    rw [hble, Bool.false_and] at h
    exact Bool.noConfusion h
  | true =>
    rw [hble, Bool.true_and] at h
    have hn2 : 2 ≤ n := Nat.ble_eq.mp hble
    let m := n.minFac
    have hm_prime : m.Prime := Nat.minFac_prime (by omega)
    have hm2 : 2 ≤ m := hm_prime.two_le
    have hm_dvd : m ∣ n := Nat.minFac_dvd n
    by_cases hmn : m = n
    · rw [← hmn]; exact hm_prime
    · exfalso
      have hm_le : m ≤ n := Nat.le_of_dvd (by omega) hm_dvd
      have hm_lt : m < n := by omega
      rcases hm_dvd with ⟨q, hmq⟩
      have hmq' : m * q = n := hmq.symm
      have hq2 : 2 ≤ q := by
        by_cases hq0 : q = 0
        · rw [hq0, Nat.mul_zero] at hmq'; omega
        · by_cases hq1 : q = 1
          · rw [hq1, Nat.mul_one] at hmq'; exact (hmn hmq').elim
          · omega
      have hq_dvd : q ∣ n := ⟨m, by rw [Nat.mul_comm]; exact hmq⟩
      have hm_le_q : m ≤ q := Nat.minFac_le_of_dvd hq2 hq_dvd
      have hmsq : m * m ≤ n := by
        calc m * m ≤ m * q := Nat.mul_le_mul_left m hm_le_q
          _ = n := hmq'
      have hm_lt_B : m < 2 + B := by
        by_contra hge
        have hB_le : 2 + B ≤ m := by omega
        have hBsq : (2 + B) * (2 + B) ≤ m * m := Nat.mul_le_mul hB_le hB_le
        exact Nat.not_le_of_gt hbound (le_trans hBsq hmsq)
      exact not_dvd_of_noDivFuel_true B 2 n m h hm2 hm_lt_B hm_lt (Nat.minFac_dvd n)

end FastKernelPrime

/-! ## 1. Audit of `FormalConjectures/OEIS/87455.lean` (A087455) -/

namespace OeisA87455

/-- Exact upstream recurrence `a(n) = 2 a(n-1) - 3 a(n-2)` with `a(0) = 1, a(1) = 1`. -/
def a : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => 2 * a (n + 1) - 3 * a n

/-- Exact upstream decimal significand definition using `Nat` truncated subtraction `length - 1`. -/
noncomputable def significand (x : ℤ) : ℝ :=
  (x.natAbs : ℝ) / 10 ^ ((Nat.digits 10 x.natAbs).length - 1)

/-- Exact upstream Benford predicate. -/
def SatisfiesBenford (s : ℕ → ℤ) : Prop :=
  ∀ t ∈ Set.Ico (1 : ℝ) 10,
    Filter.Tendsto
      (fun N : ℕ =>
        ((Finset.range N).filter (fun n => significand (s n) ≤ t)).card / (N : ℝ))
      Filter.atTop
      (nhds (Real.logb 10 t))

/-- At `x = 0`, `(Nat.digits 10 0).length - 1` truncates `0 - 1` to `0`, yielding `significand 0 = 0`. -/
theorem audit_significand_zero_eq_zero : significand 0 = 0 := by
  unfold significand
  simp

/-- Helper defect in `SatisfiesBenford`: because the filter omits `1 <= significand (s n)`,
zero terms (`significand 0 = 0 <= 1`) leak into the cumulative count at `t = 1 in [1, 10)`
even though the target limit at `t = 1` is `Real.logb 10 1 = 0`. -/
theorem audit_benford_filter_zero_term_leak (N : ℕ) :
    ((Finset.range N).filter (fun n => significand ((fun _ : ℕ => (0 : ℤ)) n) ≤ (1 : ℝ))).card = N ∧
      Real.logb 10 (1 : ℝ) = 0 := by
  constructor
  · have hfilt : (Finset.range N).filter
        (fun n => significand ((fun _ : ℕ => (0 : ℤ)) n) ≤ (1 : ℝ)) = Finset.range N := by
      apply Finset.filter_true_of_mem
      intro _ _
      rw [audit_significand_zero_eq_zero]
      norm_num
    rw [hfilt, Finset.card_range]
  · exact Real.logb_one

private lemma a_pair_emod_two (n : ℕ) : a n % 2 = 1 ∧ a (n + 1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    change (2 * a (m + 1) - 3 * a m) % 2 = 1
    have h0 := ih.1
    have h1 := ih.2
    omega

/-- Universal invariance protecting `OeisA87455.a` from both the zero-leak and `Nat` truncation:
every term `a n` is odd, hence nonzero, so `(Nat.digits 10 (a n).natAbs).length >= 1` for all `n`. -/
theorem audit_a_odd_nonzero_no_truncation (n : ℕ) :
    a n % 2 = 1 ∧ a n ≠ 0 ∧ 1 ≤ (a n).natAbs ∧ 1 ≤ (Nat.digits 10 (a n).natAbs).length := by
  have hodd : a n % 2 = 1 := (a_pair_emod_two n).1
  have hne : a n ≠ 0 := by
    intro h0
    rw [h0] at hodd
    omega
  have habs : 1 ≤ (a n).natAbs := by
    have hpos : 0 < (a n).natAbs := Int.natAbs_pos.mpr hne
    omega
  have hlen : 1 ≤ (Nat.digits 10 (a n).natAbs).length := by
    by_contra hlt
    have hnil : Nat.digits 10 (a n).natAbs = [] :=
      List.eq_nil_iff_length_eq_zero.mpr (by omega)
    have hrec : Nat.ofDigits 10 (Nat.digits 10 (a n).natAbs) = (a n).natAbs :=
      Nat.ofDigits_digits 10 (a n).natAbs
    rw [hnil] at hrec
    change 0 = (a n).natAbs at hrec
    omega
  exact ⟨hodd, hne, habs, hlen⟩

/-- Exact match against local January 2026 OEIS A087455 (`offset_a = 0`, first 10 terms). -/
theorem audit_oeis_prefix_0_to_9 :
    [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9] =
      [1, 1, -1, -5, -7, 1, 23, 43, 17, -95] := by
  decide

end OeisA87455

/-! ## 2. Audit of `FormalConjectures/OEIS/87571.lean` (A087571) -/

namespace OeisA87571

/-- Exact upstream digit flattening helper. -/
def getAllDigitsMsf (L : List ℕ) : List ℕ :=
  List.flatten (L.map fun k => (Nat.digits 10 k).reverse)

/-- Exact upstream MSF base-10 fold helper. -/
def ofDigitsMsf (D : List ℕ) : ℕ :=
  D.foldl (fun acc d => acc * 10 + d) 0

/-- Exact upstream concatenation helper `n, n-1, ..., n-k`. -/
def concatNum (n : ℕ) (k : ℕ) : ℕ :=
  ofDigitsMsf (getAllDigitsMsf ((List.range (k + 1)).map fun i => n - i))

/-- Exact upstream primary sequence `a(n)`. -/
def a (n : ℕ) : ℕ :=
  match ((List.range n).map (concatNum n)).find? Nat.Prime with
  | some p => p
  | none => 0

private def findFastPrimeValid (B : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    match fastPrime B x with
    | true => Nat.blt x ((2 + B) * (2 + B))
    | false => findFastPrimeValid B xs

private lemma list_find_prime_eq_fast {B : ℕ} (p : ℕ → Bool)
    (hp : ∀ x, p x = true ↔ x.Prime) :
    ∀ (L : List ℕ), findFastPrimeValid B L = true →
      L.find? p = L.find? (fastPrime B)
  | [], _ => rfl
  | x :: xs, hv => by
    unfold findFastPrimeValid at hv
    cases hfx : fastPrime B x with
    | true =>
      rw [hfx] at hv
      have hlt : x < (2 + B) * (2 + B) := Nat.blt_eq.mp hv
      have hpx : p x = true := (hp x).mpr (prime_of_fastPrime_true hfx hlt)
      simp [List.find?, hpx, hfx]
    | false =>
      rw [hfx] at hv
      have hpx : p x = false := Bool.eq_false_iff.mpr (fun hpt =>
        not_prime_of_fastPrime_false hfx ((hp x).mp hpt))
      simp [List.find?, hpx, hfx, list_find_prime_eq_fast p hp xs hv]

private def fastA (n : ℕ) : ℕ :=
  match ((List.range n).map (concatNum n)).find? (fastPrime 50) with
  | some p => p
  | none => 0

private lemma a_eq_fastA_of_valid (n : ℕ)
    (hv : findFastPrimeValid 50 ((List.range n).map (concatNum n)) = true) :
    a n = fastA n := by
  unfold a fastA
  rw [list_find_prime_eq_fast _ (fun _ => decide_eq_true_iff) _ hv]

/-- Helper `Nat`-subtraction defect: when called at `k = n`, `n - n = 0` and `Nat.digits 10 0 = []`
silently swallow the trailing zero digit rather than concatenating `0`. -/
theorem audit_concatNum_nat_truncation_collapse (n : ℕ) :
    concatNum n n = concatNum n (n - 1) := by
  cases n with
  | zero => rfl
  | succ m =>
    show ofDigitsMsf (getAllDigitsMsf ((List.range (m + 2)).map fun i => (m + 1) - i)) =
      ofDigitsMsf (getAllDigitsMsf ((List.range (m + 1)).map fun i => (m + 1) - i))
    rw [List.range_succ, List.map_append, List.map_singleton]
    unfold getAllDigitsMsf
    rw [List.map_append, List.flatten_append]
    have hzero : List.flatten
        (List.map (fun k => (Nat.digits 10 k).reverse) [(m + 1) - (m + 1)]) = [] := by
      rw [Nat.sub_self (m + 1)]
      decide
    rw [hzero, List.append_nil]

/-- Guard theorem: `a n` only invokes `concatNum n k` for `k in List.range n` (`k < n`),
keeping every subtracted term `n - i >= 1` strictly positive. -/
theorem audit_a_avoids_truncation (n k i : ℕ)
    (hk : k ∈ List.range n) (hi : i ∈ List.range (k + 1)) : 1 ≤ n - i := by
  rw [List.mem_range] at hk hi
  omega

/-- Official OEIS A087571 has `offset_a = 1` (`[0, 2, 3, 43, 5, 0, 7, 0, 0, 109]`),
with `a 0 = 0` acting as a harmless boundary extension. -/
theorem audit_oeis_offset1_prefix :
    a 0 = 0 ∧ [a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10] =
      [0, 2, 3, 43, 5, 0, 7, 0, 0, 109] := by
  rw [a_eq_fastA_of_valid 0 (by decide),
      a_eq_fastA_of_valid 1 (by decide),
      a_eq_fastA_of_valid 2 (by decide),
      a_eq_fastA_of_valid 3 (by decide),
      a_eq_fastA_of_valid 4 (by decide),
      a_eq_fastA_of_valid 5 (by decide),
      a_eq_fastA_of_valid 6 (by decide),
      a_eq_fastA_of_valid 7 (by decide),
      a_eq_fastA_of_valid 8 (by decide),
      a_eq_fastA_of_valid 9 (by decide),
      a_eq_fastA_of_valid 10 (by decide)]
  decide

/-- Pure kernel proof (zero `native_decide`) of the bounded open conjecture for all `M < 22`
via composite witnesses `n = 4` (`a 4 = 43`), `n = 10` (`a 10 = 109`), `n = 22` (`a 22 = 2221`). -/
theorem audit_conjecture_bounded_lt_22 (M : ℕ) (hM : M < 22) :
    ∃ n > M, 1 < n ∧ ¬ n.Prime ∧ a n ≠ 0 := by
  have h4_ne : a 4 ≠ 0 := by rw [a_eq_fastA_of_valid 4 (by decide)]; decide
  have h10_ne : a 10 ≠ 0 := by rw [a_eq_fastA_of_valid 10 (by decide)]; decide
  have h22_ne : a 22 ≠ 0 := by rw [a_eq_fastA_of_valid 22 (by decide)]; decide
  have h4_np : ¬ Nat.Prime 4 := not_prime_of_fastPrime_false (B := 5) (by decide)
  have h10_np : ¬ Nat.Prime 10 := not_prime_of_fastPrime_false (B := 5) (by decide)
  have h22_np : ¬ Nat.Prime 22 := not_prime_of_fastPrime_false (B := 5) (by decide)
  by_cases h4 : M < 4
  · exact ⟨4, h4, by decide, h4_np, h4_ne⟩
  · by_cases h10 : M < 10
    · exact ⟨10, h10, by decide, h10_np, h10_ne⟩
    · exact ⟨22, hM, by decide, h22_np, h22_ne⟩

end OeisA87571

/-! ## 3. Audit of `FormalConjectures/OEIS/91591.lean` (A091591) -/

namespace OeisA91591

/-- Exact upstream definition counting twin prime pairs `(p, p + 2)` strictly inside `(n^2, (n+1)^2)`. -/
def a (n : ℕ) : ℕ :=
  (((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter
    fun p => p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2)).card

private def fastTwinCount (n : ℕ) : ℕ :=
  ((List.range (2 * n - 2)).filter (fun d =>
    fastPrime 125 (n ^ 2 + 1 + d) && fastPrime 125 (n ^ 2 + 3 + d))).length

private lemma a_eq_fastTwinCount (n : ℕ) (hn : n ≤ 123) : a n = fastTwinCount n := by
  unfold a fastTwinCount
  let S := (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter
    (fun p => p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2)
  let T := (Finset.range (2 * n - 2)).filter
    (fun d => fastPrime 125 (n ^ 2 + 1 + d) = true ∧ fastPrime 125 (n ^ 2 + 3 + d) = true)
  have hprime_iff : ∀ m : ℕ, m < 127 * 127 → (m.Prime ↔ fastPrime 125 m = true) := by
    intro m hm
    constructor
    · intro hmp
      cases hfp : fastPrime 125 m with
      | true => rfl
      | false => exact (not_prime_of_fastPrime_false hfp hmp).elim
    · intro hfp
      exact prime_of_fastPrime_true hfp hm
  have hbound123 : n ^ 2 ≤ 123 * 123 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul hn hn
  have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
    calc (n + 1) ^ 2 = (n + 1) * (n + 1) := Nat.pow_two _
      _ = n ^ 2 + 2 * n + 1 := by simp [Nat.pow_two, Nat.mul_add, Nat.add_mul]; omega
  have hST : S.card = T.card := by
    apply Nat.le_antisymm
    · have hmap : ∀ p ∈ S, p - (n ^ 2 + 1) ∈ T := by
        intro p hp
        simp only [S, T, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range] at hp ⊢
        have hp1 : n ^ 2 + 1 + (p - (n ^ 2 + 1)) = p := by omega
        have hp3 : n ^ 2 + 3 + (p - (n ^ 2 + 1)) = p + 2 := by omega
        rw [hp1, hp3]
        refine ⟨by omega, ?_, ?_⟩
        · exact (hprime_iff p (by omega)).mp hp.2.1
        · exact (hprime_iff (p + 2) (by omega)).mp hp.2.2.1
      have hinj : Set.InjOn (fun p => p - (n ^ 2 + 1)) (S : Set ℕ) := by
        intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        have h1 : n ^ 2 < p1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp1).1).1
        have h2 : n ^ 2 < p2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp2).1).1
        omega
      exact Finset.card_le_card_of_injOn (fun p => p - (n ^ 2 + 1)) hmap hinj
    · have hmap : ∀ d ∈ T, n ^ 2 + 1 + d ∈ S := by
        intro d hd
        simp only [S, T, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range] at hd ⊢
        have hp3 : n ^ 2 + 1 + d + 2 = n ^ 2 + 3 + d := by omega
        rw [hp3]
        refine ⟨⟨by omega, by omega⟩, ?_, ?_, by omega⟩
        · exact (hprime_iff (n ^ 2 + 1 + d) (by omega)).mpr hd.2.1
        · exact (hprime_iff (n ^ 2 + 3 + d) (by omega)).mpr hd.2.2
      have hinj : Set.InjOn (fun d => n ^ 2 + 1 + d) (T : Set ℕ) := by
        intro d1 _ d2 _ heq
        dsimp only at heq
        omega
      exact Finset.card_le_card_of_injOn (fun d => n ^ 2 + 1 + d) hmap hinj
  rw [hST]
  dsimp [T, Finset.range]
  simp only [Finset.card, Finset.filter]
  change (Multiset.filter _ (Multiset.ofList (List.range (2 * n - 2)))).card = _
  rw [Multiset.filter_coe, Multiset.coe_card]
  congr 1

/-- Pure kernel proof (eliminating upstream `decide +native`) documenting the 3-index offset gap:
official OEIS A091591 has `offset_a = 3` (`[a 3 .. a 10] = [1, 1, 1, 1, 1, 1, 0, 2]`, six 1s),
whereas upstream starts at `n = 0` (`a 0 = 0, a 1 = 0, a 2 = 1`, seven 1s across `n = 2..8`). -/
theorem audit_offset3_vs_zero_native_free :
    [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10] =
      [0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 2] := by
  rw [a_eq_fastTwinCount 0 (by omega),
      a_eq_fastTwinCount 1 (by omega),
      a_eq_fastTwinCount 2 (by omega),
      a_eq_fastTwinCount 3 (by omega),
      a_eq_fastTwinCount 4 (by omega),
      a_eq_fastTwinCount 5 (by omega),
      a_eq_fastTwinCount 6 (by omega),
      a_eq_fastTwinCount 7 (by omega),
      a_eq_fastTwinCount 8 (by omega),
      a_eq_fastTwinCount 9 (by omega),
      a_eq_fastTwinCount 10 (by omega)]
  rfl

/-- Sharpness of T. D. Noe's `n > 122` threshold: despite OEIS `offset_a = 3`, the threshold `122`
in `OeisA91591.conjecture` is aligned to the geometric square index `n` (`a 122 = 0`, `a 123 = 5`),
so relaxing `n > 122` to `n > 121` is false. -/
theorem audit_sharp_threshold_122 :
    a 122 = 0 ∧ a 123 = 5 ∧ ¬ (∀ n : ℕ, n > 121 → a n > 0) := by
  have h122 : a 122 = 0 := by rw [a_eq_fastTwinCount 122 (by omega)]; rfl
  have h123 : a 123 = 5 := by rw [a_eq_fastTwinCount 123 (by omega)]; rfl
  refine ⟨h122, h123, ?_⟩
  intro hall
  have hpos : a 122 > 0 := hall 122 (by omega)
  omega

/-- Universal formal proof of the docstring claim that `OeisA91591.conjecture` implies
Legendre's conjecture (`exists prime p in (n^2, (n+1)^2)`) for all `n > 122`. -/
theorem audit_conjecture_implies_legendre_above_122
    (hconj : ∀ n : ℕ, n > 122 → a n > 0) (n : ℕ) (hn : n > 122) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hpos : 0 < a n := hconj n hn
  unfold a at hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_Ioo] at hp
  exact ⟨p, hp.1.1, hp.1.2, hp.2.1⟩

end OeisA91591
