/-!
# KONU-4-ONCU-ARGE-VITRIN :: IS-HATA-AV-01 (2026-12-13 UTC)
Target Repository: google-deepmind/formal-conjectures
Primary Buggy File: FormalConjecturesForMathlib/NumberTheory/PracticalNumbers.lean (L43-L44)
Downstream/Conflicting Files:
  - FormalConjecturesForMathlib/NumberTheory/AdditivelyComplete.lean (L41-L42, L55-L56)
  - FormalConjectures/OEIS/5153.lean (L36-L37)
  - FormalConjectures/OEIS/17666.lean (L61)
  - FormalConjectures/ErdosProblems/18.lean (L175, L182, L235, L278)

## What This File Proves (KANIT KURALLARI b)
1. Exact Pure-Init model of `Nat.IsPractical` as defined in `PracticalNumbers.lean` L43-L44:
   `def IsPractical (n : Nat) : Prop := ∀ m, m ≤ n → m ∈ subsetSums n.divisors`
   where `Nat.divisors 0 = ∅` (Mathlib `Nat.divisors_zero`) and `subsetSums ∅ = {0}`.
2. Machine-verified counterexample `n = 0` (`isPracticalBuggy_zero`, `not_isPracticalFixed_zero`,
   `buggy_not_iff_fixed_at_zero`, `exists_spurious_practical_number`): proves that the missing
   `0 < n` hypothesis makes `0` spuriously practical, contradicting the module docstring,
   OEIS A005153 (`1, 2, 4, 6, 8, 12, ...`), and `OeisA5153.A` in `OEIS/5153.lean`.
3. Universal equivalence on positive integers (`buggy_iff_fixed_of_pos`) and exact uniqueness
   of the discrepancy (`disagreement_iff_eq_zero`: `(IsPracticalBuggy n ∧ ¬ IsPracticalFixed n) ↔ n = 0`).
4. Finite kernel `decide` verification on the initial OEIS A005153 prefix `n = 1..6`.

## What This File Does NOT Prove
- Does NOT formalize Srinivasan-Stewart's prime-factorization characterization in Lean 4
  (verified independently in SymPy 1.13.3 across `n = 0..250` and Z3 SMT across `n = 0..40`).
- Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace HataAvFormalConjectures20261213

/-- Pure-Init counterpart of Mathlib `Nat.divisors n`: `[]` for `n = 0`,
    and positive divisors in `1..n` for `n > 0`. -/
def divisorsList (n : Nat) : List Nat :=
  if n = 0 then
    []
  else
    ((List.range n).map (fun k => k + 1)).filter (fun d => n % d == 0)

/-- Pure-Init counterpart of `subsetSums` from `AdditivelyComplete.lean`. -/
def subsetSumsList : List Nat → List Nat
  | [] => [0]
  | d :: ds =>
      let prev := subsetSumsList ds
      prev ++ prev.map (fun s => d + s)

/-- Exact model of BUGGY `Nat.IsPractical` (`PracticalNumbers.lean` L43-L44, missing `0 < n`). -/
def IsPracticalBuggy (n : Nat) : Prop :=
  ∀ m : Nat, m ≤ n → m ∈ subsetSumsList (divisorsList n)

/-- Proposed FIXED `Nat.IsPractical` matching OEIS A005153 and `OeisA5153.A`. -/
def IsPracticalFixed (n : Nat) : Prop :=
  0 < n ∧ ∀ m : Nat, m ≤ n → m ∈ subsetSumsList (divisorsList n)

theorem divisorsList_zero : divisorsList 0 = [] := rfl

theorem subsetSumsList_nil : subsetSumsList [] = [0] := rfl

/-- Counterexample Theorem 1: `0` is spuriously classified as practical by `PracticalNumbers.lean` L43-44. -/
theorem isPracticalBuggy_zero : IsPracticalBuggy 0 := by
  intro m hm
  have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
  subst hm0
  exact List.Mem.head []

/-- Counterexample Theorem 2: `0` is NOT practical under the true / OEIS A005153 definition. -/
theorem not_isPracticalFixed_zero : ¬ IsPracticalFixed 0 := by
  intro h
  exact Nat.lt_irrefl 0 h.1

/-- Contradiction Theorem 3: `IsPracticalBuggy 0` and `IsPracticalFixed 0` disagree at `n = 0`. -/
theorem buggy_not_iff_fixed_at_zero : ¬ (IsPracticalBuggy 0 ↔ IsPracticalFixed 0) := by
  intro hiff
  exact not_isPracticalFixed_zero (hiff.mp isPracticalBuggy_zero)

/-- Witness Theorem 4: Explicit natural number (`n = 0`) separating the buggy and fixed definitions. -/
theorem exists_spurious_practical_number :
    ∃ n : Nat, IsPracticalBuggy n ∧ ¬ IsPracticalFixed n :=
  ⟨0, isPracticalBuggy_zero, not_isPracticalFixed_zero⟩

/-- Preservation Theorem 5: On all positive integers (`0 < n`), both definitions agree identically. -/
theorem buggy_iff_fixed_of_pos (n : Nat) (hn : 0 < n) :
    IsPracticalBuggy n ↔ IsPracticalFixed n := by
  constructor
  · intro h
    exact ⟨hn, h⟩
  · intro h
    exact h.2

/-- Uniqueness Theorem 6: `n = 0` is the unique natural number where the buggy definition errs. -/
theorem disagreement_iff_eq_zero (n : Nat) :
    (IsPracticalBuggy n ∧ ¬ IsPracticalFixed n) ↔ n = 0 := by
  constructor
  · intro h
    cases n with
    | zero => rfl
    | succ k =>
        have hpos : 0 < Nat.succ k := Nat.zero_lt_succ k
        exact False.elim (h.2 ((buggy_iff_fixed_of_pos (Nat.succ k) hpos).mp h.1))
  · intro h0
    subst h0
    exact ⟨isPracticalBuggy_zero, not_isPracticalFixed_zero⟩

/-- Finite kernel `decide` checks on initial OEIS A005153 terms `{1, 2, 4, 6}` vs non-members `{3, 5}`. -/
theorem fixed_practical_one : IsPracticalFixed 1 := by
  refine ⟨Nat.zero_lt_one, ?_⟩
  intro m hm
  cases m with
  | zero => decide
  | succ k =>
      have hk0 : k = 0 := Nat.le_zero.mp (Nat.le_of_succ_le_succ hm)
      subst hk0
      decide

theorem fixed_practical_two : IsPracticalFixed 2 := by
  refine ⟨by decide, ?_⟩
  intro m hm
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 => omega

theorem fixed_not_practical_three : ¬ IsPracticalFixed 3 := by
  intro h
  have h2 : 2 ∈ subsetSumsList (divisorsList 3) := h.2 2 (by decide)
  revert h2
  decide

theorem fixed_practical_four : IsPracticalFixed 4 := by
  refine ⟨by decide, ?_⟩
  intro m hm
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | k + 5 => omega

theorem fixed_not_practical_five : ¬ IsPracticalFixed 5 := by
  intro h
  have h2 : 2 ∈ subsetSumsList (divisorsList 5) := h.2 2 (by decide)
  revert h2
  decide

theorem fixed_practical_six : IsPracticalFixed 6 := by
  refine ⟨by decide, ?_⟩
  intro m hm
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | k + 7 => omega

end HataAvFormalConjectures20261213
