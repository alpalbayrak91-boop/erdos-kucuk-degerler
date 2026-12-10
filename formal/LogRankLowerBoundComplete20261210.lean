import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Log-Rank Lower Bound — Complete Standalone Proof (`FormalConjectures/Wikipedia/LogRankConjecture.lean`)

Upstream target:
- Repository: `google-deepmind/formal-conjectures`
- File: `FormalConjectures/Wikipedia/LogRankConjecture.lean` (blob `e83deb1dc2f7319eb3fd5f8332c8b9a463742aef`, 0 open PRs checked 2026-12-10)
- Theorem: `LogRankConjecture.log_lower_bound` (`@[category textbook, AMS 15 68 94]`)

## What IS proved in this file
- Exact upstream definitions (`Protocol`, `Protocol.eval`, `Protocol.depth`, `detCommComplexity`,
  `commMatrix`) reproduced verbatim inside `namespace LogRankConjecture`.
- `LogRankConjecture.log_lower_bound`: for every finite `X, Y` and Boolean function
  `f : X -> Y -> Bool` with `∃ x y, f x y = true`,
  `Real.logb 2 (commMatrix f).rank ≤ (detCommComplexity f : ℝ)`.
  Built by completing and unifying `formal/LogRankLowerBoundCore.lean` (fixing the invalid
  `Mathlib.Basic.Real.Basic` import and adding the missing `Real.logb 2` monotonicity step).

## What IS NOT proved in this file
- `lovett_root_rank_bound`, `sudakov_tomon_root_rank_bound`, and `log_rank_conjecture` are NOT proved.
-/

namespace LogRankConjecture

/-- A deterministic two-party communication protocol tree on domains `X` and `Y` with Boolean
output. At each internal step, either the first party sends one bit (`sendLeft`) or the second
party sends one bit (`sendRight`). -/
inductive Protocol (X Y : Type*) : Type _
  | leaf (b : Bool) : Protocol X Y
  | sendLeft (f : X → Bool) (next : Bool → Protocol X Y) : Protocol X Y
  | sendRight (g : Y → Bool) (next : Bool → Protocol X Y) : Protocol X Y

/-- Evaluates a deterministic communication protocol `P` on input `(x, y)`. -/
def Protocol.eval {X Y : Type*} : Protocol X Y → X → Y → Bool
  | .leaf b, _, _ => b
  | .sendLeft f next, x, y => (next (f x)).eval x y
  | .sendRight g next, x, y => (next (g y)).eval x y

/-- Worst-case number of bits exchanged (tree depth) in a deterministic protocol `P`. -/
def Protocol.depth {X Y : Type*} : Protocol X Y → ℕ
  | .leaf _ => 0
  | .sendLeft _ next => 1 + max (next false).depth (next true).depth
  | .sendRight _ next => 1 + max (next false).depth (next true).depth

/-- Deterministic communication complexity D(f) of f : X → Y → Bool, defined as
the least depth of a protocol tree computing f. -/
noncomputable def detCommComplexity {X Y : Type*} (f : X → Y → Bool) : ℕ :=
  sInf {d : ℕ | ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ d}

/-- Real {0, 1}-matrix M_f associated with f : X → Y → Bool. -/
def commMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  fun x y => if f x y then 1 else 0

private lemma exists_protocol_on_list {X Y : Type*} [DecidableEq X]
    (f : X → Y → Bool) : ∀ s : List X, ∃ P : Protocol X Y, ∀ x ∈ s, ∀ y, P.eval x y = f x y
  | [] => ⟨.leaf false, by simp⟩
  | a :: t => by
    rcases exists_protocol_on_list f t with ⟨Pt, hPt⟩
    refine ⟨.sendLeft (fun x => decide (x = a))
      (fun b => if b then .sendRight (fun y => f a y) Protocol.leaf else Pt), ?_⟩
    intro x hx y
    rcases List.mem_cons.mp hx with rfl | hxt
    · simp [Protocol.eval]
    · by_cases hxa : x = a
      · subst hxa; simp [Protocol.eval]
      · simp [Protocol.eval, hxa, hPt x hxt y]

private lemma exists_protocol {X Y : Type*} [Fintype X]
    (f : X → Y → Bool) : ∃ P : Protocol X Y, P.eval = f := by
  classical
  rcases exists_protocol_on_list f (Finset.univ : Finset X).toList with ⟨P, hP⟩
  refine ⟨P, ?_⟩
  funext x y
  exact hP x (Finset.mem_toList.mpr (Finset.mem_univ x)) y

private lemma rank_eq_finrank_span_cols {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix X Y ℝ) : A.rank = Module.finrank ℝ (Submodule.span ℝ (Set.range A.col)) := by
  rfl

private lemma rank_add_le_aux {X Y : Type*} [Fintype X] [Fintype Y]
    (A B : Matrix X Y ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  classical
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  have hle : Submodule.span ℝ (Set.range (A + B).col) ≤
      Submodule.span ℝ (Set.range A.col) ⊔ Submodule.span ℝ (Set.range B.col) := by
    rw [Submodule.span_le]
    rintro v ⟨y, rfl⟩
    have hcol : (A + B).col y = A.col y + B.col y := by
      ext x; simp [Matrix.col]
    rw [hcol]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨y, rfl⟩) (Submodule.subset_span ⟨y, rfl⟩)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (Set.range A.col)) (Submodule.span ℝ (Set.range B.col))
  omega

private lemma rank_commMatrix_const_true_le_one {X Y : Type*}
    [Fintype X] [Fintype Y] :
    (commMatrix (fun (_ : X) (_ : Y) => true)).rank ≤ 1 := by
  classical
  rw [rank_eq_finrank_span_cols]
  let v0 : X → ℝ := fun _ => 1
  have hle : Submodule.span ℝ (Set.range (commMatrix (fun (_ : X) (_ : Y) => true)).col) ≤
      Submodule.span ℝ ({v0} : Set (X → ℝ)) := by
    rw [Submodule.span_le]
    rintro v ⟨y, rfl⟩
    have hv : (commMatrix (fun (_ : X) (_ : Y) => true)).col y = v0 := by
      ext x; simp [Matrix.col, commMatrix, v0]
    rw [hv]
    exact Submodule.subset_span rfl
  have h1 := Submodule.finrank_mono hle
  by_cases hv0 : v0 = 0
  · rw [hv0, Submodule.span_zero_singleton, finrank_bot] at h1; exact Nat.le_trans h1 (Nat.zero_le 1)
  · rw [finrank_span_singleton hv0] at h1; exact h1

private lemma rank_commMatrix_eval_le {X Y : Type*}
    [Fintype X] [Fintype Y] (P : Protocol X Y) :
    (commMatrix P.eval).rank ≤ 2 ^ P.depth := by
  classical
  induction P with
  | leaf b =>
    cases b with
    | false =>
      have h0 : commMatrix (Protocol.leaf (X := X) (Y := Y) false).eval = 0 := by
        ext x y; simp [commMatrix, Protocol.eval]
      rw [h0, Matrix.rank_zero]
      simp [Protocol.depth]
    | true =>
      have h1 : commMatrix (Protocol.leaf (X := X) (Y := Y) true).eval =
          commMatrix (fun (_ : X) (_ : Y) => true) := by
        ext x y; simp [commMatrix, Protocol.eval]
      rw [h1]
      simpa [Protocol.depth] using rank_commMatrix_const_true_le_one (X := X) (Y := Y)
  | sendLeft g next ih =>
    let D0 : Matrix X X ℝ := Matrix.diagonal (fun x => if g x = false then 1 else 0)
    let D1 : Matrix X X ℝ := Matrix.diagonal (fun x => if g x = true then 1 else 0)
    have hdecomp : commMatrix (Protocol.sendLeft g next).eval =
        D0 * commMatrix (next false).eval + D1 * commMatrix (next true).eval := by
      ext x y
      simp only [Matrix.add_apply, D0, D1, Matrix.diagonal_mul]
      cases hgx : g x <;> simp [commMatrix, Protocol.eval, hgx]
    rw [hdecomp]
    have hadd := rank_add_le_aux (D0 * commMatrix (next false).eval)
      (D1 * commMatrix (next true).eval)
    have hr0 := Matrix.rank_mul_le_right D0 (commMatrix (next false).eval)
    have hr1 := Matrix.rank_mul_le_right D1 (commMatrix (next true).eval)
    have hm0 : 2 ^ (next false).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hm1 : 2 ^ (next true).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    calc
      (D0 * commMatrix (next false).eval + D1 * commMatrix (next true).eval).rank
          ≤ (D0 * commMatrix (next false).eval).rank +
            (D1 * commMatrix (next true).eval).rank := hadd
      _ ≤ (commMatrix (next false).eval).rank + (commMatrix (next true).eval).rank :=
            Nat.add_le_add hr0 hr1
      _ ≤ 2 ^ (next false).depth + 2 ^ (next true).depth :=
            Nat.add_le_add (ih false) (ih true)
      _ ≤ 2 ^ max (next false).depth (next true).depth +
            2 ^ max (next false).depth (next true).depth :=
            Nat.add_le_add hm0 hm1
      _ = 2 ^ (Protocol.sendLeft g next).depth := by
            rw [Protocol.depth, Nat.add_comm 1, pow_succ, mul_two]
  | sendRight g next ih =>
    let E0 : Matrix Y Y ℝ := Matrix.diagonal (fun y => if g y = false then 1 else 0)
    let E1 : Matrix Y Y ℝ := Matrix.diagonal (fun y => if g y = true then 1 else 0)
    have hdecomp : commMatrix (Protocol.sendRight g next).eval =
        commMatrix (next false).eval * E0 + commMatrix (next true).eval * E1 := by
      ext x y
      simp only [Matrix.add_apply, E0, E1, Matrix.mul_diagonal]
      cases hgy : g y <;> simp [commMatrix, Protocol.eval, hgy]
    rw [hdecomp]
    have hadd := rank_add_le_aux (commMatrix (next false).eval * E0)
      (commMatrix (next true).eval * E1)
    have hr0 := Matrix.rank_mul_le_left (commMatrix (next false).eval) E0
    have hr1 := Matrix.rank_mul_le_left (commMatrix (next true).eval) E1
    have hm0 : 2 ^ (next false).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hm1 : 2 ^ (next true).depth ≤ 2 ^ max (next false).depth (next true).depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    calc
      (commMatrix (next false).eval * E0 + commMatrix (next true).eval * E1).rank
          ≤ (commMatrix (next false).eval * E0).rank +
            (commMatrix (next true).eval * E1).rank := hadd
      _ ≤ (commMatrix (next false).eval).rank + (commMatrix (next true).eval).rank :=
            Nat.add_le_add hr0 hr1
      _ ≤ 2 ^ (next false).depth + 2 ^ (next true).depth :=
            Nat.add_le_add (ih false) (ih true)
      _ ≤ 2 ^ max (next false).depth (next true).depth +
            2 ^ max (next false).depth (next true).depth :=
            Nat.add_le_add hm0 hm1
      _ = 2 ^ (Protocol.sendRight g next).depth := by
            rw [Protocol.depth, Nat.add_comm 1, pow_succ, mul_two]

private lemma rank_commMatrix_pos {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hf : ∃ x y, f x y = true) :
    0 < (commMatrix f).rank := by
  rcases hf with ⟨x, y, hxy⟩
  rw [rank_eq_finrank_span_cols]
  have hcol_ne : (commMatrix f).col y ≠ 0 := by
    intro h0
    have hx := congr_fun h0 x
    simp [Matrix.col, commMatrix, hxy] at hx
  have h1 : 1 ≤ Module.finrank ℝ (Submodule.span ℝ ({(commMatrix f).col y} : Set (X → ℝ))) := by
    rw [finrank_span_singleton hcol_ne]
  have hle : Submodule.span ℝ ({(commMatrix f).col y} : Set (X → ℝ)) ≤
      Submodule.span ℝ (Set.range (commMatrix f).col) := by
    rw [Submodule.span_le]
    rintro v rfl
    exact Submodule.subset_span ⟨y, rfl⟩
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (h1.trans (Submodule.finrank_mono hle))

private lemma rank_le_two_pow_detCommComplexity {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) :
    (commMatrix f).rank ≤ 2 ^ detCommComplexity f := by
  have hne : {d : ℕ | ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ d}.Nonempty := by
    rcases exists_protocol f with ⟨P, hP⟩
    exact ⟨P.depth, P, hP, le_rfl⟩
  have hmem := Nat.sInf_mem hne
  rcases hmem with ⟨P, hPeval, hPdepth⟩
  change P.depth ≤ detCommComplexity f at hPdepth
  have h1 := rank_commMatrix_eval_le P
  rw [hPeval] at h1
  exact h1.trans (Nat.pow_le_pow_right (by decide) hPdepth)

theorem log_lower_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hf : ∃ x y, f x y = true) :
    Real.logb 2 (commMatrix f).rank ≤ (detCommComplexity f : ℝ) := by
  have hpos : (0 : ℝ) < ((commMatrix f).rank : ℝ) :=
    Nat.cast_pos.mpr (rank_commMatrix_pos f hf)
  have hle : ((commMatrix f).rank : ℝ) ≤ (2 : ℝ) ^ detCommComplexity f := by
    exact_mod_cast rank_le_two_pow_detCommComplexity f
  have hlog : Real.logb 2 ((commMatrix f).rank : ℝ) ≤
      Real.logb 2 ((2 : ℝ) ^ detCommComplexity f) :=
    Real.logb_le_logb_of_le (by norm_num) hpos hle
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  exact hlog

end LogRankConjecture
