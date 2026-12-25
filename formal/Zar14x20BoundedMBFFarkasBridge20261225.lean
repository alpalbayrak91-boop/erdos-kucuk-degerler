/-!
# Zarankiewicz z(14, 20; 3, 3) Bounded-Variable MBF Farkas End-to-End Soundness Bridge
# Closes the length-truncation and upper-bound penalty gap in PR #91 Lean Soundness

Author: Alp Albayrak (Istanbul, Turkiye)
Date: 2026-12-25
Pure-Init Lean 4.36.0 standalone module (zero external imports)
-/

namespace Zar14x20BoundedMBFFarkasBridge20261225

/-- Exact length-enforcing pointwise bound witness `0 <= x_i <= u_i`.
    Eliminates silent length-mismatch truncation on primal-dual vector pairs. -/
inductive PointwiseBounded : List Int -> List Int -> Prop where
  | nil : PointwiseBounded [] []
  | cons {x u : Int} {xs ubs : List Int} :
      0 ≤ x -> x ≤ u -> PointwiseBounded xs ubs ->
      PointwiseBounded (x :: xs) (u :: ubs)

theorem PointwiseBounded.length_eq {xs ubs : List Int}
    (hbnd : PointwiseBounded xs ubs) : xs.length = ubs.length := by
  induction hbnd with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.length_cons, ih]

/-- Recursive integer inner product intended strictly for equal-length vectors. -/
def dotIntExact : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotIntExact as bs

/-- Unguarded truncating compatibility alias retained strictly for regression witnesses. -/
def dotIntCompat (ys xs : List Int) : Int := dotIntExact ys xs

/-- Total length-checked integer inner product returning `none` on any length mismatch. -/
def dotIntChecked (rcs xs : List Int) : Option Int :=
  if rcs.length = xs.length then some (dotIntExact rcs xs) else none

theorem dotIntChecked_eq_some_iff (rcs xs : List Int) (v : Int) :
    dotIntChecked rcs xs = some v ↔ rcs.length = xs.length ∧ dotIntExact rcs xs = v := by
  unfold dotIntChecked
  by_cases hlen : rcs.length = xs.length
  · simp [hlen]
  · simp [hlen]

/-- Upper-bound penalty accumulated over negative reduced-cost terms:
    matches certificate verifier contribution `u_i * (-r_i)` whenever `r_i < 0`. -/
def mbfUpperPenalty : List Int -> List Int -> Int
  | r :: rs, u :: us => (if r < 0 then u * (-r) else 0) + mbfUpperPenalty rs us
  | _, _ => 0

theorem single_term_penalty_nonneg (r x u : Int) (hx0 : 0 ≤ x) (hxu : x ≤ u) :
    0 ≤ r * x + (if r < 0 then u * (-r) else 0) := by
  by_cases hr : r < 0
  · simp [hr]
    have hux : 0 ≤ u - x := by omega
    have hnr : 0 ≤ -r := by omega
    have hmul : 0 ≤ (u - x) * (-r) := Int.mul_nonneg hux hnr
    rw [Int.sub_mul, Int.mul_neg x r, Int.mul_comm x r] at hmul
    omega
  · simp [hr]
    have hr0 : 0 ≤ r := by omega
    exact Int.mul_nonneg hr0 hx0

theorem dotIntExact_add_penalty_nonneg
    (rcs xs ubs : List Int)
    (hlen : rcs.length = xs.length)
    (hbnd : PointwiseBounded xs ubs) :
    0 ≤ dotIntExact rcs xs + mbfUpperPenalty rcs ubs := by
  induction hbnd generalizing rcs with
  | nil =>
    cases rcs with
    | nil => simp [dotIntExact, mbfUpperPenalty]
    | cons _ _ => cases hlen
  | @cons x u xs ubs hx0 hxu _ ih =>
    cases rcs with
    | nil => cases hlen
    | cons r rs =>
      simp only [List.length_cons] at hlen
      have hlen' : rs.length = xs.length := Nat.succ.inj hlen
      have h0 : 0 ≤ r * x + (if r < 0 then u * (-r) else 0) :=
        single_term_penalty_nonneg r x u hx0 hxu
      have htail : 0 ≤ dotIntExact rs xs + mbfUpperPenalty rs ubs :=
        ih rs hlen'
      simp only [dotIntExact, mbfUpperPenalty]
      omega

/-- Complete end-to-end bounded-variable integer Farkas infeasibility theorem:
    bridges `PointwiseBounded xs ubs`, length equality `rcs.length = xs.length`,
    reduced-cost linear inequality `dotIntExact rcs xs <= baseRhs`, and
    penalized dual bound `baseRhs + mbfUpperPenalty rcs ubs < 0` directly to `False`. -/
theorem bounded_mbf_farkas_infeasible_checked
    (rcs xs ubs : List Int)
    (baseRhs : Int)
    (hlen : rcs.length = xs.length)
    (hbnd : PointwiseBounded xs ubs)
    (h_dual_le : dotIntExact rcs xs ≤ baseRhs)
    (h_rhs_neg : baseRhs + mbfUpperPenalty rcs ubs < 0) :
    False := by
  have h_nonneg : 0 ≤ dotIntExact rcs xs + mbfUpperPenalty rcs ubs :=
    dotIntExact_add_penalty_nonneg rcs xs ubs hlen hbnd
  omega

/-- Checked `Option Int` wrapper eliminating explicit length-equality arguments at call sites. -/
theorem bounded_mbf_farkas_from_dual_ineq
    (rcs xs ubs : List Int)
    (lhsVal baseRhs : Int)
    (hchk : dotIntChecked rcs xs = some lhsVal)
    (hbnd : PointwiseBounded xs ubs)
    (h_dual_le : lhsVal ≤ baseRhs)
    (h_rhs_neg : baseRhs + mbfUpperPenalty rcs ubs < 0) :
    False := by
  have hpair := (dotIntChecked_eq_some_iff rcs xs lhsVal).mp hchk
  have hlen : rcs.length = xs.length := hpair.1
  have heq : dotIntExact rcs xs = lhsVal := hpair.2
  have h_dual_exact : dotIntExact rcs xs ≤ baseRhs := by omega
  exact bounded_mbf_farkas_infeasible_checked rcs xs ubs baseRhs hlen hbnd h_dual_exact h_rhs_neg

/-- Witness 0: truncating `[-10, -10]` against `[1]` silently drops `-10`. -/
theorem length_mismatch_truncation_witness :
    dotIntExact [-10, -10] [1] = -10 ∧ dotIntExact [-10, -10] [1, 1] = -20 := by
  decide

/-- Regression witness 1 (length-truncation false refutation):
    For feasible 0-1 vector `[1, 1]` with bounds `[1, 1]`, full reduced-cost vector `[-3, 5]`
    has non-negative inner product `2 >= 0`, whereas truncated `[-3]` gives `-3 < 0` under
    unguarded truncation while `dotIntChecked [-3] [1, 1] = none` rejects the mismatch. -/
theorem truncating_dotInt_false_refutation_witness :
    PointwiseBounded [1, 1] [1, 1] ∧
    ([-3, 5] : List Int).length = ([1, 1] : List Int).length ∧
    ¬ (([-3] : List Int).length = ([1, 1] : List Int).length) ∧
    0 ≤ dotIntExact [-3, 5] [1, 1] ∧
    dotIntCompat [-3] [1, 1] < 0 ∧
    dotIntChecked [-3] [1, 1] = none := by
  refine ⟨?_, rfl, by decide, by decide, by decide, by decide⟩
  exact PointwiseBounded.cons (by omega) (by omega)
    (PointwiseBounded.cons (by omega) (by omega) PointwiseBounded.nil)

/-- Regression witness 2 (omitted-penalty false refutation):
    For feasible 0-1 vector `[1, 0]` with bounds `[1, 1]`, reduced costs `[-2, 1]`, and
    `baseRhs = -2`, `dotIntExact [-2, 1] [1, 0] = -2 <= -2` and `baseRhs < 0`; omitting
    `mbfUpperPenalty` would falsely refute `[1, 0]`, whereas adding `mbfUpperPenalty = 2`
    restores `baseRhs + penalty = 0 >= 0`. -/
theorem omitted_penalty_false_refutation_witness :
    PointwiseBounded [1, 0] [1, 1] ∧
    ([-2, 1] : List Int).length = ([1, 0] : List Int).length ∧
    dotIntExact [-2, 1] [1, 0] ≤ (-2 : Int) ∧
    (-2 : Int) < 0 ∧
    0 ≤ (-2 : Int) + mbfUpperPenalty [-2, 1] [1, 1] := by
  refine ⟨?_, rfl, by decide, by decide, by decide⟩
  exact PointwiseBounded.cons (by omega) (by omega)
    (PointwiseBounded.cons (by omega) (by omega) PointwiseBounded.nil)

/-- Regression witness 3 (underestimated upper-bound multiplicity false refutation):
    For feasible multiplicity-2 vector `[2]` (`ubs = [2]`), `rcs = [-2]`, `baseRhs = -3`,
    wrongly using `ubs_wrong = [1]` yields `-3 + 2 = -1 < 0` (false refutation), whereas
    true `ubs_true = [2]` yields `-3 + 4 = 1 >= 0`. -/
theorem underestimated_ub_penalty_false_refutation_witness :
    PointwiseBounded [2] [2] ∧
    ¬ PointwiseBounded [2] [1] ∧
    ([-2] : List Int).length = ([2] : List Int).length ∧
    dotIntExact [-2] [2] ≤ (-3 : Int) ∧
    (-3 : Int) + mbfUpperPenalty [-2] [1] < 0 ∧
    0 ≤ (-3 : Int) + mbfUpperPenalty [-2] [2] := by
  refine ⟨?_, ?_, rfl, by decide, by decide, by decide⟩
  · exact PointwiseBounded.cons (by omega) (by omega) PointwiseBounded.nil
  · intro h
    cases h with
    | cons _ hxu _ => omega

#print axioms PointwiseBounded.length_eq
#print axioms dotIntChecked_eq_some_iff
#print axioms single_term_penalty_nonneg
#print axioms dotIntExact_add_penalty_nonneg
#print axioms bounded_mbf_farkas_infeasible_checked
#print axioms bounded_mbf_farkas_from_dual_ineq
#print axioms length_mismatch_truncation_witness
#print axioms truncating_dotInt_false_refutation_witness
#print axioms omitted_penalty_false_refutation_witness
#print axioms underestimated_ub_penalty_false_refutation_witness

end Zar14x20BoundedMBFFarkasBridge20261225
