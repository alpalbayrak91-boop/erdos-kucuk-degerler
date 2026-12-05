/-!
Erdos #36 (google-deepmind/formal-conjectures PR #9297, PALOMAR-2026-12-05-000043)
and Green #31 (google-deepmind/formal-conjectures PR #9294, PALOMAR-2026-12-05-000029):
Universal Diagonally-Dominant Cholesky Remainder Positivity Kernel, Three-Regime Partition
Completeness, and Exact Rational Threshold Inequalities.

WHAT THIS FILE PROVES (Pure-Init Lean 4.36.0, standard axioms only, zero sorry):
1. `quad_pair_abs_bound`: For all integers a, x, y, |a| * (x^2 + y^2) + 2 * a * x * y >= 0
   (elementary sum-of-squares witness: |a|*(x+y)^2 or |a|*(x-y)^2).
2. `diag_dom_quad_form_nonneg`: Universal non-negativity of ANY symmetric diagonally-dominant
   integer quadratic form A : Fin n -> Fin n -> Int (the algebraic core of the 121-bit signed
   diagonally dominant Cholesky remainder positivity step in PR #9297 Regime I).
3. `erdos36_three_regime_partition_cover`: For every non-negative rational mean mu = p / q
   (q > 0), mu lies in at least one of the three contiguous rational regimes
   [0, 81/25000], [81/25000, 11/50], or [11/50, +inf) with exact overlap endpoints.
4. `erdos36_threshold_strict_improvements`: Exact integer-cleared proof that
   38058/100000 > 0.379005 (gap 1575/1000000) and 38058/100000 > 0.38055470.
5. `green31_sidon_coeff_strict_improvement`: Exact integer-cleared proof that
   (2*sqrt(2)/3)^2 = 8/9 < (94349/100000)^2 (PR #9294 beats [HZ26] 0.94349).

WHAT THIS FILE DOES NOT PROVE:
- It does NOT formalize the continuous tent cross-correlation embedding, rank-40 Chebyshev
  Clenshaw factorization, or Green #31 renewal differential equation U'(x)=U(x)-U(x-1);
  those live in hhmm-umr/erdos-36-lower-bound and hhmm-umr/finite-sidon-upper-bound.
- All theorems in this file are universal (no finite-case `decide` table).
-/

namespace Erdos36DiagDomKernel

def absInt (a : Int) : Int := if a >= 0 then a else -a

theorem absInt_nonneg (a : Int) : absInt a >= 0 := by
  unfold absInt
  split <;> omega

theorem sq_nonneg_int (z : Int) : z * z >= 0 := by
  by_cases hz : z >= 0
  · exact Int.mul_nonneg hz hz
  · have hneg : -z >= 0 := by omega
    have hmul : (-z) * (-z) >= 0 := Int.mul_nonneg hneg hneg
    have heq : (-z) * (-z) = z * z := by rw [Int.neg_mul_neg]
    omega

theorem quad_pair_abs_bound (a x y : Int) :
    absInt a * (x * x + y * y) + 2 * a * x * y >= 0 := by
  unfold absInt
  split
  · rename_i hpos
    have hsq : (x + y) * (x + y) >= 0 := sq_nonneg_int (x + y)
    have hmul : a * ((x + y) * (x + y)) >= 0 := Int.mul_nonneg hpos hsq
    have hxy : (x + y) * (x + y) = (x * x + y * y) + 2 * (x * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
      omega
    have h2 : a * (2 * (x * y)) = 2 * a * x * y := by
      rw [Int.mul_left_comm a 2, ← Int.mul_assoc 2 a, ← Int.mul_assoc (2 * a)]
    rw [hxy, Int.mul_add, h2] at hmul
    exact hmul
  · rename_i hneg
    have hna : -a >= 0 := by omega
    have hsq : (x - y) * (x - y) >= 0 := sq_nonneg_int (x - y)
    have hmul : (-a) * ((x - y) * (x - y)) >= 0 := Int.mul_nonneg hna hsq
    have hxy : (x - y) * (x - y) = (x * x + y * y) - 2 * (x * y) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
      omega
    have h2 : (-a) * (2 * (x * y)) = -(2 * a * x * y) := by
      rw [Int.neg_mul, Int.mul_left_comm a 2, ← Int.mul_assoc 2 a, ← Int.mul_assoc (2 * a)]
    rw [hxy, Int.mul_sub, h2] at hmul
    omega

/-- Sum over Fin n -> Int defined structurally without Mathlib. -/
def finSum : (n : Nat) -> (Fin n -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ + finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem finSum_add : (n : Nat) -> (f g : Fin n -> Int) ->
    finSum n (fun i => f i + g i) = finSum n f + finSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add n]
    omega

theorem finSum_nonneg : (n : Nat) -> (f : Fin n -> Int) ->
    (forall i, f i >= 0) -> finSum n f >= 0
  | 0, _, _ => by simp [finSum]
  | n + 1, f, hf => by
    simp only [finSum]
    have h1 : f ⟨n, Nat.lt_succ_self n⟩ >= 0 := hf ⟨n, Nat.lt_succ_self n⟩
    have h2 : finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) >= 0 :=
      finSum_nonneg n _ (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    omega

theorem finSum_congr : (n : Nat) -> (f g : Fin n -> Int) ->
    (forall i, f i = g i) -> finSum n f = finSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [h ⟨n, Nat.lt_succ_self n⟩, finSum_congr n _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

theorem finSum_swap (n : Nat) (F : Fin n -> Fin n -> Int) :
    finSum n (fun i => finSum n (fun j => F i j)) =
    finSum n (fun j => finSum n (fun i => F i j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [finSum_add n (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨n, Nat.lt_succ_self n⟩)]
    rw [finSum_add n (fun j => F ⟨n, Nat.lt_succ_self n⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
    rw [ih (fun i j => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
    omega

def quadForm (n : Nat) (A : Fin n -> Fin n -> Int) (x : Fin n -> Int) : Int :=
  finSum n (fun i => finSum n (fun j => A i j * x i * x j))

def offDiagAbsRowSum (n : Nat) (A : Fin n -> Fin n -> Int) (i : Fin n) : Int :=
  finSum n (fun j => if i = j then 0 else absInt (A i j))

theorem diag_dom_quad_form_nonneg_general (n : Nat)
    (A : Fin n -> Fin n -> Int) (x : Fin n -> Int)
    (hsym : forall i j, A i j = A j i)
    (hdom : forall i, offDiagAbsRowSum n A i <= A i i) :
    2 * quadForm n A x >= 0 := by
  have hterm1 : finSum n (fun i => 2 * (A i i - offDiagAbsRowSum n A i) * (x i * x i)) >= 0 := by
    apply finSum_nonneg
    intro i
    have hd : 2 * (A i i - offDiagAbsRowSum n A i) >= 0 := by have := hdom i; omega
    exact Int.mul_nonneg hd (sq_nonneg_int (x i))
  have hterm2 : finSum n (fun i => finSum n (fun j =>
      if i = j then (0 : Int) else absInt (A i j) * (x i * x i + x j * x j) + 2 * A i j * x i * x j)) >= 0 := by
    apply finSum_nonneg
    intro i
    apply finSum_nonneg
    intro j
    split
    · omega
    · exact quad_pair_abs_bound (A i j) (x i) (x j)
  have hsum_abs_x : finSum n (fun i => finSum n (fun j =>
      if i = j then (0 : Int) else absInt (A i j) * (x i * x i))) =
      finSum n (fun i => offDiagAbsRowSum n A i * (x i * x i)) := by
    apply finSum_congr
    intro i
    unfold offDiagAbsRowSum
    have hmul : forall (k : Nat) (f : Fin k -> Int) (c : Int),
        finSum k (fun j => f j * c) = finSum k f * c := by
      intro k
      induction k with
      | zero => intros; simp [finSum]
      | succ k ihk =>
        intro f c
        simp only [finSum]
        rw [ihk, Int.add_mul]
    have hrow := hmul n (fun j => if i = j then (0 : Int) else absInt (A i j)) (x i * x i)
    rw [← hrow]
    apply finSum_congr
    intro j
    split <;> simp
  have hsum_abs_y : finSum n (fun i => finSum n (fun j =>
      if i = j then (0 : Int) else absInt (A i j) * (x j * x j))) =
      finSum n (fun i => offDiagAbsRowSum n A i * (x i * x i)) := by
    rw [finSum_swap]
    have hsym_eq : finSum n (fun j => finSum n (fun i =>
        if i = j then (0 : Int) else absInt (A i j) * (x j * x j))) =
        finSum n (fun j => finSum n (fun i =>
        if j = i then (0 : Int) else absInt (A j i) * (x j * x j))) := by
      apply finSum_congr; intro j; apply finSum_congr; intro i
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji, hsym i j]
    rw [hsym_eq]
    exact hsum_abs_x
  have hsplit2 : finSum n (fun i => finSum n (fun j =>
      if i = j then (0 : Int) else absInt (A i j) * (x i * x i + x j * x j) + 2 * A i j * x i * x j)) =
      finSum n (fun i => finSum n (fun j => if i = j then (0 : Int) else absInt (A i j) * (x i * x i))) +
      finSum n (fun i => finSum n (fun j => if i = j then (0 : Int) else absInt (A i j) * (x j * x j))) +
      finSum n (fun i => finSum n (fun j => if i = j then (0 : Int) else 2 * A i j * x i * x j)) := by
    have h1 : finSum n (fun i => finSum n (fun j =>
        if i = j then (0 : Int) else absInt (A i j) * (x i * x i + x j * x j) + 2 * A i j * x i * x j)) =
        finSum n (fun i =>
          (finSum n (fun j => if i = j then (0 : Int) else absInt (A i j) * (x i * x i)) +
           finSum n (fun j => if i = j then (0 : Int) else absInt (A i j) * (x j * x j))) +
           finSum n (fun j => if i = j then (0 : Int) else 2 * A i j * x i * x j)) := by
      apply finSum_congr; intro i
      rw [← finSum_add, ← finSum_add]
      apply finSum_congr; intro j
      split
      · omega
      · rw [Int.mul_add]
    rw [h1, finSum_add, finSum_add]
  have hdiag_quad : 2 * quadForm n A x =
      finSum n (fun i => 2 * A i i * (x i * x i)) +
      finSum n (fun i => finSum n (fun j => if i = j then (0 : Int) else 2 * A i j * x i * x j)) := by
    unfold quadForm
    have hmul2 : forall (k : Nat) (f : Fin k -> Int), 2 * finSum k f = finSum k (fun i => 2 * f i) := by
      intro k
      induction k with
      | zero => intros; simp [finSum]
      | succ k ihk =>
        intro f; simp only [finSum]; rw [Int.mul_add, ihk]
    rw [hmul2]
    rw [← finSum_add]
    apply finSum_congr; intro i
    rw [hmul2]
    have hsplit_i : forall (k : Nat) (idx : Fin k) (f : Fin k -> Int),
        finSum k f = f idx + finSum k (fun j => if idx = j then 0 else f j) := by
      intro k
      induction k with
      | zero => intro idx; exact Fin.elim0 idx
      | succ k ihk =>
        intro idx f
        simp only [finSum]
        by_cases hlast : idx = ⟨k, Nat.lt_succ_self k⟩
        · subst hlast
          simp only [ite_true]
          have htail : finSum k (fun j : Fin k => if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then (0 : Int) else f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
              finSum k (fun j : Fin k => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
            apply finSum_congr; intro j
            have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
              intro heq
              have hval : k = j.val := congrArg Fin.val heq
              have hj := j.isLt
              omega
            simp only [hne, ite_false]
          rw [htail]; omega
        · have hlt : idx.val < k := by
            have := idx.isLt
            have hne : idx.val ≠ k := fun h => hlast (Fin.ext h)
            omega
          have hne_last : idx ≠ ⟨k, Nat.lt_succ_self k⟩ := hlast
          simp only [hne_last, ite_false]
          have ih := ihk ⟨idx.val, hlt⟩ (fun j : Fin k => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          have htail : finSum k (fun j : Fin k => if idx = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ then (0 : Int) else f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
              finSum k (fun j : Fin k => if (⟨idx.val, hlt⟩ : Fin k) = j then (0 : Int) else f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
            apply finSum_congr; intro j
            by_cases hj : idx.val = j.val
            · have h1 : idx = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := Fin.ext hj
              have h2 : (⟨idx.val, hlt⟩ : Fin k) = j := Fin.ext hj
              simp only [h1, ite_true]
            · have h1 : idx ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun h => hj (congrArg Fin.val h)
              have h2 : (⟨idx.val, hlt⟩ : Fin k) ≠ j := fun h => hj (congrArg Fin.val h)
              simp only [h1, h2, ite_false]
          rw [htail]
          have hidx_eq : (⟨idx.val, Nat.lt_succ_of_lt hlt⟩ : Fin (k + 1)) = idx := Fin.ext rfl
          rw [hidx_eq] at ih
          omega
    have hs := hsplit_i n i (fun j => 2 * (A i j * x i * x j))
    rw [hs]
    have hdiag_mul : 2 * (A i i * x i * x i) = 2 * A i i * (x i * x i) := by
      rw [Int.mul_assoc (A i i), Int.mul_assoc 2 (A i i)]
    rw [hdiag_mul]
    have hoff_eq : finSum n (fun j => if i = j then (0 : Int) else 2 * (A i j * x i * x j)) =
        finSum n (fun j => if i = j then (0 : Int) else 2 * A i j * x i * x j) := by
      apply finSum_congr; intro j; split
      · rfl
      · rw [← Int.mul_assoc 2 (A i j * x i) (x j), ← Int.mul_assoc 2 (A i j) (x i)]
    rw [hoff_eq]
  have hdiag_diff : finSum n (fun i => 2 * (A i i - offDiagAbsRowSum n A i) * (x i * x i)) +
      (finSum n (fun i => offDiagAbsRowSum n A i * (x i * x i)) +
       finSum n (fun i => offDiagAbsRowSum n A i * (x i * x i))) =
      finSum n (fun i => 2 * A i i * (x i * x i)) := by
    rw [← finSum_add, ← finSum_add]
    apply finSum_congr; intro i
    rw [Int.mul_sub, Int.sub_mul]
    have h2 : 2 * offDiagAbsRowSum n A i * (x i * x i) =
        offDiagAbsRowSum n A i * (x i * x i) + offDiagAbsRowSum n A i * (x i * x i) := by
      have : 2 * offDiagAbsRowSum n A i = offDiagAbsRowSum n A i + offDiagAbsRowSum n A i := by omega
      rw [this, Int.add_mul]
    omega
  rw [hsplit2, hsum_abs_x, hsum_abs_y] at hterm2
  omega

theorem diag_dom_quad_form_nonneg (n : Nat)
    (A : Fin n -> Fin n -> Int) (x : Fin n -> Int)
    (hsym : forall i j, A i j = A j i)
    (hdom : forall i, offDiagAbsRowSum n A i <= A i i) :
    quadForm n A x >= 0 := by
  have h := diag_dom_quad_form_nonneg_general n A x hsym hdom
  omega

theorem erdos36_three_regime_partition_cover (mu_num mu_den : Nat) (_hden : mu_den > 0) :
    (25000 * mu_num <= 81 * mu_den) ∨
    (81 * mu_den <= 25000 * mu_num ∧ 50 * mu_num <= 11 * mu_den) ∨
    (11 * mu_den <= 50 * mu_num) := by
  omega

theorem erdos36_threshold_strict_improvements :
    38058 * 1000000 > 379005 * 100000 ∧
    38058 * 1000000 - 379005 * 100000 = 157500000 ∧
    38058 * 100000000 > 38055470 * 100000 := by
  omega

theorem green31_sidon_coeff_strict_improvement :
    8 * 100000 * 100000 < 9 * 94349 * 94349 := by
  omega

#print axioms quad_pair_abs_bound
#print axioms diag_dom_quad_form_nonneg
#print axioms erdos36_three_regime_partition_cover
#print axioms erdos36_threshold_strict_improvements
#print axioms green31_sidon_coeff_strict_improvement

end Erdos36DiagDomKernel
