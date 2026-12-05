import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Noble-Williams `n = 6` Even Delta-Matroid Pfaffian Obstructions — Mathlib v4.33.1 Bridge

Formal-Conjectures / Mathlib v4.33.1 bridge (`Matrix`, `Matrix.det`, `CommRing`, `IsDomain`,
`ZMod 7`) for the two universal non-representable `n = 6` even delta-matroids
(`C1_25a`, mask `459483256729241185`; `C2_25b`, mask `459483256729276457`) and the
large-field-only `n = 6` even delta-matroid (`F7_27`, mask `461735056542959201`, 27 feasible
even subsets, 5 zero even subsets) from Noble & Williams (arXiv:2612.05637v1, 2026-12-03).

All universal algebraic theorems use standard Mathlib tactics (`ring`, `simp`, `linear_combination`),
zero `sorry`, zero `native_decide`, zero custom axioms (`decide` is used solely on the concrete
finite `ZMod 7` witness matrix and `ZMod 2` scalar case split).
-/

namespace NobleWilliamsDeltaMatroidN6

/-- An `n x n` matrix over a ring `R` is alternating if its diagonal vanishes and it is
skew-symmetric (`A j i = - A i j`). -/
def IsAlternating {n : ℕ} {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A j i = - A i j)

/-- 4x4 Pfaffian polynomial over any commutative ring `R`. -/
def pf4 {R : Type*} [CommRing R] (x_ij x_kl x_ik x_jl x_il x_jk : R) : R :=
  x_ij * x_kl - x_ik * x_jl + x_il * x_jk

/-- 6x6 Pfaffian polynomial of `A : Matrix (Fin 6) (Fin 6) R` expanded along row `0`. -/
def pf6 {R : Type*} [CommRing R] (A : Matrix (Fin 6) (Fin 6) R) : R :=
  A 0 1 * pf4 (A 2 3) (A 4 5) (A 2 4) (A 3 5) (A 2 5) (A 3 4)
  - A 0 2 * pf4 (A 1 3) (A 4 5) (A 1 4) (A 3 5) (A 1 5) (A 3 4)
  + A 0 3 * pf4 (A 1 2) (A 4 5) (A 1 4) (A 2 5) (A 1 5) (A 2 4)
  - A 0 4 * pf4 (A 1 2) (A 3 5) (A 1 3) (A 2 5) (A 1 5) (A 2 3)
  + A 0 5 * pf4 (A 1 2) (A 3 4) (A 1 3) (A 2 4) (A 1 4) (A 2 3)

/-- Principal `2 x 2` submatrix of `A` on indices `(i, j)`. -/
def sub2 {R : Type*} (A : Matrix (Fin 6) (Fin 6) R) (i j : Fin 6) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.submatrix A ![i, j] ![i, j]

/-- Principal `4 x 4` submatrix of `A` on indices `(i, j, k, l)`. -/
def sub4 {R : Type*} (A : Matrix (Fin 6) (Fin 6) R) (i j k l : Fin 6) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.submatrix A ![i, j, k, l] ![i, j, k, l]

/-- Principal `2 x 2` Cayley identity: `det (sub2 A i j) = (A i j)^2`. -/
theorem det_sub2_eq_sq {R : Type*} [CommRing R] (A : Matrix (Fin 6) (Fin 6) R)
    (hA : IsAlternating A) (i j : Fin 6) :
    (sub2 A i j).det = (A i j) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [sub2, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hA.1, hA.2 i j]
  ring

/-- Over an integral domain, `det (sub2 A i j) = 0 ↔ A i j = 0`. -/
theorem det_sub2_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin 6) (Fin 6) R) (hA : IsAlternating A) (i j : Fin 6) :
    (sub2 A i j).det = 0 ↔ A i j = 0 := by
  rw [det_sub2_eq_sq A hA i j, sq_eq_zero_iff]

/-- Explicit `4 x 4` determinant expansion along row `0` for any `Matrix (Fin 4) (Fin 4) R`. -/
private theorem det_fin_four_explicit {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2
             - M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1
             + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1)
    - M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2
             - M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0
             + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0)
    + M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1
             - M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0
             + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0)
    - M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1
             - M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0
             + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.isValue, Fin.reduceSucc, Fin.reduceCastSucc]
  norm_num
  ring

/-- Principal `4 x 4` Cayley identity: `det (sub4 A i j k l) = (pf4 ...)^2`. -/
theorem det_sub4_eq_pf4_sq {R : Type*} [CommRing R] (A : Matrix (Fin 6) (Fin 6) R)
    (hA : IsAlternating A) (i j k l : Fin 6) :
    (sub4 A i j k l).det = (pf4 (A i j) (A k l) (A i k) (A j l) (A i l) (A j k)) ^ 2 := by
  rw [det_fin_four_explicit]
  simp only [sub4, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, pf4]
  rw [hA.1 i, hA.1 j, hA.1 k, hA.1 l,
      hA.2 i j, hA.2 i k, hA.2 i l, hA.2 j k, hA.2 j l, hA.2 k l]
  ring

/-- Over an integral domain, `det (sub4 A i j k l) = 0 ↔ pf4 ... = 0`. -/
theorem det_sub4_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin 6) (Fin 6) R) (hA : IsAlternating A) (i j k l : Fin 6) :
    (sub4 A i j k l).det = 0 ↔ pf4 (A i j) (A k l) (A i k) (A j l) (A i l) (A j k) = 0 := by
  rw [det_sub4_eq_pf4_sq A hA i j k l, sq_eq_zero_iff]

/-- Cross-index `4 x 4` submatrix determinant identity for an alternating `6 x 6` matrix:
`det A[r, a, b, c; c0, a, b, c] = pf4(r,a,b,c) * pf4(c0,a,b,c)`. -/
theorem det_cross4_eq_pf4_mul {R : Type*} [CommRing R] (A : Matrix (Fin 6) (Fin 6) R)
    (hA : IsAlternating A) (r c0 a b c : Fin 6) :
    (Matrix.submatrix A ![r, a, b, c] ![c0, a, b, c]).det =
      pf4 (A r a) (A b c) (A r b) (A a c) (A r c) (A a b) *
      pf4 (A c0 a) (A b c) (A c0 b) (A a c) (A c0 c) (A a b) := by
  rw [det_fin_four_explicit]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, pf4]
  rw [hA.1 a, hA.1 b, hA.1 c,
      hA.2 a b, hA.2 a c, hA.2 b c, hA.2 c0 a, hA.2 c0 b, hA.2 c0 c]
  ring

/-- `5 x 5` cofactor factorization along column `0` for an alternating `6 x 6` matrix `A`. -/
private theorem det_sub5_col0_factor {R : Type*} [CommRing R] (A : Matrix (Fin 6) (Fin 6) R)
    (hA : IsAlternating A) (r0 a b c d : Fin 6) :
    (Matrix.submatrix A ![r0, a, b, c, d] ![0, a, b, c, d]).det =
      -(pf4 (A a b) (A c d) (A a c) (A b d) (A a d) (A b c)) *
        (A 0 r0 * pf4 (A a b) (A c d) (A a c) (A b d) (A a d) (A b c)
        - A 0 a * pf4 (A r0 b) (A c d) (A r0 c) (A b d) (A r0 d) (A b c)
        + A 0 b * pf4 (A r0 a) (A c d) (A r0 c) (A a d) (A r0 d) (A a c)
        - A 0 c * pf4 (A r0 a) (A b d) (A r0 b) (A a d) (A r0 d) (A a b)
        + A 0 d * pf4 (A r0 a) (A b c) (A r0 b) (A a c) (A r0 c) (A a b)) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
  have h0 : (Matrix.submatrix (Matrix.submatrix A ![r0, a, b, c, d] ![0, a, b, c, d])
      (Fin.succAbove 0) Fin.succ).det =
      (pf4 (A a b) (A c d) (A a c) (A b d) (A a d) (A b c)) ^ 2 := by
    have heq : Matrix.submatrix (Matrix.submatrix A ![r0, a, b, c, d] ![0, a, b, c, d])
        (Fin.succAbove 0) Fin.succ = sub4 A a b c d := by
      rw [Matrix.submatrix_submatrix]; unfold sub4; rfl
    rw [heq, det_sub4_eq_pf4_sq A hA a b c d]
  have h1 : (Matrix.submatrix (Matrix.submatrix A ![r0, a, b, c, d] ![0, a, b, c, d])
      (Fin.succAbove 1) Fin.succ).det =
      pf4 (A r0 b) (A c d) (A r0 c) (A b d) (A r0 d) (A b c) *
      pf4 (A a b) (A c d) (A a c) (A b d) (A a d) (A b c) := by
    have heq : Matrix.submatrix (Matrix.submatrix A ![r0, a, b, c, d] ![0, a, b, c, d])
        (Fin.succAbove 1) Fin.succ = Matrix.submatrix A ![r0, b, c, d] ![a, b, c, d] := by
      rw [Matrix.submatrix_submatrix]
      congr 1; ext i; fin_cases i <;> rfl
    rw [heq, det_cross4_eq_pf4_mul A hA r0 a b c d]
  have h2 : (Matrix.submatrix (Matrix.submatrix A ![r0, a, b, c, d] ![0, a, b, c, d])
      (Fin.succAbove 2) Fin.succ).det =
      pf4 (A r0 a) (A c d) (A r0 c) (A a d) (A r0 d) (A a c) *
        pf4 (A a b) (A c d) (A a c) (A b d) (A a d) (A b c) := by
    have heq : Matrix.submatrix (Matrix.submatrix A ![r0, a, b, c, d] ![0, a, b, c, d])
        (Fin.succAbove 2) Fin.succ =
        Matrix.submatrix (Matrix.submatrix A ![r0, a, c, d] ![b, a, c, d]) id (Equiv.swap (0 : Fin 4) 1 : Equiv.Perm (Fin 4)) := by
      rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute', Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      det_cross4_eq_pf4_mul A hA r0 b a c d]
    have hpf : pf4 (A b a) (A c d) (A b c) (A a d) (A b d) (A a c) =
        -pf4 (A a b) (A c d) (A a c) (A b d) (A a d) (A b c) := by
      unfold pf4; rw [hA.2 a b]; ring
    rw [hpf]; try ring
  have h3 : (Matrix.submatrix (Matrix.submatrix A ![r0, a, b, c, d] ![0, a, b, c, d])
      (Fin.succAbove 3) Fin.succ).det =
      pf4 (A r0 a) (A b d) (A r0 b) (A a d) (A r0 d) (A a b) *
      pf4 (A a b) (A c d) (A a c) (A b d) (A a d) (A b c) := by
    have heq : Matrix.submatrix (Matrix.submatrix A ![r0, a, b, c, d] ![0, a, b, c, d])
        (Fin.succAbove 3) Fin.succ =
        Matrix.submatrix (Matrix.submatrix A ![r0, a, b, d] ![c, a, b, d]) id
          ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4) := by
      rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute', map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
    simp only [mul_neg, neg_neg, mul_one, Units.val_one, Int.cast_one, one_mul,
      det_cross4_eq_pf4_mul A hA r0 c a b d]
    have hpf : pf4 (A c a) (A b d) (A c b) (A a d) (A c d) (A a b) =
        pf4 (A a b) (A c d) (A a c) (A b d) (A a d) (A b c) := by
      unfold pf4; rw [hA.2 a c, hA.2 b c]; ring
    rw [hpf]; try ring
  have h4 : (Matrix.submatrix (Matrix.submatrix A ![r0, a, b, c, d] ![0, a, b, c, d])
      (Fin.succAbove 4) Fin.succ).det =
      pf4 (A r0 a) (A b c) (A r0 b) (A a c) (A r0 c) (A a b) *
        pf4 (A a b) (A c d) (A a c) (A b d) (A a d) (A b c) := by
    have heq : Matrix.submatrix (Matrix.submatrix A ![r0, a, b, c, d] ![0, a, b, c, d])
        (Fin.succAbove 4) Fin.succ =
        Matrix.submatrix (Matrix.submatrix A ![r0, a, b, c] ![d, a, b, c]) id
          ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3 : Equiv.Perm (Fin 4)) : Fin 4 → Fin 4) := by
      rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute', map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
    simp only [mul_neg, neg_mul, neg_neg, mul_one, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, det_cross4_eq_pf4_mul A hA r0 d a b c]
    have hpf : pf4 (A d a) (A b c) (A d b) (A a c) (A d c) (A a b) =
        -pf4 (A a b) (A c d) (A a c) (A b d) (A a d) (A b c) := by
      unfold pf4; rw [hA.2 a d, hA.2 b d, hA.2 c d]; ring
    rw [hpf]; try ring
  have hd4 : (![r0, a, b, c, d] : Fin 5 → Fin 6) 4 = d := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Matrix.submatrix_apply, hd4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    h0, h1, h2, h3, h4, hA.2 0 r0, hA.2 0 a, hA.2 0 b, hA.2 0 c, hA.2 0 d]
  norm_num
  ring

/-- Cayley (1849) `6 x 6` alternating determinant identity: `A.det = (pf6 A)^2` over any
commutative ring `R`, proved via Jacobi's Pfaffian cofactor factorization. -/
theorem det_matrix6_eq_pf6_sq {R : Type*} [CommRing R] (A : Matrix (Fin 6) (Fin 6) R)
    (hA : IsAlternating A) :
    A.det = (pf6 A) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_six]
  have hc1 : (A.submatrix Fin.succ (Fin.succAbove 1)).det =
      -(pf4 (A 2 3) (A 4 5) (A 2 4) (A 3 5) (A 2 5) (A 3 4)) * pf6 A := by
    have heq : A.submatrix Fin.succ (Fin.succAbove 1) =
        Matrix.submatrix A ![1, 2, 3, 4, 5] ![0, 2, 3, 4, 5] := by
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, det_sub5_col0_factor A hA 1 2 3 4 5]
    unfold pf6; ring
  have hc2 : (A.submatrix Fin.succ (Fin.succAbove 2)).det =
      -(pf4 (A 1 3) (A 4 5) (A 1 4) (A 3 5) (A 1 5) (A 3 4)) * pf6 A := by
    have heq : A.submatrix Fin.succ (Fin.succAbove 2) =
        Matrix.submatrix (Matrix.submatrix A ![2, 1, 3, 4, 5] ![0, 1, 3, 4, 5])
          (Equiv.swap (0 : Fin 5) 1 : Equiv.Perm (Fin 5)) id := by
      rw [Matrix.submatrix_submatrix]
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1)]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      det_sub5_col0_factor A hA 2 1 3 4 5]
    have hp : (A 0 2 * pf4 (A 1 3) (A 4 5) (A 1 4) (A 3 5) (A 1 5) (A 3 4)
        - A 0 1 * pf4 (A 2 3) (A 4 5) (A 2 4) (A 3 5) (A 2 5) (A 3 4)
        + A 0 3 * pf4 (A 2 1) (A 4 5) (A 2 4) (A 1 5) (A 2 5) (A 1 4)
        - A 0 4 * pf4 (A 2 1) (A 3 5) (A 2 3) (A 1 5) (A 2 5) (A 1 3)
        + A 0 5 * pf4 (A 2 1) (A 3 4) (A 2 3) (A 1 4) (A 2 4) (A 1 3)) = -pf6 A := by
      unfold pf6 pf4; simp only [hA.2 1 2]; ring
    rw [hp]; try ring
  have hc3 : (A.submatrix Fin.succ (Fin.succAbove 3)).det =
      -(pf4 (A 1 2) (A 4 5) (A 1 4) (A 2 5) (A 1 5) (A 2 4)) * pf6 A := by
    have heq : A.submatrix Fin.succ (Fin.succAbove 3) =
        Matrix.submatrix (Matrix.submatrix A ![3, 1, 2, 4, 5] ![0, 1, 2, 4, 5])
          ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 : Equiv.Perm (Fin 5)) : Fin 5 → Fin 5) id := by
      rw [Matrix.submatrix_submatrix]
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
    simp only [mul_neg, neg_neg, mul_one, Units.val_one, Int.cast_one, one_mul,
      det_sub5_col0_factor A hA 3 1 2 4 5]
    have hp : (A 0 3 * pf4 (A 1 2) (A 4 5) (A 1 4) (A 2 5) (A 1 5) (A 2 4)
        - A 0 1 * pf4 (A 3 2) (A 4 5) (A 3 4) (A 2 5) (A 3 5) (A 2 4)
        + A 0 2 * pf4 (A 3 1) (A 4 5) (A 3 4) (A 1 5) (A 3 5) (A 1 4)
        - A 0 4 * pf4 (A 3 1) (A 2 5) (A 3 2) (A 1 5) (A 3 5) (A 1 2)
        + A 0 5 * pf4 (A 3 1) (A 2 4) (A 3 2) (A 1 4) (A 3 4) (A 1 2)) = pf6 A := by
      unfold pf6 pf4; simp only [hA.2 1 3, hA.2 2 3]; ring
    rw [hp]; try ring
  have hc4 : (A.submatrix Fin.succ (Fin.succAbove 4)).det =
      -(pf4 (A 1 2) (A 3 5) (A 1 3) (A 2 5) (A 1 5) (A 2 3)) * pf6 A := by
    have heq : A.submatrix Fin.succ (Fin.succAbove 4) =
        Matrix.submatrix (Matrix.submatrix A ![4, 1, 2, 3, 5] ![0, 1, 2, 3, 5])
          ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 : Equiv.Perm (Fin 5)) : Fin 5 → Fin 5) id := by
      rw [Matrix.submatrix_submatrix]
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
    simp only [mul_neg, neg_mul, neg_neg, mul_one, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, det_sub5_col0_factor A hA 4 1 2 3 5]
    have hp : (A 0 4 * pf4 (A 1 2) (A 3 5) (A 1 3) (A 2 5) (A 1 5) (A 2 3)
        - A 0 1 * pf4 (A 4 2) (A 3 5) (A 4 3) (A 2 5) (A 4 5) (A 2 3)
        + A 0 2 * pf4 (A 4 1) (A 3 5) (A 4 3) (A 1 5) (A 4 5) (A 1 3)
        - A 0 3 * pf4 (A 4 1) (A 2 5) (A 4 2) (A 1 5) (A 4 5) (A 1 2)
        + A 0 5 * pf4 (A 4 1) (A 2 3) (A 4 2) (A 1 3) (A 4 3) (A 1 2)) = -pf6 A := by
      unfold pf6 pf4; simp only [hA.2 1 4, hA.2 2 4, hA.2 3 4]; ring
    rw [hp]; try ring
  have hc5 : (A.submatrix Fin.succ (Fin.succAbove 5)).det =
      -(pf4 (A 1 2) (A 3 4) (A 1 3) (A 2 4) (A 1 4) (A 2 3)) * pf6 A := by
    have heq : A.submatrix Fin.succ (Fin.succAbove 5) =
        Matrix.submatrix (Matrix.submatrix A ![5, 1, 2, 3, 4] ![0, 1, 2, 3, 4])
          ((Equiv.swap (0 : Fin 5) 1 * Equiv.swap (1 : Fin 5) 2 * Equiv.swap (2 : Fin 5) 3 * Equiv.swap (3 : Fin 5) 4 : Equiv.Perm (Fin 5)) : Fin 5 → Fin 5) id := by
      rw [Matrix.submatrix_submatrix]
      congr 1 <;> (ext i; fin_cases i <;> rfl)
    rw [heq, Matrix.det_permute, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
    simp only [mul_neg, neg_neg, mul_one, Units.val_one, Int.cast_one, one_mul,
      det_sub5_col0_factor A hA 5 1 2 3 4]
    have hp : (A 0 5 * pf4 (A 1 2) (A 3 4) (A 1 3) (A 2 4) (A 1 4) (A 2 3)
        - A 0 1 * pf4 (A 5 2) (A 3 4) (A 5 3) (A 2 4) (A 5 4) (A 2 3)
        + A 0 2 * pf4 (A 5 1) (A 3 4) (A 5 3) (A 1 4) (A 5 4) (A 1 3)
        - A 0 3 * pf4 (A 5 1) (A 2 4) (A 5 2) (A 1 4) (A 5 4) (A 1 2)
        + A 0 4 * pf4 (A 5 1) (A 2 3) (A 5 2) (A 1 3) (A 5 3) (A 1 2)) = pf6 A := by
      unfold pf6 pf4; simp only [hA.2 1 5, hA.2 2 5, hA.2 3 5, hA.2 4 5]; ring
    rw [hp]; try ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, hA.1 0, hc1, hc2, hc3, hc4, hc5]
  have h3 : (3 : Fin 6).val = 3 := rfl
  have h4 : (4 : Fin 6).val = 4 := rfl
  have h5 : (5 : Fin 6).val = 5 := rfl
  rw [h3, h4, h5]
  have hlin :
      (-1 : R) ^ 0 * 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det +
      (-1 : R) ^ 1 * A 0 1 * (-(pf4 (A 2 3) (A 4 5) (A 2 4) (A 3 5) (A 2 5) (A 3 4)) * pf6 A) +
      (-1 : R) ^ 2 * A 0 2 * (-(pf4 (A 1 3) (A 4 5) (A 1 4) (A 3 5) (A 1 5) (A 3 4)) * pf6 A) +
      (-1 : R) ^ 3 * A 0 3 * (-(pf4 (A 1 2) (A 4 5) (A 1 4) (A 2 5) (A 1 5) (A 2 4)) * pf6 A) +
      (-1 : R) ^ 4 * A 0 4 * (-(pf4 (A 1 2) (A 3 5) (A 1 3) (A 2 5) (A 1 5) (A 2 3)) * pf6 A) +
      (-1 : R) ^ 5 * A 0 5 * (-(pf4 (A 1 2) (A 3 4) (A 1 3) (A 2 4) (A 1 4) (A 2 3)) * pf6 A) =
      (A 0 1 * pf4 (A 2 3) (A 4 5) (A 2 4) (A 3 5) (A 2 5) (A 3 4)
       - A 0 2 * pf4 (A 1 3) (A 4 5) (A 1 4) (A 3 5) (A 1 5) (A 3 4)
       + A 0 3 * pf4 (A 1 2) (A 4 5) (A 1 4) (A 2 5) (A 1 5) (A 2 4)
       - A 0 4 * pf4 (A 1 2) (A 3 5) (A 1 3) (A 2 5) (A 1 5) (A 2 3)
       + A 0 5 * pf4 (A 1 2) (A 3 4) (A 1 3) (A 2 4) (A 1 4) (A 2 3)) * pf6 A := by ring
  rw [hlin, ← pf6]; ring

/-- Over an integral domain, `A.det = 0 ↔ pf6 A = 0`. -/
theorem det_matrix6_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin 6) (Fin 6) R) (hA : IsAlternating A) :
    A.det = 0 ↔ pf6 A = 0 := by
  rw [det_matrix6_eq_pf6_sq A hA, sq_eq_zero_iff]

/-! ## Noble-Williams `n = 6` Universal Non-Representability Theorems (Over Any `IsDomain R`) -/

/-- **Noble-Williams `C2_25b` Obstruction (`mask = 459483256729276457`)**:
No alternating `6 x 6` matrix over any commutative integral domain `R` (of any characteristic)
can realize the principal-minor support of `C2_25b`. -/
theorem noble_williams_n6_C2_not_representable {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin 6) (Fin 6) R) (hA : IsAlternating A)
    (h02_ne : (sub2 A 0 2).det ≠ 0)
    (h1345_ne : (sub4 A 1 3 4 5).det ≠ 0)
    (h12 : (sub2 A 1 2).det = 0)
    (h03 : (sub2 A 0 3).det = 0)
    (h13 : (sub2 A 1 3).det = 0)
    (h45 : (sub2 A 4 5).det = 0)
    (h0145 : (sub4 A 0 1 4 5).det = 0)
    (h2345 : (sub4 A 2 3 4 5).det = 0)
    (h6 : A.det = 0) :
    False := by
  have ha02 : A 0 2 ≠ 0 := mt (det_sub2_eq_zero_iff A hA 0 2).mpr h02_ne
  have hpf1345 : pf4 (A 1 3) (A 4 5) (A 1 4) (A 3 5) (A 1 5) (A 3 4) ≠ 0 :=
    mt (det_sub4_eq_zero_iff A hA 1 3 4 5).mpr h1345_ne
  have ha12 : A 1 2 = 0 := (det_sub2_eq_zero_iff A hA 1 2).mp h12
  have ha03 : A 0 3 = 0 := (det_sub2_eq_zero_iff A hA 0 3).mp h03
  have ha13 : A 1 3 = 0 := (det_sub2_eq_zero_iff A hA 1 3).mp h13
  have ha45 : A 4 5 = 0 := (det_sub2_eq_zero_iff A hA 4 5).mp h45
  have hpf0145 : pf4 (A 0 1) (A 4 5) (A 0 4) (A 1 5) (A 0 5) (A 1 4) = 0 :=
    (det_sub4_eq_zero_iff A hA 0 1 4 5).mp h0145
  have hpf2345 : pf4 (A 2 3) (A 4 5) (A 2 4) (A 3 5) (A 2 5) (A 3 4) = 0 :=
    (det_sub4_eq_zero_iff A hA 2 3 4 5).mp h2345
  have hpf6 : pf6 A = 0 := (det_matrix6_eq_zero_iff A hA).mp h6
  have h0145_eq : A 0 5 * A 1 4 = A 0 4 * A 1 5 := by
    unfold pf4 at hpf0145
    rw [ha45] at hpf0145
    linear_combination hpf0145
  have hpf6_eq : pf6 A = -(A 0 2 * pf4 (A 1 3) (A 4 5) (A 1 4) (A 3 5) (A 1 5) (A 3 4)) := by
    unfold pf6
    rw [hpf2345, ha12, ha03, ha13, ha45]
    unfold pf4
    linear_combination A 2 3 * h0145_eq
  rw [hpf6_eq] at hpf6
  have hprod : A 0 2 * pf4 (A 1 3) (A 4 5) (A 1 4) (A 3 5) (A 1 5) (A 3 4) = 0 :=
    neg_eq_zero.mp hpf6
  exact mul_ne_zero ha02 hpf1345 hprod

/-- **Noble-Williams `C1_25a` Octahedron `K_{2,2,2}` Obstruction (`mask = 459483256729241185`)**:
No alternating `6 x 6` matrix over any commutative integral domain `R` (of any characteristic)
can realize the principal-minor support of `C1_25a`. -/
theorem noble_williams_n6_C1_octahedron_not_representable {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin 6) (Fin 6) R) (hA : IsAlternating A)
    (h0124_ne : (sub4 A 0 1 2 4).det ≠ 0)
    (h1235_ne : (sub4 A 1 2 3 5).det ≠ 0)
    (h1345_ne : (sub4 A 1 3 4 5).det ≠ 0)
    (h01 : (sub2 A 0 1).det = 0)
    (h23 : (sub2 A 2 3).det = 0)
    (h45 : (sub2 A 4 5).det = 0)
    (h0123 : (sub4 A 0 1 2 3).det = 0)
    (h0145 : (sub4 A 0 1 4 5).det = 0)
    (h2345 : (sub4 A 2 3 4 5).det = 0)
    (h6 : A.det = 0) :
    False := by
  have ha01 : A 0 1 = 0 := (det_sub2_eq_zero_iff A hA 0 1).mp h01
  have ha23 : A 2 3 = 0 := (det_sub2_eq_zero_iff A hA 2 3).mp h23
  have ha45 : A 4 5 = 0 := (det_sub2_eq_zero_iff A hA 4 5).mp h45
  have hb1 : A 0 3 * A 1 2 = A 0 2 * A 1 3 := by
    have h := (det_sub4_eq_zero_iff A hA 0 1 2 3).mp h0123
    unfold pf4 at h; rw [ha01, ha23] at h; linear_combination h
  have hb2 : A 0 5 * A 1 4 = A 0 4 * A 1 5 := by
    have h := (det_sub4_eq_zero_iff A hA 0 1 4 5).mp h0145
    unfold pf4 at h; rw [ha01, ha45] at h; linear_combination h
  have hb3 : A 2 4 * A 3 5 = A 2 5 * A 3 4 := by
    have h := (det_sub4_eq_zero_iff A hA 2 3 4 5).mp h2345
    unfold pf4 at h; rw [ha23, ha45] at h; linear_combination -h
  have hpf0124 : A 0 4 * A 1 2 - A 0 2 * A 1 4 ≠ 0 := by
    have h := mt (det_sub4_eq_zero_iff A hA 0 1 2 4).mpr h0124_ne
    unfold pf4 at h; rw [ha01] at h
    intro hz; apply h; linear_combination hz
  have hpf1235 : A 1 2 * A 3 5 - A 1 3 * A 2 5 ≠ 0 := by
    have h := mt (det_sub4_eq_zero_iff A hA 1 2 3 5).mpr h1235_ne
    unfold pf4 at h; rw [ha23] at h
    intro hz; apply h; linear_combination hz
  have hpf1345 : A 1 5 * A 3 4 - A 1 4 * A 3 5 ≠ 0 := by
    have h := mt (det_sub4_eq_zero_iff A hA 1 3 4 5).mpr h1345_ne
    unfold pf4 at h; rw [ha45] at h
    intro hz; apply h; linear_combination hz
  have hpf6 : pf6 A = 0 := (det_matrix6_eq_zero_iff A hA).mp h6
  let w1345 := A 1 5 * A 3 4 - A 1 4 * A 3 5
  let w1235 := A 1 2 * A 3 5 - A 1 3 * A 2 5
  let s1245 := A 1 5 * A 2 4 - A 1 4 * A 2 5
  let s1234 := A 1 2 * A 3 4 - A 1 3 * A 2 4
  have hs1 : s1245 * A 3 5 = w1345 * A 2 5 := by
    dsimp only [s1245, w1345]; linear_combination A 1 5 * hb3
  have hs2 : s1234 * A 3 5 = w1235 * A 3 4 := by
    dsimp only [s1234, w1235]; linear_combination -A 1 3 * hb3
  have hpartA : (A 1 2 * A 3 5) * (-A 0 2 * w1345 + A 0 3 * s1245) =
      -A 0 2 * (w1235 * w1345) := by
    linear_combination A 0 3 * A 1 2 * hs1 + A 2 5 * w1345 * hb1
  have hpartB : (A 1 4 * A 3 5) * (-A 0 4 * w1235 + A 0 5 * s1234) =
      A 0 4 * (w1235 * w1345) := by
    linear_combination A 0 5 * A 1 4 * hs2 + A 3 4 * w1235 * hb2
  have hsplit : pf6 A = (-A 0 2 * w1345 + A 0 3 * s1245) + (-A 0 4 * w1235 + A 0 5 * s1234) := by
    unfold pf6 pf4; rw [ha01, ha23, ha45]
    dsimp only [w1345, w1235, s1245, s1234]; ring
  have hprod_eq :
      (A 1 4 * (A 1 2 * A 3 5)) * pf6 A =
      (A 0 4 * A 1 2 - A 0 2 * A 1 4) * (w1235 * w1345) := by
    rw [hsplit, mul_add]
    have hA2 : (A 1 4 * (A 1 2 * A 3 5)) * (-A 0 2 * w1345 + A 0 3 * s1245) =
        -(A 0 2 * A 1 4) * (w1235 * w1345) := by
      linear_combination A 1 4 * hpartA
    have hB2 : (A 1 4 * (A 1 2 * A 3 5)) * (-A 0 4 * w1235 + A 0 5 * s1234) =
        (A 0 4 * A 1 2) * (w1235 * w1345) := by
      linear_combination A 1 2 * hpartB
    rw [hA2, hB2]; ring
  rw [hpf6, mul_zero] at hprod_eq
  exact mul_ne_zero hpf0124 (mul_ne_zero hpf1235 hpf1345) hprod_eq.symm

/-! ## Explicit `ZMod 7` Witness for `F7_27` (`mask = 461735056542959201`, 27 feasible / 5 zero) -/

/-- Explicit `6 x 6` alternating matrix over `ZMod 7` realizing `mask = 461735056542959201`. -/
def f7Witness : Matrix (Fin 6) (Fin 6) (ZMod 7) :=
  Matrix.of fun i j => match i.1, j.1 with
  | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 1
  | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 4
  | 2, 0 => 6 | 2, 1 => 6 | 2, 4 => 1 | 2, 5 => 3
  | 3, 0 => 6 | 3, 1 => 5 | 3, 4 => 5 | 3, 5 => 1
  | 4, 0 => 6 | 4, 1 => 4 | 4, 2 => 6 | 4, 3 => 2
  | 5, 0 => 6 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 6
  | _, _ => 0

theorem f7Witness_isAlternating : IsAlternating f7Witness := by
  constructor <;> decide

/-- All 5 zero even-cardinality principal minors of `f7Witness` over `ZMod 7`. -/
theorem f7Witness_zero_minors :
    (sub2 f7Witness 0 1).det = 0 ∧
    (sub2 f7Witness 2 3).det = 0 ∧
    (sub2 f7Witness 4 5).det = 0 ∧
    (sub4 f7Witness 2 3 4 5).det = 0 ∧
    f7Witness.det = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [det_sub2_eq_sq f7Witness f7Witness_isAlternating]; simp [f7Witness]
  · rw [det_sub2_eq_sq f7Witness f7Witness_isAlternating]; simp [f7Witness]
  · rw [det_sub2_eq_sq f7Witness f7Witness_isAlternating]; simp [f7Witness]
  · rw [det_sub4_eq_pf4_sq f7Witness f7Witness_isAlternating]; simp [pf4, f7Witness]; decide
  · rw [det_matrix6_eq_pf6_sq f7Witness f7Witness_isAlternating]; simp [pf6, pf4, f7Witness]; decide

/-- All 12 nonzero `2 x 2` principal minors of `f7Witness` over `ZMod 7`. -/
theorem f7Witness_nonzero_2_minors :
    (sub2 f7Witness 0 2).det ≠ 0 ∧ (sub2 f7Witness 0 3).det ≠ 0 ∧
    (sub2 f7Witness 0 4).det ≠ 0 ∧ (sub2 f7Witness 0 5).det ≠ 0 ∧
    (sub2 f7Witness 1 2).det ≠ 0 ∧ (sub2 f7Witness 1 3).det ≠ 0 ∧
    (sub2 f7Witness 1 4).det ≠ 0 ∧ (sub2 f7Witness 1 5).det ≠ 0 ∧
    (sub2 f7Witness 2 4).det ≠ 0 ∧ (sub2 f7Witness 2 5).det ≠ 0 ∧
    (sub2 f7Witness 3 4).det ≠ 0 ∧ (sub2 f7Witness 3 5).det ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [det_sub2_eq_sq f7Witness f7Witness_isAlternating]; simp [f7Witness]; decide)

private theorem f7_sub4_ne (i j k l : Fin 6)
    (h : (pf4 (f7Witness i j) (f7Witness k l) (f7Witness i k)
      (f7Witness j l) (f7Witness i l) (f7Witness j k)) ^ 2 ≠ 0) :
    (sub4 f7Witness i j k l).det ≠ 0 := by
  rw [det_sub4_eq_pf4_sq f7Witness f7Witness_isAlternating]; exact h

private theorem f7Witness_nonzero_4_minors_a :
    (sub4 f7Witness 0 1 2 3).det ≠ 0 ∧ (sub4 f7Witness 0 1 2 4).det ≠ 0 ∧
    (sub4 f7Witness 0 1 2 5).det ≠ 0 ∧ (sub4 f7Witness 0 1 3 4).det ≠ 0 ∧
    (sub4 f7Witness 0 1 3 5).det ≠ 0 ∧ (sub4 f7Witness 0 1 4 5).det ≠ 0 ∧
    (sub4 f7Witness 0 2 3 4).det ≠ 0 :=
  ⟨f7_sub4_ne 0 1 2 3 (by decide), f7_sub4_ne 0 1 2 4 (by decide),
   f7_sub4_ne 0 1 2 5 (by decide), f7_sub4_ne 0 1 3 4 (by decide),
   f7_sub4_ne 0 1 3 5 (by decide), f7_sub4_ne 0 1 4 5 (by decide),
   f7_sub4_ne 0 2 3 4 (by decide)⟩

private theorem f7Witness_nonzero_4_minors_b1 :
    (sub4 f7Witness 0 2 3 5).det ≠ 0 ∧ (sub4 f7Witness 0 2 4 5).det ≠ 0 ∧
    (sub4 f7Witness 0 3 4 5).det ≠ 0 ∧ (sub4 f7Witness 1 2 3 4).det ≠ 0 :=
  ⟨f7_sub4_ne 0 2 3 5 (by decide), f7_sub4_ne 0 2 4 5 (by decide),
   f7_sub4_ne 0 3 4 5 (by decide), f7_sub4_ne 1 2 3 4 (by decide)⟩

private theorem f7Witness_nonzero_4_minors_b2 :
    (sub4 f7Witness 1 2 3 5).det ≠ 0 ∧ (sub4 f7Witness 1 2 4 5).det ≠ 0 ∧
    (sub4 f7Witness 1 3 4 5).det ≠ 0 :=
  ⟨f7_sub4_ne 1 2 3 5 (by decide), f7_sub4_ne 1 2 4 5 (by decide),
   f7_sub4_ne 1 3 4 5 (by decide)⟩

private theorem f7Witness_nonzero_4_minors_b :
    (sub4 f7Witness 0 2 3 5).det ≠ 0 ∧ (sub4 f7Witness 0 2 4 5).det ≠ 0 ∧
    (sub4 f7Witness 0 3 4 5).det ≠ 0 ∧ (sub4 f7Witness 1 2 3 4).det ≠ 0 ∧
    (sub4 f7Witness 1 2 3 5).det ≠ 0 ∧ (sub4 f7Witness 1 2 4 5).det ≠ 0 ∧
    (sub4 f7Witness 1 3 4 5).det ≠ 0 := by
  rcases f7Witness_nonzero_4_minors_b1 with ⟨h8, h9, h10, h11⟩
  rcases f7Witness_nonzero_4_minors_b2 with ⟨h12, h13, h14⟩
  exact ⟨h8, h9, h10, h11, h12, h13, h14⟩

/-- All 14 nonzero `4 x 4` principal minors of `f7Witness` over `ZMod 7`. -/
theorem f7Witness_nonzero_4_minors :
    (sub4 f7Witness 0 1 2 3).det ≠ 0 ∧ (sub4 f7Witness 0 1 2 4).det ≠ 0 ∧
    (sub4 f7Witness 0 1 2 5).det ≠ 0 ∧ (sub4 f7Witness 0 1 3 4).det ≠ 0 ∧
    (sub4 f7Witness 0 1 3 5).det ≠ 0 ∧ (sub4 f7Witness 0 1 4 5).det ≠ 0 ∧
    (sub4 f7Witness 0 2 3 4).det ≠ 0 ∧ (sub4 f7Witness 0 2 3 5).det ≠ 0 ∧
    (sub4 f7Witness 0 2 4 5).det ≠ 0 ∧ (sub4 f7Witness 0 3 4 5).det ≠ 0 ∧
    (sub4 f7Witness 1 2 3 4).det ≠ 0 ∧ (sub4 f7Witness 1 2 3 5).det ≠ 0 ∧
    (sub4 f7Witness 1 2 4 5).det ≠ 0 ∧ (sub4 f7Witness 1 3 4 5).det ≠ 0 := by
  rcases f7Witness_nonzero_4_minors_a with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rcases f7Witness_nonzero_4_minors_b with ⟨h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- `F7_27` (`mask = 461735056542959201`) is NOT representable over `ZMod 2`: the four
nonzero entries `(0,2), (0,3), (1,2), (1,3)` are forced to `1`, making `det(sub4 0 1 2 3) = 0`. -/
theorem f7_class_not_representable_over_ZMod2
    (A : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hA : IsAlternating A)
    (h01 : (sub2 A 0 1).det = 0)
    (h23 : (sub2 A 2 3).det = 0)
    (h02_ne : (sub2 A 0 2).det ≠ 0)
    (h03_ne : (sub2 A 0 3).det ≠ 0)
    (h12_ne : (sub2 A 1 2).det ≠ 0)
    (h13_ne : (sub2 A 1 3).det ≠ 0)
    (h0123_ne : (sub4 A 0 1 2 3).det ≠ 0) :
    False := by
  have hz2_sq0 : ∀ x : ZMod 2, x ^ 2 = 0 → x = 0 := by decide
  have hz2_sq1 : ∀ x : ZMod 2, x ^ 2 ≠ 0 → x = 1 := by decide
  rw [det_sub2_eq_sq A hA 0 1] at h01
  rw [det_sub2_eq_sq A hA 2 3] at h23
  rw [det_sub2_eq_sq A hA 0 2] at h02_ne
  rw [det_sub2_eq_sq A hA 0 3] at h03_ne
  rw [det_sub2_eq_sq A hA 1 2] at h12_ne
  rw [det_sub2_eq_sq A hA 1 3] at h13_ne
  have ha01 : A 0 1 = 0 := hz2_sq0 _ h01
  have ha23 : A 2 3 = 0 := hz2_sq0 _ h23
  have ha02 : A 0 2 = 1 := hz2_sq1 _ h02_ne
  have ha03 : A 0 3 = 1 := hz2_sq1 _ h03_ne
  have ha12 : A 1 2 = 1 := hz2_sq1 _ h12_ne
  have ha13 : A 1 3 = 1 := hz2_sq1 _ h13_ne
  apply h0123_ne
  rw [det_sub4_eq_pf4_sq A hA 0 1 2 3]
  unfold pf4
  rw [ha01, ha23, ha02, ha03, ha12, ha13]
  ring

#print axioms det_sub2_eq_sq
#print axioms det_sub2_eq_zero_iff
#print axioms det_sub4_eq_pf4_sq
#print axioms det_sub4_eq_zero_iff
#print axioms det_cross4_eq_pf4_mul
#print axioms det_matrix6_eq_pf6_sq
#print axioms det_matrix6_eq_zero_iff
#print axioms noble_williams_n6_C2_not_representable
#print axioms noble_williams_n6_C1_octahedron_not_representable
#print axioms f7Witness_isAlternating
#print axioms f7Witness_zero_minors
#print axioms f7Witness_nonzero_2_minors
#print axioms f7Witness_nonzero_4_minors
#print axioms f7_class_not_representable_over_ZMod2

end NobleWilliamsDeltaMatroidN6
