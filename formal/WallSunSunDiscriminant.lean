import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Algebra.QuadraticAlgebra.Int

/-!
# Proofs of `QuadraticAlgebra.discr_rat_of_modEq_one` and `QuadraticAlgebra.discr_rat_of_not_modEq_one`

Target: `google-deepmind/formal-conjectures`,
`FormalConjectures/Wikipedia/WallSunSun.lean` (blob `def3c3d803c685901f6dbb38fecb6f772d9c0e57`).

What this file proves:
- `QuadraticAlgebra.discr_rat_of_modEq_one`: for every squarefree integer `d ≠ 1` with
  `d ≡ 1 [ZMOD 4]`, `NumberField.discr (QuadraticAlgebra ℚ d 0) = d`.
- `QuadraticAlgebra.discr_rat_of_not_modEq_one`: for every squarefree integer `d ≠ 1` with
  `¬ d ≡ 1 [ZMOD 4]`, `NumberField.discr (QuadraticAlgebra ℚ d 0) = 4 * d`.

What this file does NOT prove:
- The open Wall-Sun-Sun prime infinitude conjectures.
- `Algebra.exists_quadraticAlgebra_of_isQuadraticExtension` (covered by upstream PR #9240).
- No `sorry`, no `native_decide`, no finite-point-only checks; universal proof over all squarefree `d ≠ 1`.
-/

open Algebra (IsQuadraticExtension)
open NumberField

private instance quadraticAlgebra_instIsQuadraticExtension (a b : ℚ)
    [Fact (∀ r : ℚ, r ^ 2 ≠ a + b * r)] :
    IsQuadraticExtension ℚ (QuadraticAlgebra ℚ a b) where
  finrank_eq_two' := QuadraticAlgebra.finrank_eq_two a b

private instance isQuadraticExtension_to_numberField (K : Type*) [Field K] [CharZero K]
    [IsQuadraticExtension ℚ K] : NumberField K where
  to_finiteDimensional := .of_finrank_pos <| by
    rw [IsQuadraticExtension.finrank_eq_two ℚ K]; norm_num

namespace QuadraticAlgebra

private lemma not_isSquare_rat_of_squarefree_ne_one {d : ℤ} (hsq : Squarefree d) (hd1 : d ≠ 1) :
    ∀ r : ℚ, r ^ 2 ≠ (d : ℚ) + 0 * r := by
  intro r hr
  rw [zero_mul, add_zero] at hr
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  have hrat : (r.num : ℚ) ^ 2 = (d : ℚ) * (r.den : ℚ) ^ 2 := by
    rw [hq, div_pow] at hr
    exact (div_eq_iff (pow_ne_zero 2 hden0)).mp hr
  have hint : r.num ^ 2 = d * (r.den : ℤ) ^ 2 := by exact_mod_cast hrat
  have hcop : IsCoprime r.num (r.den : ℤ) := Rat.isCoprime_num_den r
  have hden_dvd : (r.den : ℤ) ^ 2 ∣ r.num ^ 2 := ⟨d, by linarith⟩
  have hcop2 : IsCoprime ((r.den : ℤ) ^ 2) (r.num ^ 2) := (hcop.symm.pow_left).pow_right
  have hden_u : IsUnit ((r.den : ℤ) ^ 2) :=
    isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_right (by simpa using dvd_mul_of_dvd_right hden_dvd (1 : ℤ)))
  have hden1 : (r.den : ℤ) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hden_u with h | h
    · exact h
    · nlinarith [sq_nonneg (r.den : ℤ)]
  have hd_sq : d = r.num ^ 2 := by rw [hden1, mul_one] at hint; exact hint.symm
  have hu : IsUnit r.num := hsq r.num ⟨1, by linarith⟩
  have hrnum_sq : r.num ^ 2 = 1 := Int.isUnit_sq hu
  exact hd1 (by linarith)

private instance instFactNotSqOfSquarefree {d : ℤ} [Fact <| Squarefree d] [Fact <| d ≠ 1] :
    Fact (∀ r : ℚ, r ^ 2 ≠ (d : ℚ) + 0 * r) :=
  ⟨not_isSquare_rat_of_squarefree_ne_one Fact.out Fact.out⟩

private lemma algebra_trace_int (a b : ℤ) (x : QuadraticAlgebra ℤ a b) :
    Algebra.trace ℤ (QuadraticAlgebra ℤ a b) x = 2 * x.re + b * x.im := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a b) x,
    Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply,
    QuadraticAlgebra.basis_apply_zero, QuadraticAlgebra.basis_apply_one,
    QuadraticAlgebra.basis_repr_apply]
  ring

private lemma algebra_discr_basis_int (a b : ℤ) :
    Algebra.discr ℤ (QuadraticAlgebra.basis (R := ℤ) (a := a) (b := b)) =
      QuadraticAlgebra.discr a b := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    QuadraticAlgebra.basis_apply_zero, QuadraticAlgebra.basis_apply_one,
    algebra_trace_int, QuadraticAlgebra.discr_def, sq]
  ring

private lemma numberField_discr_eq_discr {a b : ℤ}
    (hF : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b))
    [Fact (∀ r : ℚ, r ^ 2 ≠ (a : ℚ) + (b : ℚ) * r)] :
    NumberField.discr (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) = QuadraticAlgebra.discr a b := by
  let e : QuadraticAlgebra ℤ a b ≃ₐ[ℤ]
      NumberField.RingOfIntegers (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) :=
    QuadraticAlgebra.Int.algEquivIntegralClosure hF
  let B : Module.Basis (Fin 2) ℤ
      (NumberField.RingOfIntegers (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ))) :=
    (QuadraticAlgebra.basis (R := ℤ) (a := a) (b := b)).map e.toLinearEquiv
  rw [← NumberField.discr_eq_discr (QuadraticAlgebra ℚ (a : ℚ) (b : ℚ)) B]
  have htr : Algebra.discr ℤ B =
      Algebra.discr ℤ (QuadraticAlgebra.basis (R := ℤ) (a := a) (b := b)) := by
    change Algebra.discr ℤ (⇑e ∘ ⇑(QuadraticAlgebra.basis (R := ℤ) (a := a) (b := b))) = _
    exact (Algebra.discr_eq_discr_of_algEquiv (QuadraticAlgebra.basis (R := ℤ) (a := a) (b := b)) e).symm
  rw [htr, algebra_discr_basis_int]

private lemma isFundamentalDiscr_of_squarefree_modEq_one {d : ℤ}
    (hsq : Squarefree d) (hd4 : d ≡ 1 [ZMOD 4]) :
    Int.IsFundamentalDiscr d := by
  rw [Int.isFundamentalDiscr_def]
  have hmod : d % 4 = 1 := hd4
  refine ⟨Or.inr hmod, ?_, ?_⟩
  · intro x hx; omega
  · intro p hp _ hdvd
    have hu : IsUnit (p : ℤ) := hsq (p : ℤ) (by simpa [sq] using hdvd)
    have hp1 : p = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hu
    exact hp.ne_one hp1

private lemma isFundamentalDiscr_four_mul_of_squarefree_not_modEq_one {d : ℤ}
    (hsq : Squarefree d) (hd4 : ¬ d ≡ 1 [ZMOD 4]) :
    Int.IsFundamentalDiscr (4 * d) := by
  rw [Int.isFundamentalDiscr_def]
  have hnot4 : ¬ (4 : ℤ) ∣ d := by
    intro h4
    have h22 : (2 : ℤ) * 2 ∣ d := by simpa using h4
    have hu : IsUnit (2 : ℤ) := hsq 2 h22
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  refine ⟨Or.inl (by omega), ?_, ?_⟩
  · intro x hx
    have hxd : x = d := by omega
    subst hxd
    exact ⟨hnot4, hd4⟩
  · intro p hp hodd hdvd
    have hp_cop : IsCoprime ((p : ℤ) ^ 2) (4 : ℤ) := by
      have h2 : ¬ (p : ℕ) ∣ 2 := by
        intro h
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
        subst hp2
        exact Nat.not_odd_iff_even.mpr even_two hodd
      have hcop1 : IsCoprime (p : ℤ) 2 :=
        Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr h2)
      have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
      rw [h4]
      exact (hcop1.pow_left).pow_right
    have hdvd_d : (p : ℤ) ^ 2 ∣ d := hp_cop.dvd_of_dvd_mul_left hdvd
    have hu : IsUnit (p : ℤ) := hsq (p : ℤ) (by simpa [sq] using hdvd_d)
    have hp1 : p = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hu
    exact hp.ne_one hp1

variable {d : ℤ} [Fact <| Squarefree d] [Fact <| d ≠ 1]

lemma discr_rat_of_modEq_one (hd₄ : d ≡ 1 [ZMOD 4]) :
    NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) = d := by
  have hsq : Squarefree d := Fact.out
  have hd1 : d ≠ 1 := Fact.out
  let a : ℤ := (d - 1) / 4
  have hda : QuadraticAlgebra.discr a 1 = d := by
    rw [QuadraticAlgebra.discr_def]
    have hmod : d % 4 = 1 := hd₄
    dsimp only [a]; omega
  have hdaQ : QuadraticAlgebra.discr (a : ℚ) ((1 : ℤ) : ℚ) = (d : ℚ) := by
    rw [QuadraticAlgebra.discr_def]
    have : (1 : ℤ) ^ 2 + 4 * a = d := by simpa [QuadraticAlgebra.discr_def] using hda
    exact_mod_cast this
  have : Fact (∀ r : ℚ, r ^ 2 ≠ (a : ℚ) + ((1 : ℤ) : ℚ) * r) := by
    refine ⟨fun r hr => ?_⟩
    have hsqd : (2 * r - 1) ^ 2 = (d : ℚ) + 0 * (2 * r - 1) := by
      rw [zero_mul, add_zero, ← hdaQ, QuadraticAlgebra.discr_def]
      simp only [Int.cast_one] at hr ⊢
      linear_combination 4 * hr
    exact not_isSquare_rat_of_squarefree_ne_one hsq hd1 (2 * r - 1) hsqd
  have hF : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a 1) := by
    rw [hda]; exact isFundamentalDiscr_of_squarefree_modEq_one hsq hd₄
  let : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  let e : QuadraticAlgebra ℚ (a : ℚ) ((1 : ℤ) : ℚ) ≃ₐ[ℚ] QuadraticAlgebra ℚ (d : ℚ) 0 :=
    hdaQ ▸ QuadraticAlgebra.algEquivDiscrZero (a : ℚ) ((1 : ℤ) : ℚ)
  rw [← NumberField.discr_eq_discr_of_algEquiv _ e, numberField_discr_eq_discr hF, hda]

lemma discr_rat_of_not_modEq_one (hd₄ : ¬ d ≡ 1 [ZMOD 4]) :
    NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) = 4 * d := by
  have hsq : Squarefree d := Fact.out
  have hF : Int.IsFundamentalDiscr (QuadraticAlgebra.discr d 0) := by
    rw [QuadraticAlgebra.discr_def, sq, zero_mul, zero_add]
    exact isFundamentalDiscr_four_mul_of_squarefree_not_modEq_one hsq hd₄
  have h := numberField_discr_eq_discr (a := d) (b := 0) hF
  simpa [QuadraticAlgebra.discr_def] using h

end QuadraticAlgebra
