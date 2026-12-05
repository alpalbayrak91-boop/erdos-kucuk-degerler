import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Proof of `NumberField.exists_quadraticAlgebra_of_isQuadraticExtension`

Target: `google-deepmind/formal-conjectures`,
`FormalConjectures/Wikipedia/WallSunSun.lean` (blob `def3c3d803c685901f6dbb38fecb6f772d9c0e57`).

What this file proves:
- `NumberField.exists_quadraticAlgebra_of_isQuadraticExtension`: every quadratic number
  field `K` over `ℚ` (satisfying `Algebra.IsQuadraticExtension ℚ K`) is ring-isomorphic
  to `QuadraticAlgebra ℚ d 0` for some squarefree integer `d ≠ 1`.

What this file does NOT prove:
- The Wall-Sun-Sun prime infinitude conjectures (`exists_isWallSunSunPrime`,
  `infinite_isWallSunSunPrime`, `infinite_isWallSunSunPrime_of_disc_eq`).
- `Algebra.exists_quadraticAlgebra_of_isQuadraticExtension` (already covered by open upstream PR #9240).
- `QuadraticAlgebra.discr_rat_of_modEq_one` / `discr_rat_of_not_modEq_one`.
- No `sorry`, no `native_decide`, no finite-point-only checks; universal proof over all `K`.
-/

namespace NumberField

open Algebra

private lemma int_exists_sq_mul_squarefree : ∀ (n : ℕ) (m : ℤ), m ≠ 0 → m.natAbs ≤ n →
    ∃ s d : ℤ, s ≠ 0 ∧ Squarefree d ∧ m = s ^ 2 * d
  | 0, m, hm, hle => by
      exfalso
      exact hm (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle))
  | n + 1, m, hm, hle => by
      by_cases hsq : Squarefree m
      · exact ⟨1, m, one_ne_zero, hsq, by ring⟩
      · unfold Squarefree at hsq
        push Not at hsq
        obtain ⟨u, hu_dvd, hu_nu⟩ := hsq
        obtain ⟨k, hk⟩ := hu_dvd
        have hu0 : u ≠ 0 := by
          rintro rfl; simp at hk; exact hm hk
        have hk0 : k ≠ 0 := by
          rintro rfl; simp at hk; exact hm hk
        have hu_gt : 1 < u.natAbs := by
          have hne0 : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu0
          have hne1 : u.natAbs ≠ 1 := fun h1 => hu_nu (Int.isUnit_iff_natAbs_eq.mpr h1)
          omega
        have hnat : m.natAbs = u.natAbs * u.natAbs * k.natAbs := by
          rw [hk, Int.natAbs_mul, Int.natAbs_mul]
        have hk_lt : k.natAbs < m.natAbs := by
          have hkpos : 0 < k.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
          have hu2 : 2 ≤ u.natAbs * u.natAbs := by nlinarith
          nlinarith
        obtain ⟨s, d, hs, hd, hkd⟩ := int_exists_sq_mul_squarefree n k hk0 (by omega)
        refine ⟨u * s, d, mul_ne_zero hu0 hs, hd, ?_⟩
        rw [hk, hkd]; ring

lemma exists_quadraticAlgebra_of_isQuadraticExtension (K : Type*) [Field K] [NumberField K]
    [IsQuadraticExtension ℚ K] :
    ∃ d ≠ (1 : ℤ), Squarefree d ∧ Nonempty (K ≃+* QuadraticAlgebra ℚ d 0) := by
  have hfin : Module.finrank ℚ K = 2 := IsQuadraticExtension.finrank_eq_two ℚ K
  have hex : ∃ x : K, ∀ q : ℚ, algebraMap ℚ K q ≠ x := by
    by_contra h
    push Not at h
    have hbij : Function.Bijective (Algebra.linearMap ℚ K) :=
      ⟨RingHom.injective (algebraMap ℚ K), h⟩
    have h1 : Module.finrank ℚ K = 1 := by
      rw [← (LinearEquiv.ofBijective (Algebra.linearMap ℚ K) hbij).finrank_eq,
        Module.finrank_self]
    omega
  obtain ⟨x, hx⟩ := hex
  have hli_of : ∀ y : K, (∀ q : ℚ, algebraMap ℚ K q ≠ y) →
      LinearIndependent ℚ ![(1 : K), y] := by
    intro y hy
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.smul_def, mul_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra hne
      have hyeq : algebraMap ℚ K (-g 0 / g 1) = y := by
        rw [map_div₀, map_neg]
        have hne' : algebraMap ℚ K (g 1) ≠ 0 := by simpa using hne
        apply (div_eq_iff hne').mpr
        linear_combination -hg
      exact hy (-g 0 / g 1) hyeq
    have hg0 : g 0 = 0 := by
      rw [hg1, map_zero, zero_mul, add_zero] at hg
      exact (map_eq_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mp hg
    intro i
    fin_cases i <;> assumption
  have hli_x : LinearIndependent ℚ ![(1 : K), x] := hli_of x hx
  let B : Module.Basis (Fin 2) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hli_x (by simp [hfin])
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = x := by simp [B]
  let a : ℚ := B.repr (x ^ 2) 0
  let b : ℚ := B.repr (x ^ 2) 1
  have hx2 : x ^ 2 = algebraMap ℚ K a + algebraMap ℚ K b * x := by
    have hsum := (B.sum_repr (x ^ 2)).symm
    simp only [Fin.sum_univ_two, hB0, hB1, Algebra.smul_def, mul_one] at hsum
    exact hsum
  let y : K := x - algebraMap ℚ K (b / 2)
  have hy : ∀ q : ℚ, algebraMap ℚ K q ≠ y := by
    intro q hq
    apply hx (q + b / 2)
    rw [map_add]
    linear_combination hq
  let q : ℚ := a + b ^ 2 / 4
  have hy2 : y ^ 2 = algebraMap ℚ K q := by
    dsimp only [y, q]
    rw [map_add, map_div₀, map_div₀, map_pow, map_ofNat, map_ofNat]
    calc (x - algebraMap ℚ K b / 2) ^ 2
        = x ^ 2 - algebraMap ℚ K b * x + (algebraMap ℚ K b) ^ 2 / 4 := by ring
      _ = algebraMap ℚ K a + (algebraMap ℚ K b) ^ 2 / 4 := by rw [hx2]; ring
  have hq0 : q ≠ 0 := by
    intro hq
    rw [hq, map_zero] at hy2
    have hy0 : y = 0 := sq_eq_zero_iff.mp hy2
    exact hy 0 (by simp [hy0])
  let m : ℤ := q.num * (q.den : ℤ)
  have hm0 : m ≠ 0 := by
    apply mul_ne_zero
    · exact Rat.num_ne_zero.mpr hq0
    · exact Nat.cast_ne_zero.mpr q.den_nz
  obtain ⟨s, d, hs0, hd_sqf, hmd⟩ := int_exists_sq_mul_squarefree m.natAbs m hm0 le_rfl
  let c : ℚ := (q.den : ℚ) / (s : ℚ)
  have hc0 : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr q.den_nz) (Int.cast_ne_zero.mpr hs0)
  let w : K := algebraMap ℚ K c * y
  have hw : ∀ r : ℚ, algebraMap ℚ K r ≠ w := by
    intro r hr
    apply hy (r / c)
    rw [map_div₀]
    have hc0' : algebraMap ℚ K c ≠ 0 := by simpa using hc0
    exact (div_eq_iff hc0').mpr (by rw [mul_comm]; exact hr)
  have hw2 : w ^ 2 = algebraMap ℚ K (d : ℚ) := by
    dsimp only [w]
    rw [mul_pow, hy2, ← map_pow, ← map_mul]
    congr 1
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hs0' : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs0
    have hmd' : (q.num : ℚ) * (q.den : ℚ) = (s : ℚ) ^ 2 * (d : ℚ) := by exact_mod_cast hmd
    calc c ^ 2 * q
        = ((q.den : ℚ) / (s : ℚ)) ^ 2 * ((q.num : ℚ) / (q.den : ℚ)) := by
            dsimp only [c]; congr 1; exact (Rat.num_div_den q).symm
      _ = ((q.num : ℚ) * (q.den : ℚ)) / (s : ℚ) ^ 2 := by field_simp
      _ = ((s : ℚ) ^ 2 * (d : ℚ)) / (s : ℚ) ^ 2 := by rw [hmd']
      _ = (d : ℚ) := by field_simp
  have hd1 : d ≠ 1 := by
    rintro rfl
    have h0 : (w - 1) * (w + 1) = 0 := by
      calc (w - 1) * (w + 1) = w ^ 2 - 1 := by ring
        _ = 0 := by rw [hw2]; simp
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hw 1 (by rw [map_one]; linear_combination -h1)
    · exact hw (-1) (by rw [map_neg, map_one]; linear_combination -h1)
  refine ⟨d, hd1, hd_sqf, ?_⟩
  have hli_w : LinearIndependent ℚ ![(1 : K), w] := hli_of w hw
  let Bw : Module.Basis (Fin 2) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hli_w (by simp [hfin])
  have hBw0 : Bw 0 = 1 := by simp [Bw]
  have hBw1 : Bw 1 = w := by simp [Bw]
  let φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] K :=
    QuadraticAlgebra.lift ⟨w, by simpa [sq, mul_zero, add_zero] using hw2⟩
  have hsurj : Function.Surjective φ := by
    intro z
    let c0 := Bw.repr z 0
    let c1 := Bw.repr z 1
    refine ⟨⟨c0, c1⟩, ?_⟩
    have hz := (Bw.sum_repr z).symm
    simp only [Fin.sum_univ_two, hBw0, hBw1, Algebra.smul_def, mul_one] at hz
    rw [hz]
    have hφ : φ ⟨c0, c1⟩ = algebraMap ℚ K c0 + algebraMap ℚ K c1 * w := by
      have hdecomp : (⟨c0, c1⟩ : QuadraticAlgebra ℚ (d : ℚ) 0) =
          algebraMap ℚ _ c0 + algebraMap ℚ _ c1 * QuadraticAlgebra.omega := by
        ext <;> simp
      rw [hdecomp, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
      simp [φ]
    exact hφ
  have hfin_eq : Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) = Module.finrank ℚ K := by
    rw [QuadraticAlgebra.finrank_eq_two, hfin]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr
      (show Function.Surjective φ.toLinearMap from hsurj)
  have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
  exact ⟨(AlgEquiv.ofBijective φ hbij).symm.toRingEquiv⟩

end NumberField
