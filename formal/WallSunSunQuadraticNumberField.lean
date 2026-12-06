import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Formal Proof: `NumberField.exists_quadraticAlgebra_of_isQuadraticExtension`

Upstream target:
`google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/WallSunSun.lean`
(blob SHA `def3c3d803c685901f6dbb38fecb6f772d9c0e57`).

What this file proves:
- `NumberField.exists_quadraticAlgebra_of_isQuadraticExtension`: Every quadratic number
  field `K` (`[Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]`) is ring-isomorphic
  to `QuadraticAlgebra ℚ d 0` for some squarefree integer `d ≠ 1`.

What this file does NOT prove:
- The open Wall-Sun-Sun prime conjectures (`exists_isWallSunSunPrime`,
  `infinite_isWallSunSunPrime`, `infinite_isWallSunSunPrime_of_disc_eq`), nor the
  discriminant lemmas `discr_rat_of_modEq_one` / `discr_rat_of_not_modEq_one`.
-/

open Algebra (IsQuadraticExtension)
open NumberField

private lemma int_exists_squarefree_mul_sq (m : ℤ) (hm : m ≠ 0) :
    ∃ (d c : ℤ), Squarefree d ∧ c ≠ 0 ∧ m = d * c ^ 2 := by
  induction hn : m.natAbs using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hsf : Squarefree m
    · exact ⟨m, 1, hsf, one_ne_zero, by ring⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      rcases hsf with ⟨x, hx_dvd, hx_nu⟩
      rcases hx_dvd with ⟨k, rfl⟩
      have hx0 : x ≠ 0 := by
        intro h0
        subst h0
        simp at hm
      have hk0 : k ≠ 0 := by
        intro h0
        subst h0
        simp at hm
      have hx_gt : 1 < x.natAbs := by
        have hne1 : x.natAbs ≠ 1 := fun h1 => hx_nu (Int.isUnit_iff_natAbs_eq.mpr h1)
        have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
        omega
      have hk_lt : k.natAbs < n := by
        rw [← hn, Int.natAbs_mul, Int.natAbs_mul]
        have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
        have hsq : 1 < x.natAbs * x.natAbs := by nlinarith
        nlinarith
      obtain ⟨d, c, hdsf, hc0, hkeq⟩ := ih k.natAbs hk_lt k hk0 rfl
      refine ⟨d, c * x, hdsf, mul_ne_zero hc0 hx0, ?_⟩
      rw [hkeq]
      ring

namespace NumberField
variable {K : Type*} [Field K] [NumberField K]

variable (K) in
/-- A quadratic number field `K` is isomorphic to the explicit quadratic field
`QuadraticAlgebra ℚ d 0` for some squarefree `d : ℤ` not equal to 1. -/
lemma exists_quadraticAlgebra_of_isQuadraticExtension [IsQuadraticExtension ℚ K] :
    ∃ d ≠ (1 : ℤ), Squarefree d ∧ Nonempty (K ≃+* QuadraticAlgebra ℚ d 0) := by
  have hfin : Module.finrank ℚ K = 2 := IsQuadraticExtension.finrank_eq_two ℚ K
  -- Step 1: Pick α ∈ K outside the image of ℚ
  have hα_ex : ∃ α : K, α ∉ Set.range (algebraMap ℚ K) := by
    by_contra hall
    push Not at hall
    have hbot : (⊥ : Subalgebra ℚ K).toSubmodule = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rcases hall x with ⟨q, rfl⟩
      exact Subalgebra.algebraMap_mem ⊥ q
    have hfin1 : Module.finrank ℚ K = 1 := by
      rw [← finrank_top ℚ K, ← hbot, Algebra.toSubmodule_bot, Submodule.one_eq_span,
        finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)]
    omega
  rcases hα_ex with ⟨α, hα⟩
  -- Step 2: ![1, α] is ℚ-linearly independent and forms a ℚ-basis of K
  have hli : LinearIndependent ℚ (![1, α] : Fin 2 → K) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : algebraMap ℚ K (c 0) + algebraMap ℚ K (c 1) * α = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      apply hα
      refine ⟨-c 0 / c 1, ?_⟩
      have h1K : algebraMap ℚ K (c 1) ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr h1
      rw [map_div₀, map_neg]
      apply mul_left_cancel₀ h1K
      rw [mul_div_cancel₀ _ h1K]
      linear_combination -h0
    have hc0 : c 0 = 0 := by
      rw [hc1, map_zero, zero_mul, add_zero] at h0
      exact (map_eq_zero (algebraMap ℚ K)).mp h0
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  let B : Module.Basis (Fin 2) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfin])
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = α := by simp [B]
  -- Step 3: Expand α² = p + q * α
  let p : ℚ := B.repr (α ^ 2) 0
  let q : ℚ := B.repr (α ^ 2) 1
  have hα_sq : α ^ 2 = algebraMap ℚ K p + algebraMap ℚ K q * α := by
    have hsum := B.sum_repr (α ^ 2)
    rw [Fin.sum_univ_two, hB0, hB1] at hsum
    simpa [p, q, Algebra.smul_def] using hsum.symm
  -- Step 4: Complete the square β = α - q / 2
  let β : K := α - algebraMap ℚ K (q / 2)
  let r : ℚ := p + q ^ 2 / 4
  have hβ_not : β ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨x, hx⟩
    apply hα
    refine ⟨x + q / 2, ?_⟩
    rw [map_add, hx]
    simp [β]
  have hβ_sq : β ^ 2 = algebraMap ℚ K r := by
    have h2 : (algebraMap ℚ K (2 : ℚ)) = (2 : K) := by simp
    have h4 : (algebraMap ℚ K (4 : ℚ)) = (4 : K) := by simp
    simp only [β, r, map_add, map_div₀, map_pow, h2, h4]
    linear_combination hα_sq
  -- Step 5: Clear denominators to integer m = r.num * r.den
  let γ : K := algebraMap ℚ K (r.den : ℚ) * β
  let m : ℤ := r.num * (r.den : ℤ)
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hγ_not : γ ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨x, hx⟩
    apply hβ_not
    refine ⟨x / (r.den : ℚ), ?_⟩
    rw [map_div₀]
    have hdenK : algebraMap ℚ K (r.den : ℚ) ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hden_ne
    apply mul_left_cancel₀ hdenK
    rw [mul_div_cancel₀ _ hdenK]
    exact hx
  have hγ_sq : γ ^ 2 = algebraMap ℚ K (m : ℚ) := by
    have hr : (r.den : ℚ) ^ 2 * r = (m : ℚ) := by
      have hmul : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
      push_cast [m]
      linear_combination (r.den : ℚ) * hmul
    calc
      γ ^ 2 = (algebraMap ℚ K (r.den : ℚ)) ^ 2 * β ^ 2 := by simp [γ, mul_pow]
      _ = algebraMap ℚ K ((r.den : ℚ) ^ 2 * r) := by rw [hβ_sq, map_mul, map_pow]
      _ = algebraMap ℚ K (m : ℚ) := by rw [hr]
  have hm0 : m ≠ 0 := by
    intro hm
    have hγ0 : γ ^ 2 = 0 := by simpa [hm] using hγ_sq
    have hγz : γ = 0 := sq_eq_zero_iff.mp hγ0
    exact hγ_not ⟨0, by simp [hγz]⟩
  -- Step 6: Factor m = d * c² with d squarefree and c ≠ 0
  obtain ⟨d, c, hdsf, hc0, hmeq⟩ := int_exists_squarefree_mul_sq m hm0
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc0
  let δ : K := algebraMap ℚ K ((c : ℚ)⁻¹) * γ
  have hδ_not : δ ∉ Set.range (algebraMap ℚ K) := by
    rintro ⟨x, hx⟩
    apply hγ_not
    refine ⟨(c : ℚ) * x, ?_⟩
    rw [map_mul, hx]
    simp only [δ]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcQ, map_one, one_mul]
  have hδ_sq : δ ^ 2 = algebraMap ℚ K (d : ℚ) := by
    have hmq : (c : ℚ)⁻¹ ^ 2 * (m : ℚ) = (d : ℚ) := by
      have hmc : (m : ℚ) = (d : ℚ) * (c : ℚ) ^ 2 := by exact_mod_cast hmeq
      rw [hmc]
      field_simp [hcQ]
    calc
      δ ^ 2 = (algebraMap ℚ K ((c : ℚ)⁻¹)) ^ 2 * γ ^ 2 := by simp [δ, mul_pow]
      _ = algebraMap ℚ K ((c : ℚ)⁻¹ ^ 2 * (m : ℚ)) := by rw [hγ_sq, map_mul, map_pow]
      _ = algebraMap ℚ K (d : ℚ) := by rw [hmq]
  have hd_ne_one : d ≠ 1 := by
    intro hd1
    have hsq1 : δ ^ 2 = 1 := by simpa [hd1] using hδ_sq
    have hfac : (δ - 1) * (δ + 1) = 0 := by linear_combination hsq1
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hδ_not ⟨1, by simp; linear_combination -h1⟩
    · exact hδ_not ⟨-1, by simp; linear_combination -h2⟩
  -- Step 7: Build ℚ-algebra isomorphism QuadraticAlgebra ℚ d 0 ≃ₐ[ℚ] K
  let f : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] K :=
    QuadraticAlgebra.lift ⟨δ, by
      simp [Algebra.smul_def, ← sq, hδ_sq]⟩
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hfz : algebraMap ℚ K z.re + algebraMap ℚ K z.im * δ = 0 := by
      simpa [f, Algebra.smul_def] using hz
    have him : z.im = 0 := by
      by_contra hne
      apply hδ_not
      refine ⟨-z.re / z.im, ?_⟩
      have hneK : algebraMap ℚ K z.im ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hne
      rw [map_div₀, map_neg]
      apply mul_left_cancel₀ hneK
      rw [mul_div_cancel₀ _ hneK]
      linear_combination -hfz
    have hre : z.re = 0 := by
      rw [him, map_zero, zero_mul, add_zero] at hfz
      exact (map_eq_zero (algebraMap ℚ K)).mp hfz
    ext
    · exact hre
    · exact him
  have hfbij : Function.Bijective f := by
    refine ⟨hfinj, ?_⟩
    have hcard : Module.finrank ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) = Module.finrank ℚ K := by
      rw [QuadraticAlgebra.finrank_eq_two, hfin]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard
      (f := f.toLinearMap)).mp hfinj
  let e : QuadraticAlgebra ℚ (d : ℚ) 0 ≃ₐ[ℚ] K := AlgEquiv.ofBijective f hfbij
  exact ⟨d, hd_ne_one, hdsf, ⟨e.symm.toRingEquiv⟩⟩

end NumberField

#print axioms NumberField.exists_quadraticAlgebra_of_isQuadraticExtension
