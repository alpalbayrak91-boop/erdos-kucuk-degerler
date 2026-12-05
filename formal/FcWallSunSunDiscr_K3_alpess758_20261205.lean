/-
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Package: KOTA-K3-alpess758-202612050150 | Task: IS-GUNDEM-02 | Model: Gemini
Upstream target: google-deepmind/formal-conjectures
  File: FormalConjectures/Wikipedia/WallSunSun.lean (main blob SHA: def3c3d803c685901f6dbb38fecb6f772d9c0e57)
  Theorems:
    1. QuadraticAlgebra.discr_rat_of_modEq_one
    2. QuadraticAlgebra.discr_rat_of_not_modEq_one

What IS proved:
  For any squarefree integer `d ≠ 1`, the absolute number-field discriminant of `QuadraticAlgebra ℚ (d : ℚ) 0`:
  - equals `d` when `d ≡ 1 [ZMOD 4]` (integral basis `{1, (1 + ω) / 2}`),
  - equals `4 * d` when `¬ d ≡ 1 [ZMOD 4]` (integral basis `{1, ω}`).
  Universal algebraic proofs over `ℤ` / `ℚ`; zero `decide`, zero `sorryAx`.

What is NOT proved:
  Does not prove infinitude of Wall-Sun-Sun primes or other conjectures in `WallSunSun.lean`.
-/
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Algebra.QuadraticAlgebra.Integral
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

open NumberField Module

namespace QuadraticAlgebra

variable {d : ℤ} [Fact <| Squarefree d] [Fact <| d ≠ 1]

private lemma not_isSquare_rat_of_squarefree_ne_one (hd_sf : Squarefree d) (hd_ne1 : d ≠ 1) :
    ¬ IsSquare (d : ℚ) := by
  rintro ⟨r, hr⟩
  have hmul : r * (r.den : ℚ) = (r.num : ℚ) := by
    have h1 := Rat.num_div_den r
    have hne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    calc r * (r.den : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (r.den : ℚ) := by rw [h1]
      _ = (r.num : ℚ) := div_mul_cancel₀ _ hne
  have hq : (d : ℚ) * ((r.den : ℚ) ^ 2) = (r.num : ℚ) ^ 2 := by
    calc (d : ℚ) * ((r.den : ℚ) ^ 2) = (r * r) * ((r.den : ℚ) ^ 2) := by rw [hr]
      _ = (r * (r.den : ℚ)) ^ 2 := by ring
      _ = (r.num : ℚ) ^ 2 := by rw [hmul]
  have hz : d * (r.den : ℤ) ^ 2 = r.num ^ 2 := by exact_mod_cast hq
  have hnat_eq : d.natAbs * r.den ^ 2 = r.num.natAbs ^ 2 := by
    have h1 := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hdvd : r.den ^ 2 ∣ r.num.natAbs ^ 2 := ⟨d.natAbs, by linarith⟩
  have hcop : Nat.Coprime (r.den ^ 2) (r.num.natAbs ^ 2) := (r.reduced.symm.pow 2 2)
  have hden1 : r.den ^ 2 = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa [sq] using hdvd))
  have hrden : r.den = 1 := by nlinarith
  rw [hrden] at hz
  simp only [Nat.cast_one, one_pow, mul_one] at hz
  have hu : IsUnit r.num := hd_sf r.num ⟨1, by rw [hz]; ring⟩
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> rw [h1] at hz <;> norm_num at hz <;> exact hd_ne1 hz

instance instFactNeSq : Fact (∀ r : ℚ, r ^ 2 ≠ (d : ℚ) + 0 * r) :=
  ⟨fun r hr => not_isSquare_rat_of_squarefree_ne_one Fact.out Fact.out ⟨r, by linarith⟩⟩

instance instNumberField : NumberField (QuadraticAlgebra ℚ (d : ℚ) 0) where
  to_finiteDimensional := .of_finrank_pos (by rw [QuadraticAlgebra.finrank_eq_two]; norm_num)

private lemma den_dvd_two_of_sq_dvd_four_mul {q : ℕ} (hq_pos : 0 < q) (hd_sf : Squarefree d)
    (hdvd : (q : ℤ) ^ 2 ∣ 4 * d) : q ∣ 2 := by
  by_contra hnot
  have hdvd_nat : q ^ 2 ∣ 4 * d.natAbs := by
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hsf_nat : Squarefree d.natAbs := Int.squarefree_natAbs.mpr hd_sf
  by_cases h2 : 2 ∣ q
  · obtain ⟨m, rfl⟩ := h2
    have hm_ne1 : m ≠ 1 := by
      intro hm1; subst hm1; exact hnot (by simp)
    have hm_pos : 0 < m := by omega
    have h4m : 4 * m ^ 2 ∣ 4 * d.natAbs := by
      convert hdvd_nat using 1; ring
    have hm2 : m ^ 2 ∣ d.natAbs := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp h4m
    have hu : IsUnit m := hsf_nat m (by simpa [sq] using hm2)
    rw [Nat.isUnit_iff] at hu
    omega
  · have hcop : Nat.Coprime (q ^ 2) 4 := by
      have hqodd : Nat.Coprime q 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
      simpa using (hqodd.pow 2 2)
    have hq2 : q ^ 2 ∣ d.natAbs := hcop.dvd_of_dvd_mul_left hdvd_nat
    have hu : IsUnit q := hsf_nat q (by simpa [sq] using hq2)
    rw [Nat.isUnit_iff] at hu
    subst hu
    exact hnot (one_dvd 2)

private lemma two_mul_mem_int_of_isIntegral (hd_sf : Squarefree d)
    {z : QuadraticAlgebra ℚ (d : ℚ) 0} (hz : IsIntegral ℤ z) :
    ∃ a b : ℤ, 2 * z.re = (a : ℚ) ∧ 2 * z.im = (b : ℚ) ∧ 4 ∣ (a ^ 2 - d * b ^ 2) := by
  obtain ⟨a, ha⟩ := trace_mem_range_of_isIntegral hz
  obtain ⟨c, hc⟩ := norm_mem_range_of_isIntegral hz
  have ha' : 2 * z.re = (a : ℚ) := by
    simpa [trace_def] using ha.symm
  have hc' : z.re ^ 2 - (d : ℚ) * z.im ^ 2 = (c : ℚ) := by
    have h1 : z.re * z.re - (d : ℚ) * z.im * z.im = (c : ℚ) := by simpa [norm_def] using hc.symm
    linarith [show z.re ^ 2 - (d : ℚ) * z.im ^ 2 = z.re * z.re - (d : ℚ) * z.im * z.im by ring]
  have h4dz : 4 * (d : ℚ) * z.im ^ 2 = ((a ^ 2 - 4 * c : ℤ) : ℚ) := by
    push_cast
    have h1 : (a : ℚ) ^ 2 = (2 * z.re) ^ 2 := by rw [ha']
    rw [h1, ← hc']
    ring
  have hmul : z.im * (z.im.den : ℚ) = (z.im.num : ℚ) := by
    have h1 := Rat.num_div_den z.im
    have hne : (z.im.den : ℚ) ≠ 0 := by exact_mod_cast z.im.den_nz
    calc z.im * (z.im.den : ℚ) = ((z.im.num : ℚ) / (z.im.den : ℚ)) * (z.im.den : ℚ) := by rw [h1]
      _ = (z.im.num : ℚ) := div_mul_cancel₀ _ hne
  have hq : 4 * (d : ℚ) * (z.im.num : ℚ) ^ 2 = ((a ^ 2 - 4 * c : ℤ) : ℚ) * (z.im.den : ℚ) ^ 2 := by
    calc 4 * (d : ℚ) * (z.im.num : ℚ) ^ 2 = 4 * (d : ℚ) * (z.im * (z.im.den : ℚ)) ^ 2 := by rw [hmul]
      _ = (4 * (d : ℚ) * z.im ^ 2) * (z.im.den : ℚ) ^ 2 := by ring
      _ = ((a ^ 2 - 4 * c : ℤ) : ℚ) * (z.im.den : ℚ) ^ 2 := by rw [h4dz]
  have hz_eq : (4 * d) * z.im.num ^ 2 = (a ^ 2 - 4 * c) * (z.im.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hdvd_den : (z.im.den : ℤ) ^ 2 ∣ 4 * d := by
    have hnat : z.im.den ^ 2 ∣ (4 * d).natAbs * z.im.num.natAbs ^ 2 := by
      refine ⟨(a ^ 2 - 4 * c).natAbs, ?_⟩
      have h1 := congrArg Int.natAbs hz_eq
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
      rw [Int.natAbs_mul]
      linarith
    have hcop : Nat.Coprime (z.im.den ^ 2) (z.im.num.natAbs ^ 2) := z.im.reduced.symm.pow 2 2
    have hdvd_nat : z.im.den ^ 2 ∣ (4 * d).natAbs := hcop.dvd_of_dvd_mul_right hnat
    rw [← Int.natCast_dvd] at hdvd_nat
    simpa using hdvd_nat
  have hden2 : z.im.den ∣ 2 := den_dvd_two_of_sq_dvd_four_mul z.im.pos hd_sf hdvd_den
  obtain ⟨t, ht⟩ := hden2
  have hb : 2 * z.im = ((z.im.num * (t : ℤ) : ℤ) : ℚ) := by
    have h2eq : (2 : ℚ) = (z.im.den : ℚ) * (t : ℚ) := by exact_mod_cast ht
    calc 2 * z.im = ((z.im.den : ℚ) * (t : ℚ)) * z.im := by rw [h2eq]
      _ = (z.im * (z.im.den : ℚ)) * (t : ℚ) := by ring
      _ = (z.im.num : ℚ) * (t : ℚ) := by rw [hmul]
      _ = ((z.im.num * (t : ℤ) : ℤ) : ℚ) := by push_cast; ring
  refine ⟨a, z.im.num * (t : ℤ), ha', hb, ?_⟩
  have h4c_q : ((a ^ 2 - d * (z.im.num * (t : ℤ)) ^ 2 : ℤ) : ℚ) = ((4 * c : ℤ) : ℚ) := by
    push_cast
    have hb' : ((z.im.num : ℚ) * (t : ℚ)) = 2 * z.im := by push_cast at hb; exact hb.symm
    rw [hb', ← ha', ← hc']
    ring
  have h4c : a ^ 2 - d * (z.im.num * (t : ℤ)) ^ 2 = 4 * c := by exact_mod_cast h4c_q
  exact ⟨c, h4c⟩

private lemma algebra_trace_eq (x : QuadraticAlgebra ℚ (d : ℚ) 0) :
    Algebra.trace ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) x = 2 * x.re := by
  let b : Basis (Fin 2) ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) :=
    Basis.ofEquivFun
      { toFun := fun z => ![z.re, z.im]
        invFun := fun f => ⟨f 0, f 1⟩
        left_inv := fun z => by ext <;> simp
        right_inv := fun f => by ext i; fin_cases i <;> simp
        map_add' := fun z w => by ext i; fin_cases i <;> simp
        map_smul' := fun r z => by ext i; fin_cases i <;> simp }
  rw [Algebra.trace_eq_matrix_trace b]
  simp [Matrix.trace, Fin.sum_univ_two, Algebra.leftMulMatrix_eq_repr_mul, b]
  ring

private lemma discr_of_basis_two (b : Basis (Fin 2) ℤ (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) :
    (discr (QuadraticAlgebra ℚ (d : ℚ) 0) : ℚ) =
      2 * ((b 0 : QuadraticAlgebra ℚ (d : ℚ) 0) * (b 0 : QuadraticAlgebra ℚ (d : ℚ) 0)).re *
        (2 * ((b 1 : QuadraticAlgebra ℚ (d : ℚ) 0) * (b 1 : QuadraticAlgebra ℚ (d : ℚ) 0)).re) -
      (2 * ((b 0 : QuadraticAlgebra ℚ (d : ℚ) 0) * (b 1 : QuadraticAlgebra ℚ (d : ℚ) 0)).re) ^ 2 := by
  set K := QuadraticAlgebra ℚ (d : ℚ) 0
  rw [← NumberField.discr_eq_discr K b]
  change algebraMap ℤ ℚ (Algebra.discr ℤ b) = _
  rw [← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K b]
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    Basis.localizationLocalization_apply]
  change Algebra.trace ℚ K ((b 0 : K) * (b 0 : K)) * Algebra.trace ℚ K ((b 1 : K) * (b 1 : K)) -
    Algebra.trace ℚ K ((b 0 : K) * (b 1 : K)) * Algebra.trace ℚ K ((b 1 : K) * (b 0 : K)) = _
  rw [algebra_trace_eq, algebra_trace_eq, algebra_trace_eq, algebra_trace_eq]
  have hcomm : ((b 1 : K) * (b 0 : K)) = ((b 0 : K) * (b 1 : K)) := mul_comm _ _
  rw [hcomm]
  ring

private lemma intCast_eq_mk (n : ℤ) :
    (n : QuadraticAlgebra ℚ (d : ℚ) 0) = ⟨(n : ℚ), 0⟩ := by
  set K := QuadraticAlgebra ℚ (d : ℚ) 0
  have h1 : (n : K) = (n : ℚ) • (1 : K) := by
    rw [← zsmul_one, Int.cast_smul_eq_zsmul ℚ n (1 : K)]
  rw [h1]
  ext
  · change (n : ℚ) * (1 : ℚ) = (n : ℚ); ring
  · change (n : ℚ) * (0 : ℚ) = (0 : ℚ); ring

private lemma val_zsmul_add (c₀ c₁ : ℤ) (w : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    ((c₀ • (1 : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) + c₁ • w : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)).val) =
      ⟨(c₀ : ℚ) + (c₁ : ℚ) * w.val.re, (c₁ : ℚ) * w.val.im⟩ := by
  set K := QuadraticAlgebra ℚ (d : ℚ) 0
  have h1 : (c₀ • (1 : 𝓞 K) + c₁ • w).val = (c₀ : K) + (c₁ : K) * w.val := by
    change algebraMap (𝓞 K) K (c₀ • (1 : 𝓞 K) + c₁ • w) = _
    rw [map_add, map_zsmul, map_zsmul, map_one, zsmul_eq_mul, zsmul_eq_mul, mul_one]
  rw [h1, intCast_eq_mk c₀, intCast_eq_mk c₁]
  ext
  · change (c₀ : ℚ) + ((c₁ : ℚ) * w.val.re + (d : ℚ) * 0 * w.val.im) = _; ring
  · change 0 + ((c₁ : ℚ) * w.val.im + 0 * w.val.re + 0 * 0 * w.val.im) = _; ring

lemma discr_rat_of_modEq_one (hd₄ : d ≡ 1 [ZMOD 4]) : discr (QuadraticAlgebra ℚ (d : ℚ) 0) = d := by
  have hd_sf : Squarefree d := Fact.out
  set K := QuadraticAlgebra ℚ (d : ℚ) 0
  let ω₁ : K := ⟨1 / 2, 1 / 2⟩
  have hω₁_int : IsIntegral ℤ ω₁ := by
    apply isIntegral_of_trace_mem_range_of_norm_mem_range
    · refine ⟨1, ?_⟩; simp [ω₁, trace_def]
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, d = 4 * m + 1 := by
        obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hd₄.symm; exact ⟨m, by linarith⟩
      refine ⟨-m, ?_⟩
      simp [ω₁, norm_def, hm]; ring
  let w : 𝓞 K := ⟨ω₁, hω₁_int⟩
  have hw_re : w.val.re = 1 / 2 := rfl
  have hw_im : w.val.im = 1 / 2 := rfl
  let φ : (Fin 2 → ℤ) →ₗ[ℤ] 𝓞 K :=
    { toFun := fun f => f 0 • (1 : 𝓞 K) + f 1 • w
      map_add' := fun f g => by simp [add_smul]; abel
      map_smul' := fun r f => by simp [smul_add, mul_smul] }
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    have hval := congrArg Subtype.val hfg
    change (f 0 • (1 : 𝓞 K) + f 1 • w).val = (g 0 • (1 : 𝓞 K) + g 1 • w).val at hval
    rw [val_zsmul_add, val_zsmul_add] at hval
    have hre := congrArg QuadraticAlgebra.re hval
    have him := congrArg QuadraticAlgebra.im hval
    change (f 0 : ℚ) + (f 1 : ℚ) * w.val.re = (g 0 : ℚ) + (g 1 : ℚ) * w.val.re at hre
    change (f 1 : ℚ) * w.val.im = (g 1 : ℚ) * w.val.im at him
    rw [hw_re] at hre; rw [hw_im] at him
    have hf1 : (f 1 : ℚ) = (g 1 : ℚ) := by linarith
    have hf0 : (f 0 : ℚ) = (g 0 : ℚ) := by linarith
    ext i; fin_cases i
    · exact_mod_cast hf0
    · exact_mod_cast hf1
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨a, b, ha, hb, h4⟩ := two_mul_mem_int_of_isIntegral hd_sf z.2
    have ha' : 2 * z.val.re = (a : ℚ) := ha
    have hb' : 2 * z.val.im = (b : ℚ) := hb
    obtain ⟨m, hm⟩ : ∃ m : ℤ, d = 4 * m + 1 := by
      obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hd₄.symm; exact ⟨m, by linarith⟩
    obtain ⟨k, hk⟩ := h4
    have hdiv : 2 ∣ (a - b) * (a + b) := ⟨2 * (k + m * b ^ 2), by rw [hm] at hk; linarith⟩
    have heven : 2 ∣ (a - b) := by
      rcases Int.prime_two.dvd_mul.mp hdiv with h | h
      · exact h
      · obtain ⟨r, hr⟩ := h; exact ⟨r - b, by linarith⟩
    obtain ⟨u, hu⟩ := heven
    refine ⟨![u, b], ?_⟩
    apply Subtype.ext
    change (u • (1 : 𝓞 K) + b • w).val = z.val
    rw [val_zsmul_add]
    have huq : (a : ℚ) - (b : ℚ) = 2 * (u : ℚ) := by exact_mod_cast hu
    ext
    · change (u : ℚ) + (b : ℚ) * w.val.re = z.val.re; rw [hw_re]; linarith
    · change (b : ℚ) * w.val.im = z.val.im; rw [hw_im]; linarith
  let e : 𝓞 K ≃ₗ[ℤ] (Fin 2 → ℤ) := (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
  let b : Basis (Fin 2) ℤ (𝓞 K) := Basis.ofEquivFun e
  have hb0 : (b 0 : K) = 1 := by
    have h0 : b 0 = φ (Pi.single 0 1) := by
      apply e.injective
      have he : e (φ (Pi.single 0 1)) = Pi.single 0 1 := (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm_apply_apply _
      rw [he]; ext i; fin_cases i <;> simp [b]
    rw [h0]; simp [φ]
  have hb1 : (b 1 : K) = ω₁ := by
    have h1 : b 1 = φ (Pi.single 1 1) := by
      apply e.injective
      have he : e (φ (Pi.single 1 1)) = Pi.single 1 1 := (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm_apply_apply _
      rw [he]; ext i; fin_cases i <;> simp [b]
    rw [h1]; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_smul, zero_add, one_smul]; rfl
  have hq := discr_of_basis_two b
  rw [hb0, hb1] at hq
  have h11 : ((1 : K) * 1).re = 1 := by simp
  have h1w : ((1 : K) * ω₁).re = 1 / 2 := by simp [ω₁]
  have hww : (ω₁ * ω₁).re = 1 / 4 + (d : ℚ) / 4 := by
    change (1 / 2 : ℚ) * (1 / 2) + (d : ℚ) * (1 / 2) * (1 / 2) = _
    ring
  have hd_q : (discr K : ℚ) = (d : ℚ) := by
    rw [hq, h11, h1w, hww]; ring
  exact_mod_cast hd_q

lemma discr_rat_of_not_modEq_one (hd₄ : ¬ d ≡ 1 [ZMOD 4]) :
    discr (QuadraticAlgebra ℚ (d : ℚ) 0) = 4 * d := by
  have hd_sf : Squarefree d := Fact.out
  set K := QuadraticAlgebra ℚ (d : ℚ) 0
  let ω₀ : K := ⟨0, 1⟩
  have hω₀_int : IsIntegral ℤ ω₀ := by
    apply isIntegral_of_trace_mem_range_of_norm_mem_range
    · refine ⟨0, ?_⟩; simp [ω₀, trace_def]
    · refine ⟨-d, ?_⟩; simp [ω₀, norm_def]
  have hd_not4 : ¬ (4 : ℤ) ∣ d := by
    rintro ⟨k, hk⟩
    have hu : IsUnit (2 : ℤ) := hd_sf 2 ⟨k, by linarith⟩
    rcases Int.isUnit_iff.mp hu with h | h <;> norm_num at h
  let w : 𝓞 K := ⟨ω₀, hω₀_int⟩
  have hw_re : w.val.re = 0 := rfl
  have hw_im : w.val.im = 1 := rfl
  let φ : (Fin 2 → ℤ) →ₗ[ℤ] 𝓞 K :=
    { toFun := fun f => f 0 • (1 : 𝓞 K) + f 1 • w
      map_add' := fun f g => by simp [add_smul]; abel
      map_smul' := fun r f => by simp [smul_add, mul_smul] }
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    have hval := congrArg Subtype.val hfg
    change (f 0 • (1 : 𝓞 K) + f 1 • w).val = (g 0 • (1 : 𝓞 K) + g 1 • w).val at hval
    rw [val_zsmul_add, val_zsmul_add] at hval
    have hre := congrArg QuadraticAlgebra.re hval
    have him := congrArg QuadraticAlgebra.im hval
    change (f 0 : ℚ) + (f 1 : ℚ) * w.val.re = (g 0 : ℚ) + (g 1 : ℚ) * w.val.re at hre
    change (f 1 : ℚ) * w.val.im = (g 1 : ℚ) * w.val.im at him
    rw [hw_re] at hre; rw [hw_im] at him
    have hf1 : (f 1 : ℚ) = (g 1 : ℚ) := by linarith
    have hf0 : (f 0 : ℚ) = (g 0 : ℚ) := by linarith
    ext i; fin_cases i
    · exact_mod_cast hf0
    · exact_mod_cast hf1
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨a, b, ha, hb, h4⟩ := two_mul_mem_int_of_isIntegral hd_sf z.2
    have ha' : 2 * z.val.re = (a : ℚ) := ha
    have hb' : 2 * z.val.im = (b : ℚ) := hb
    obtain ⟨k, hk⟩ := h4
    have hmod_d : d % 4 = 2 ∨ d % 4 = 3 := by
      have h0 : d % 4 ≠ 0 := fun h => hd_not4 (Int.dvd_of_emod_eq_zero h)
      have h1 : d % 4 ≠ 1 := fun h => hd₄ h
      omega
    set qa := a / 2; set ra := a % 2
    set qb := b / 2; set rb := b % 2
    set qd := d / 4; set rd := d % 4
    have ha_eq : 2 * qa + ra = a := Int.mul_ediv_add_emod a 2
    have hb_eq : 2 * qb + rb = b := Int.mul_ediv_add_emod b 2
    have hd_eq : 4 * qd + rd = d := Int.mul_ediv_add_emod d 4
    have hra : ra = 0 ∨ ra = 1 := Int.emod_two_eq_zero_or_one a
    have hrb : rb = 0 ∨ rb = 1 := Int.emod_two_eq_zero_or_one b
    have hk' : (2 * qa + ra) ^ 2 - (4 * qd + rd) * (2 * qb + rb) ^ 2 = 4 * k := by
      rw [ha_eq, hb_eq, hd_eq]; exact hk
    have h4rem : 4 ∣ (ra ^ 2 - rd * rb ^ 2) := by
      refine ⟨k - qa ^ 2 - qa * ra + qd * (2 * qb + rb) ^ 2 + rd * qb ^ 2 + rd * qb * rb, ?_⟩
      linarith [show (2 * qa + ra) ^ 2 - (4 * qd + rd) * (2 * qb + rb) ^ 2 =
        (ra ^ 2 - rd * rb ^ 2) + 4 * (qa ^ 2 + qa * ra - qd * (2 * qb + rb) ^ 2 - rd * qb ^ 2 - rd * qb * rb) by ring]
    have hboth : 2 ∣ a ∧ 2 ∣ b := by
      rcases hmod_d with hd2 | hd3 <;> rcases hra with ha0 | ha1 <;> rcases hrb with hb0 | hb1
      · exact ⟨Int.dvd_of_emod_eq_zero ha0, Int.dvd_of_emod_eq_zero hb0⟩
      · rw [hd2, ha0, hb1] at h4rem; norm_num at h4rem
      · rw [hd2, ha1, hb0] at h4rem; norm_num at h4rem
      · rw [hd2, ha1, hb1] at h4rem; norm_num at h4rem
      · exact ⟨Int.dvd_of_emod_eq_zero ha0, Int.dvd_of_emod_eq_zero hb0⟩
      · rw [hd3, ha0, hb1] at h4rem; norm_num at h4rem
      · rw [hd3, ha1, hb0] at h4rem; norm_num at h4rem
      · rw [hd3, ha1, hb1] at h4rem; norm_num at h4rem
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hboth
    refine ⟨![u, v], ?_⟩
    apply Subtype.ext
    change (u • (1 : 𝓞 K) + v • w).val = z.val
    rw [val_zsmul_add]
    have huq : (a : ℚ) = 2 * (u : ℚ) := by exact_mod_cast hu
    have hvq : (b : ℚ) = 2 * (v : ℚ) := by exact_mod_cast hv
    ext
    · change (u : ℚ) + (v : ℚ) * w.val.re = z.val.re; rw [hw_re]; linarith
    · change (v : ℚ) * w.val.im = z.val.im; rw [hw_im]; linarith
  let e : 𝓞 K ≃ₗ[ℤ] (Fin 2 → ℤ) := (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
  let b : Basis (Fin 2) ℤ (𝓞 K) := Basis.ofEquivFun e
  have hb0 : (b 0 : K) = 1 := by
    have h0 : b 0 = φ (Pi.single 0 1) := by
      apply e.injective
      have he : e (φ (Pi.single 0 1)) = Pi.single 0 1 := (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm_apply_apply _
      rw [he]; ext i; fin_cases i <;> simp [b]
    rw [h0]; simp [φ]
  have hb1 : (b 1 : K) = ω₀ := by
    have h1 : b 1 = φ (Pi.single 1 1) := by
      apply e.injective
      have he : e (φ (Pi.single 1 1)) = Pi.single 1 1 := (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm_apply_apply _
      rw [he]; ext i; fin_cases i <;> simp [b]
    rw [h1]; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), zero_smul, zero_add, one_smul]; rfl
  have hq := discr_of_basis_two b
  rw [hb0, hb1] at hq
  have h11 : ((1 : K) * 1).re = 1 := by simp
  have h1w : ((1 : K) * ω₀).re = 0 := by simp [ω₀]
  have hww : (ω₀ * ω₀).re = (d : ℚ) := by
    change (0 : ℚ) * 0 + (d : ℚ) * 1 * 1 = _
    ring
  have hd_q : (discr K : ℚ) = ((4 * d : ℤ) : ℚ) := by
    rw [hq, h11, h1w, hww]; push_cast; ring
  exact_mod_cast hd_q

end QuadraticAlgebra

#print axioms QuadraticAlgebra.discr_rat_of_modEq_one
#print axioms QuadraticAlgebra.discr_rat_of_not_modEq_one
