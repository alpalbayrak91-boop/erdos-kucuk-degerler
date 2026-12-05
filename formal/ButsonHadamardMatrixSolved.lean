import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Butson-type Hadamard Matrices: Formal Proofs of Both `research solved` Theorems

Target upstream file: `google-deepmind/formal-conjectures`
`FormalConjectures/Wikipedia/ButsonHadamardMatrix.lean`
(blob SHA `b9a3be86f524d3fbd3473d87fbc0715584d3fe31`).

## What this file proves
1. `ButsonHadamardMatrix.butson_prime_divisibility`: for every prime `p`, every `n >= 2`,
   and every `n x n` complex Butson-type Hadamard matrix `H(p, n)`, we have `p ∣ n`
   (Butson 1962), proved via the irreducibility of the `p`-th cyclotomic polynomial over `ℚ`.
2. `ButsonHadamardMatrix.not_forall_odd_prime_mul_exists`: it is false that `H(p, m * p)`
   exists for all odd primes `p >= 3` and `m >= 1` (de Launey 1984 / Winterhof 2000),
   proved by refuting `H(3, 15)` via the Eisenstein integer norm `a^2 - a*b + b^2 = 15^15`
   and the inertness of `5` in `ℤ[ω]` (`5 ∣ a^2 - a*b + b^2 → 5 ∣ a ∧ 5 ∣ b`).

## What this file does NOT prove
- `butson_hadamard_fourth_roots_conjecture` (the open complex Hadamard conjecture for `k = 4`).
- Non-existence of `H(p, m * p)` for pairs `(p, m)` other than `(3, 5)`.

No `sorry`, `admit`, `native_decide`, `decide`, or custom axioms are used.
-/

namespace ButsonHadamardMatrix

/-- `M` is a **Butson-type Hadamard matrix** H(k, n) if k > 0, every entry satisfies
z^k = 1, and M M^* = n I_n. -/
def IsButsonHadamard {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  0 < k ∧ (∀ i j, M i j ^ k = 1) ∧ M * M.conjTranspose = (n : ℂ) • 1

section PrimeDivisibility

private lemma conj_pow_eq_one {z : ℂ} {k : ℕ} (hz : z ^ k = 1) : (star z) ^ k = 1 := by
  rw [← star_pow, hz, star_one]

/--
**Butson's prime divisibility theorem** [Bu62]: if p is prime, n \ge 2, and a Butson-type
Hadamard matrix H(p, n) exists, then p \mid n.

The hypothesis n \ge 2 excludes the trivial 1 \times 1 matrix [1], which satisfies
H(p, 1) for every p \ge 1.
-/
theorem butson_prime_divisibility {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hex : ∃ M, IsButsonHadamard (n := n) p M) :
    p ∣ n := by
  rcases hex with ⟨M, _, hpow, horth⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hp_ne : p ≠ 0 := hp.ne_zero
  -- Extract orthogonality of row 0 and row 1.
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    norm_num [i0, i1] at this
  have hsum_zero : ∑ j : Fin n, M i0 j * star (M i1 j) = 0 := by
    have h01 := congr_fun (congr_fun horth i0) i1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hi01] using h01
  -- Primitive p-th root of unity in ℂ.
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp_ne
  -- Every term w j = M i0 j * star (M i1 j) satisfies w j ^ p = 1, hence equals ζ ^ (e j).
  have hw_pow : ∀ j : Fin n, (M i0 j * star (M i1 j)) ^ p = 1 := fun j => by
    rw [mul_pow, hpow i0 j, conj_pow_eq_one (hpow i1 j), one_mul]
  have hex_exp : ∀ j : Fin n, ∃ r : Fin p, ζ ^ (r : ℕ) = M i0 j * star (M i1 j) := fun j => by
    obtain ⟨k, hk, hkz⟩ := hζ.eq_pow_of_pow_eq_one (hw_pow j)
    exact ⟨⟨k, hk⟩, hkz⟩
  choose e he using hex_exp
  -- Multiplicity of each residue r : Fin p.
  let c : Fin p → ℕ := fun r => (Finset.univ.filter fun j : Fin n => e j = r).card
  have hsum_c : ∑ r : Fin p, c r = n := by
    have hcard := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin p))) (f := e) (fun _ _ => Finset.mem_univ _)
    simpa [c, Finset.card_univ, Fintype.card_fin] using hcard.symm
  -- Rewrite ∑ j, w j as ∑ r : Fin p, (c r : ℂ) * ζ ^ r.
  have hlin_zero : ∑ r : Fin p, (c r : ℂ) * ζ ^ (r : ℕ) = 0 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin p))) (g := e) (fun _ _ => Finset.mem_univ _)
      (f := fun j => M i0 j * star (M i1 j))
    have hrew : ∀ r : Fin p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => e j = r), M i0 j * star (M i1 j) =
          (c r : ℂ) * ζ ^ (r : ℕ) := by
      intro r
      have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin n => e j = r),
          M i0 j * star (M i1 j) = ζ ^ (r : ℕ) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [← he j, hj.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    calc
      ∑ r : Fin p, (c r : ℂ) * ζ ^ (r : ℕ)
          = ∑ r : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin n => e j = r),
              M i0 j * star (M i1 j) := by
            refine Finset.sum_congr rfl fun r _ => (hrew r).symm
      _ = ∑ j : Fin n, M i0 j * star (M i1 j) := hfib
      _ = 0 := hsum_zero
  -- Construct P(X) = ∑ r : Fin p, (c r : ℚ) * X ^ r ∈ ℚ[X].
  let P : Polynomial ℚ := ∑ r : Fin p, Polynomial.C (c r : ℚ) * Polynomial.X ^ (r : ℕ)
  have hP_eval : Polynomial.aeval ζ P = 0 := by
    simp [P, map_sum, map_mul, map_pow, Polynomial.aeval_X, hlin_zero]
  have hP_coeff : ∀ r : Fin p, P.coeff (r : ℕ) = (c r : ℚ) := by
    intro r
    change (Polynomial.lcoeff ℚ (r : ℕ)) P = (c r : ℚ)
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr
      have hne : (r : ℕ) ≠ (s : ℕ) := fun h => hsr (Fin.ext h.symm)
      simp [hne]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  have hP_natDegree : P.natDegree < p := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hp_pos, fun r _ => ?_⟩
    calc
      (Polynomial.C (c r : ℚ) * Polynomial.X ^ (r : ℕ)).natDegree
          ≤ (Polynomial.C (c r : ℚ)).natDegree + (Polynomial.X ^ (r : ℕ)).natDegree :=
            Polynomial.natDegree_mul_le
      _ = 0 + (r : ℕ) := by simp
      _ < p := by simp
  -- Cyclotomic polynomial Φ_p(X) over ℚ is irreducible, monic, of degree p - 1, and vanishes at ζ.
  have hΦ_irred : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp_pos
  have hΦ_monic : (Polynomial.cyclotomic p ℚ).Monic := Polynomial.cyclotomic.monic p ℚ
  have hΦ_eval : Polynomial.aeval ζ (Polynomial.cyclotomic p ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hp_pos
  have hminpoly : minpoly ℚ ζ = Polynomial.cyclotomic p ℚ :=
    (minpoly.eq_of_irreducible_of_monic hΦ_irred hΦ_eval hΦ_monic).symm
  have hdvd : Polynomial.cyclotomic p ℚ ∣ P := by
    rw [← hminpoly]
    exact minpoly.dvd ℚ ζ hP_eval
  rcases hdvd with ⟨Q, hPQ⟩
  -- Show Q is constant (Q = C q).
  have hΦ_ne : Polynomial.cyclotomic p ℚ ≠ 0 := hΦ_monic.ne_zero
  have hΦ_deg : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hQ_deg : Q.natDegree = 0 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hmul := Polynomial.natDegree_mul hΦ_ne hQ0
      rw [← hPQ, hΦ_deg] at hmul
      omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg] at hPQ
  -- Compare coefficients of P = Φ_p * C (Q.coeff 0).
  have hΦ_prime : Polynomial.cyclotomic p ℚ = ∑ i ∈ Finset.range p, Polynomial.X ^ i :=
    Polynomial.cyclotomic_prime ℚ p
  have hΦ_coeff : ∀ r : Fin p, (Polynomial.cyclotomic p ℚ).coeff (r : ℕ) = 1 := by
    intro r
    change (Polynomial.lcoeff ℚ (r : ℕ)) (Polynomial.cyclotomic p ℚ) = 1
    rw [hΦ_prime, map_sum]
    rw [Finset.sum_eq_single (r : ℕ)]
    · simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    · intro s _ hsr
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Ne.symm hsr]
    · intro hr
      exact absurd (Finset.mem_range.mpr r.isLt) hr
  have hc_const : ∀ r : Fin p, c r = c ⟨0, hp_pos⟩ := by
    intro r
    have hr : (c r : ℚ) = Q.coeff 0 := by
      have h1 := congrArg (fun f : Polynomial ℚ => f.coeff (r : ℕ)) hPQ
      rw [hP_coeff r, Polynomial.coeff_mul_C, hΦ_coeff r, one_mul] at h1
      exact h1
    have h0 : (c ⟨0, hp_pos⟩ : ℚ) = Q.coeff 0 := by
      have h1 := congrArg (fun f : Polynomial ℚ => f.coeff 0) hPQ
      have h0' : P.coeff 0 = (c ⟨0, hp_pos⟩ : ℚ) := hP_coeff ⟨0, hp_pos⟩
      have hΦ0 : (Polynomial.cyclotomic p ℚ).coeff 0 = 1 := hΦ_coeff ⟨0, hp_pos⟩
      rw [h0', Polynomial.coeff_mul_C, hΦ0, one_mul] at h1
      exact h1
    exact_mod_cast hr.trans h0.symm
  -- Therefore n = ∑ r : Fin p, c r = p * c 0.
  refine ⟨c ⟨0, hp_pos⟩, ?_⟩
  calc
    n = ∑ r : Fin p, c r := hsum_c.symm
    _ = ∑ _r : Fin p, c ⟨0, hp_pos⟩ := Finset.sum_congr rfl fun r _ => hc_const r
    _ = p * c ⟨0, hp_pos⟩ := by simp

end PrimeDivisibility

section NonExistenceH315

/-- The primitive cube root of unity \omega = -\frac{1}{2} + \frac{\sqrt{3}}{2} i. -/
private noncomputable def omega3 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma omega3_sq : omega3 ^ 2 = -1 - omega3 := by
  apply Complex.ext
  · simp only [sq, omega3, Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.one_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp only [sq, omega3, Complex.mul_im, Complex.sub_im, Complex.neg_im, Complex.one_im]
    ring

private lemma star_omega3 : star omega3 = -1 - omega3 := by
  apply Complex.ext
  · simp only [Complex.star_def, omega3, Complex.conj_re, Complex.sub_re, Complex.neg_re,
      Complex.one_re]
    ring
  · simp only [Complex.star_def, omega3, Complex.conj_im, Complex.sub_im, Complex.neg_im,
      Complex.one_im]
    ring

private lemma cube_root_mem_eisenstein {z : ℂ} (hz : z ^ 3 = 1) :
    ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * omega3 := by
  have hfac : (z - 1) * ((z - omega3) * (z - (-1 - omega3))) = 0 := by
    have hsq := omega3_sq
    linear_combination hz - (z - 1) * hsq
  rcases mul_eq_zero.mp hfac with h1 | h23
  · refine ⟨1, 0, ?_⟩
    have : z = 1 := sub_eq_zero.mp h1
    simp [this]
  · rcases mul_eq_zero.mp h23 with h2 | h3
    · refine ⟨0, 1, ?_⟩
      have : z = omega3 := sub_eq_zero.mp h2
      simp [this]
    · refine ⟨-1, -1, ?_⟩
      have : z = -1 - omega3 := sub_eq_zero.mp h3
      push_cast
      linear_combination this

private def IsEisenstein (z : ℂ) : Prop :=
  ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * omega3

private lemma isEisenstein_zero : IsEisenstein 0 := ⟨0, 0, by simp⟩

private lemma isEisenstein_one : IsEisenstein 1 := ⟨1, 0, by simp⟩

private lemma isEisenstein_neg {z : ℂ} (hz : IsEisenstein z) : IsEisenstein (-z) := by
  rcases hz with ⟨a, b, rfl⟩
  refine ⟨-a, -b, ?_⟩
  push_cast
  ring

private lemma isEisenstein_add {z w : ℂ} (hz : IsEisenstein z) (hw : IsEisenstein w) :
    IsEisenstein (z + w) := by
  rcases hz with ⟨a, b, rfl⟩
  rcases hw with ⟨c, d, rfl⟩
  refine ⟨a + c, b + d, ?_⟩
  push_cast
  ring

private lemma isEisenstein_mul {z w : ℂ} (hz : IsEisenstein z) (hw : IsEisenstein w) :
    IsEisenstein (z * w) := by
  rcases hz with ⟨a, b, rfl⟩
  rcases hw with ⟨c, d, rfl⟩
  refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
  have hsq := omega3_sq
  push_cast
  linear_combination (b : ℂ) * (d : ℂ) * hsq

private lemma isEisenstein_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsEisenstein (f i)) : IsEisenstein (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isEisenstein_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isEisenstein_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isEisenstein_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsEisenstein (f i)) : IsEisenstein (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isEisenstein_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isEisenstein_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isEisenstein_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, IsEisenstein (M i j)) : IsEisenstein M.det := by
  rw [Matrix.det_apply]
  refine isEisenstein_sum Finset.univ _ fun σ _ => ?_
  have hprod : IsEisenstein (∏ i : Fin n, M (σ i) i) :=
    isEisenstein_prod Finset.univ _ fun i _ => hM (σ i) i
  rw [Units.smul_def, zsmul_eq_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h, hprod]
  · simp [h, isEisenstein_neg hprod]

private lemma eisenstein_mul_star (a b : ℤ) :
    ((a : ℂ) + (b : ℂ) * omega3) * star ((a : ℂ) + (b : ℂ) * omega3) =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) := by
  have hstar : star ((a : ℂ) + (b : ℂ) * omega3) = (a : ℂ) + (b : ℂ) * (-1 - omega3) := by
    rw [star_add, star_mul', star_intCast, star_intCast, star_omega3]
  rw [hstar]
  have hsq := omega3_sq
  push_cast
  linear_combination -(b : ℂ) ^ 2 * hsq

private lemma five_dvd_eisenstein_norm {a b : ℤ} (h : (5 : ℤ) ∣ a ^ 2 - a * b + b ^ 2) :
    (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b := by
  have hmod : (a ^ 2 - a * b + b ^ 2) % 5 = 0 := Int.emod_eq_zero_of_dvd h
  have ha_lt : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb_lt : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  have hstep : ((a % 5) ^ 2 - (a % 5) * (b % 5) + (b % 5) ^ 2) % 5 = 0 := by
    have h1 : (a ^ 2 - a * b + b ^ 2) % 5 =
        ((a % 5) ^ 2 - (a % 5) * (b % 5) + (b % 5) ^ 2) % 5 := by
      simp [sq, Int.add_emod, Int.sub_emod, Int.mul_emod]
    omega
  rcases ha_lt with ha | ha | ha | ha | ha <;>
    rcases hb_lt with hb | hb | hb | hb | hb <;>
    rw [ha, hb] at hstep <;> norm_num at hstep
  exact ⟨Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hb⟩

private lemma not_eisenstein_norm_eq_five_pow_odd :
    ∀ (k : ℕ) (m : ℤ), ¬ ((5 : ℤ) ∣ m) → ∀ a b : ℤ,
      a ^ 2 - a * b + b ^ 2 ≠ 5 ^ (2 * k + 1) * m := by
  intro k
  induction k with
  | zero =>
    intro m hm a b heq
    have h5 : (5 : ℤ) ∣ a ^ 2 - a * b + b ^ 2 := ⟨m, by simpa using heq⟩
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := five_dvd_eisenstein_norm h5
    have hdiv : (5 : ℤ) * (5 * (a' ^ 2 - a' * b' + b' ^ 2)) = 5 * m := by
      have : (5 * a') ^ 2 - (5 * a') * (5 * b') + (5 * b') ^ 2 = 5 * m := by simpa using heq
      linarith
    have hm' : m = 5 * (a' ^ 2 - a' * b' + b' ^ 2) := by linarith
    exact hm ⟨a' ^ 2 - a' * b' + b' ^ 2, hm'⟩
  | succ k ih =>
    intro m hm a b heq
    have h5 : (5 : ℤ) ∣ a ^ 2 - a * b + b ^ 2 := by
      refine ⟨5 ^ (2 * k + 2) * m, ?_⟩
      rw [heq]
      ring
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := five_dvd_eisenstein_norm h5
    have heq' : a' ^ 2 - a' * b' + b' ^ 2 = 5 ^ (2 * k + 1) * m := by
      have h25 : (25 : ℤ) * (a' ^ 2 - a' * b' + b' ^ 2) = 25 * (5 ^ (2 * k + 1) * m) := by
        calc
          (25 : ℤ) * (a' ^ 2 - a' * b' + b' ^ 2)
              = (5 * a') ^ 2 - (5 * a') * (5 * b') + (5 * b') ^ 2 := by ring
          _ = 5 ^ (2 * (k + 1) + 1) * m := heq
          _ = 25 * (5 ^ (2 * k + 1) * m) := by ring
      linarith
    exact ih m hm a' b' heq'

/-- No Butson-type Hadamard matrix H(3, 15) exists [dL84, Wi00]. -/
private lemma not_exists_isButsonHadamard_three_fifteen :
    ¬ ∃ M, IsButsonHadamard (n := 15) 3 M := by
  rintro ⟨M, _, hpow, horth⟩
  have hM_eis : ∀ i j, IsEisenstein (M i j) := fun i j => cube_root_mem_eisenstein (hpow i j)
  obtain ⟨a, b, hdet⟩ := isEisenstein_det M hM_eis
  have hdet_sq : M.det * star M.det = ((15 : ℂ) ^ 15) := by
    have h1 : M.det * M.conjTranspose.det =
        (((15 : ℕ) : ℂ) • (1 : Matrix (Fin 15) (Fin 15) ℂ)).det := by
      rw [← Matrix.det_mul, horth]
    rw [Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h1
    simpa using h1
  have hnorm_c : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) = (((15 : ℤ) ^ 15 : ℤ) : ℂ) := by
    rw [← eisenstein_mul_star a b, ← hdet, hdet_sq]
    norm_num
  have hnorm_z : a ^ 2 - a * b + b ^ 2 = (15 : ℤ) ^ 15 := Int.cast_injective hnorm_c
  have h15 : (15 : ℤ) ^ 15 = 5 ^ (2 * 7 + 1) * (3 : ℤ) ^ 15 := by norm_num
  have h5ndvd : ¬ ((5 : ℤ) ∣ (3 : ℤ) ^ 15) := by norm_num
  exact not_eisenstein_norm_eq_five_pow_odd 7 ((3 : ℤ) ^ 15) h5ndvd a b (hnorm_z.trans h15)

/--
**Disproof of the odd-prime-multiple existence claim** [dL84, Wi00]: contrary to the conjecture
stated on [Wikipedia](https://en.wikipedia.org/wiki/Butson-type_Hadamard_matrix#Existence), it is
not true that a Butson-type Hadamard matrix H(p, m p) exists for every odd prime p \ge 3 and
every positive integer m \ge 1 (for instance, no H(3, 15) matrix exists).
-/
theorem not_forall_odd_prime_mul_exists :
    ¬ ∀ (p m : ℕ), p.Prime → 3 ≤ p → 1 ≤ m →
      ∃ M, IsButsonHadamard (n := m * p) p M := by
  intro h
  exact not_exists_isButsonHadamard_three_fifteen (h 3 5 Nat.prime_three (by omega) (by omega))

end NonExistenceH315

end ButsonHadamardMatrix
