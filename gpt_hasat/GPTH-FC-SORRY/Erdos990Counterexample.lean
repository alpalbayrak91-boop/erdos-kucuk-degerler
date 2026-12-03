/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdos Problem 990 — Complete Universal Proof of Counterexample and Main Disproof

What this file proves (universally, with zero sorry and zero decide shortcuts):
- `Erdos990.erdos_990.variants.counterexample`: For every `n >= 1`, there exists `f : ℂ[X]`
  with `f.coeff 0 ≠ 0`, `f.support.card = n`, `M f < 3`, and a positive real root `x > 0`
  of exact multiplicity `n - 1` (Alexeev-Putterman-Sawhney-Sellke-Valiant, arXiv:2604.06609).
- `Erdos990.erdos_990`: Negation of the sparse Erdos-Turan discrepancy bound for all `C : ℝ`.

What this file does NOT prove:
- `Erdos990.erdos_990.variants.erdos_turan` and `Erdos990.erdos_990.variants.hayman`
  are outside the scope of this file and remain open in upstream `990.lean`.
-/

@[expose] public section

open Polynomial Filter Topology
open scoped Real Finset

namespace Erdos990

open scoped Classical in
noncomputable def rootArgCount (f : ℂ[X]) (I : Set ℝ) : ℕ :=
  f.roots.countP fun z =>
    (if Complex.arg z < 0 then Complex.arg z + 2 * π else Complex.arg z) ∈ I

noncomputable def M (f : ℂ[X]) : ℝ :=
  (∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i‖) /
    Real.sqrt (‖f.coeff 0‖ * ‖f.leadingCoeff‖)

namespace CounterexampleProof

/-! ### Part 1: Algebraic Vandermonde / Lagrange Identity -/

private lemma lagrange_basis_natDegree {s : ℕ} (v : Fin (s + 1) → ℝ) (hv : Function.Injective v)
    (i : Fin (s + 1)) :
    (Lagrange.basis Finset.univ v i).natDegree = s ∧
    (Lagrange.basis Finset.univ v i).leadingCoeff =
      (∏ j ∈ Finset.univ.erase i, (v i - v j))⁻¹ := by
  have hne : ∀ j ∈ Finset.univ.erase i, (v i - v j)⁻¹ ≠ 0 := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    exact inv_ne_zero (sub_ne_zero.mpr (fun h => hji (hv h.symm)))
  have hfac : ∀ j ∈ Finset.univ.erase i,
      (C (v i - v j)⁻¹ * (X - C (v j))).natDegree = 1 ∧
      (C (v i - v j)⁻¹ * (X - C (v j))).leadingCoeff = (v i - v j)⁻¹ := by
    intro j hj
    have h0 : (v i - v j)⁻¹ ≠ 0 := hne j hj
    constructor
    · rw [natDegree_C_mul h0, natDegree_X_sub_C]
    · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_sub_C, mul_one]
  have hnz : ∀ j ∈ Finset.univ.erase i, C (v i - v j)⁻¹ * (X - C (v j)) ≠ 0 := by
    intro j hj
    exact mul_ne_zero (C_ne_zero.mpr (hne j hj)) (X_sub_C_ne_zero _)
  rw [Lagrange.basis]
  simp only [Lagrange.basisDivisor]
  constructor
  · rw [natDegree_prod _ _ hnz]
    calc ∑ j ∈ Finset.univ.erase i, (C (v i - v j)⁻¹ * (X - C (v j))).natDegree
        = ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_congr rfl (fun j hj => (hfac j hj).1)
      _ = (Finset.univ.erase i).card := by simp
      _ = s := by simp
  · rw [leadingCoeff_prod]
    calc ∏ j ∈ Finset.univ.erase i, (C (v i - v j)⁻¹ * (X - C (v j))).leadingCoeff
        = ∏ j ∈ Finset.univ.erase i, (v i - v j)⁻¹ := Finset.prod_congr rfl (fun j hj => (hfac j hj).2)
      _ = (∏ j ∈ Finset.univ.erase i, (v i - v j))⁻¹ := by rw [Finset.prod_inv_distrib]

private lemma sum_eval_div_prod_eq_coeff {s : ℕ} (v : Fin (s + 1) → ℝ) (hv : Function.Injective v)
    (q : ℝ[X]) (hq : q.degree < ((Finset.univ : Finset (Fin (s + 1))).card : WithBot ℕ)) :
    ∑ i : Fin (s + 1), q.eval (v i) * (∏ j ∈ Finset.univ.erase i, (v i - v j))⁻¹ =
      q.coeff s := by
  have hinterp : Lagrange.interpolate Finset.univ v (fun i => q.eval (v i)) = q :=
    (Lagrange.eq_interpolate (hv.injOn) hq).symm
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff s) hinterp
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ⟨hdeg, hlc⟩ := lagrange_basis_natDegree v hv i
  have h1 : (Lagrange.basis Finset.univ v i).coeff s = (Lagrange.basis Finset.univ v i).leadingCoeff := by
    rw [leadingCoeff, hdeg]
  rw [h1, hlc]

private noncomputable def scaledDescPoly (d : ℝ) (k : ℕ) : ℝ[X] :=
  ∏ r ∈ Finset.range k, (C d * X - C (r : ℝ))

private lemma scaledDescPoly_eval (d : ℝ) (hd : d ≠ 0) (m k : ℕ) :
    (scaledDescPoly d k).eval ((m : ℝ) / d) = ((m.descFactorial k : ℕ) : ℝ) := by
  induction k with
  | zero => simp [scaledDescPoly]
  | succ k ih =>
    rw [scaledDescPoly, Finset.prod_range_succ, eval_mul, ← scaledDescPoly, ih]
    simp only [eval_sub, eval_mul, eval_C, eval_X, mul_div_cancel₀ _ hd]
    rw [Nat.descFactorial_succ]
    by_cases hkm : m < k
    · have h0 : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hkm
      simp [h0]
    · have hle : k ≤ m := Nat.le_of_not_lt hkm
      rw [Nat.cast_mul, Nat.cast_sub hle, mul_comm]

private lemma scaledDescPoly_natDegree_le (d : ℝ) (k : ℕ) :
    (scaledDescPoly d k).natDegree ≤ k := by
  induction k with
  | zero => simp [scaledDescPoly]
  | succ k ih =>
    rw [scaledDescPoly, Finset.prod_range_succ, ← scaledDescPoly]
    have h1 : (C d * X - C (k : ℝ)).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact (natDegree_mul_le).trans (by simp)
    exact (natDegree_mul_le).trans (Nat.add_le_add ih h1)

private lemma scaledDescPoly_coeff_top (d : ℝ) (hd : d ≠ 0) (k : ℕ) :
    (scaledDescPoly d k).natDegree = k ∧ (scaledDescPoly d k).leadingCoeff = d ^ k := by
  have hfac : ∀ r ∈ Finset.range k,
      (C d * X - C (r : ℝ)).natDegree = 1 ∧ (C d * X - C (r : ℝ)).leadingCoeff = d := by
    intro r _
    have h1 : (C d * X).natDegree = 1 := by rw [natDegree_C_mul hd, natDegree_X]
    have hlt : (C (r : ℝ)).degree < (C d * X).degree := by
      rw [degree_C_mul hd, degree_X]
      exact lt_of_le_of_lt degree_C_le (by decide)
    constructor
    · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h1, natDegree_C]; omega), h1]
    · rw [leadingCoeff_sub_of_degree_lt hlt, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]
  have hnz : ∀ r ∈ Finset.range k, C d * X - C (r : ℝ) ≠ 0 := by
    intro r hr h0
    have := (hfac r hr).2
    rw [h0, leadingCoeff_zero] at this
    exact hd this.symm
  rw [scaledDescPoly]
  constructor
  · rw [natDegree_prod _ _ hnz]
    calc ∑ r ∈ Finset.range k, (C d * X - C (r : ℝ)).natDegree
        = ∑ _r ∈ Finset.range k, 1 := Finset.sum_congr rfl (fun r hr => (hfac r hr).1)
      _ = k := by simp
  · rw [leadingCoeff_prod]
    calc ∏ r ∈ Finset.range k, (C d * X - C (r : ℝ)).leadingCoeff
        = ∏ _r ∈ Finset.range k, d := Finset.prod_congr rfl (fun r hr => (hfac r hr).2)
      _ = d ^ k := by simp

/-! ### Part 2: Purely Algebraic Root Multiplicity via Iterated Derivatives -/

private lemma iter_deriv_C_mul (a : ℂ) (p : ℂ[X]) (k : ℕ) :
    derivative^[k] (C a * p) = C a * derivative^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_C_mul]

private lemma iter_deriv_X_pow_eval_mul (m k : ℕ) (x : ℂ) :
    ((derivative^[k] (X ^ m : ℂ[X])).eval x) * x ^ k =
      ((m.descFactorial k : ℕ) : ℂ) * x ^ m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, derivative_X_pow]
    cases m with
    | zero =>
      simp [Nat.descFactorial_succ]
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [iter_deriv_C_mul, eval_mul, eval_C]
      have hpow : x ^ (k + 1) = x ^ k * x := pow_succ x k
      rw [hpow, ← mul_assoc, mul_assoc ((m + 1 : ℕ) : ℂ), ih m]
      have hdesc : (m + 1).descFactorial (k + 1) = (m + 1) * m.descFactorial k := by
        rw [Nat.succ_descFactorial_succ]
      rw [hdesc, Nat.cast_mul]
      ring

private lemma iter_deriv_linear_sum {ι : Type*} (S : Finset ι) (a : ι → ℂ) (e : ι → ℕ) (k : ℕ) :
    derivative^[k] (∑ i ∈ S, C (a i) * X ^ (e i)) =
      ∑ i ∈ S, C (a i) * derivative^[k] (X ^ (e i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.iterate_succ_apply', derivative_C_mul]

private lemma rootMultiplicity_eq_of_iter_deriv {g : ℂ[X]} {a : ℂ} {r : ℕ}
    (hg : g ≠ 0)
    (hzero : ∀ k < r, (derivative^[k] g).eval a = 0)
    (hnz : (derivative^[r] g).eval a ≠ 0) :
    g.rootMultiplicity a = r := by
  induction r generalizing g with
  | zero =>
    simp only [Function.iterate_zero_apply] at hnz
    exact rootMultiplicity_eq_zero hnz
  | succ r ih =>
    have hroot : g.IsRoot a := by
      have h0 := hzero 0 (Nat.zero_lt_succ r)
      simpa using h0
    have hm_pos : 0 < g.rootMultiplicity a := (rootMultiplicity_pos hg).mpr hroot
    set m := g.rootMultiplicity a with hm_def
    obtain ⟨q, hq_eq⟩ := pow_rootMultiplicity_dvd g a
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq_eq; exact hg hq_eq
    have hq_eval : q.eval a ≠ 0 := by
      intro h0
      have hdvd : (X - C a) ∣ q := dvd_iff_isRoot.mpr h0
      obtain ⟨q', rfl⟩ := hdvd
      have hpow : (X - C a) ^ (m + 1) ∣ g := by
        refine ⟨q', ?_⟩
        rw [hq_eq, pow_succ]; ring
      have hle := (le_rootMultiplicity_iff hg).mpr hpow
      omega
    have hderiv_eq : derivative g =
        (X - C a) ^ (m - 1) * (C (m : ℂ) * q + (X - C a) * derivative q) := by
      have h1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
      conv_lhs => rw [hq_eq]
      rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one]
      conv_rhs => rw [mul_add]
      have h2 : (X - C a) ^ m * derivative q = (X - C a) ^ (m - 1) * ((X - C a) * derivative q) := by
        conv_lhs => rw [h1, pow_succ]
        ring
      rw [h2]
      ring
    set w : ℂ[X] := C (m : ℂ) * q + (X - C a) * derivative q
    have hw_eval : w.eval a ≠ 0 := by
      simp only [w, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm_pos)) hq_eval
    have hw_ne : w ≠ 0 := fun h0 => hw_eval (by simp [h0])
    have hprod_ne : (X - C a) ^ (m - 1) * w ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) hw_ne
    have hdg_ne : derivative g ≠ 0 := by rw [hderiv_eq]; exact hprod_ne
    have hdg_rm : (derivative g).rootMultiplicity a = m - 1 := by
      rw [hderiv_eq, rootMultiplicity_mul hprod_ne, rootMultiplicity_X_sub_C_pow,
          rootMultiplicity_eq_zero hw_eval, add_zero]
    have hih := ih hdg_ne
      (fun k hk => by
        have := hzero (k + 1) (Nat.succ_lt_succ hk)
        rwa [Function.iterate_succ_apply] at this)
      (by
        rw [Function.iterate_succ_apply] at hnz
        exact hnz)
    omega

/-! ### Part 3: Lacunary Polynomial Construction for N >= 1, K >= 2 -/

private def expIdx (N K : ℕ) (j : Fin (N + 2)) : ℕ :=
  if j.val = 0 then 0 else K ^ (j.val - 1)

private lemma expIdx_strictMono (N K : ℕ) (hK : 2 ≤ K) : StrictMono (expIdx N K) := by
  intro i j hij
  simp only [expIdx]
  split_ifs with hi hj
  · omega
  · exact Nat.one_le_pow _ _ (by omega)
  · omega
  · exact Nat.pow_lt_pow_right (by omega) (by omega)

private lemma expIdx_zero (N K : ℕ) : expIdx N K 0 = 0 := by
  simp [expIdx]

private lemma expIdx_last (N K : ℕ) : expIdx N K (Fin.last (N + 1)) = K ^ N := by
  simp [expIdx]

private noncomputable def lam (N K : ℕ) (j : Fin (N + 2)) : ℝ :=
  (expIdx N K j : ℝ) / ((K ^ N : ℕ) : ℝ)

private lemma lam_strictMono (N K : ℕ) (hK : 2 ≤ K) : StrictMono (lam N K) := by
  intro i j hij
  unfold lam
  have hd : (0 : ℝ) < ((K ^ N : ℕ) : ℝ) := by positivity
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (expIdx_strictMono N K hK hij)) hd

private lemma lam_zero (N K : ℕ) : lam N K 0 = 0 := by
  simp [lam, expIdx]

private lemma lam_last (N K : ℕ) (hK : 2 ≤ K) : lam N K (Fin.last (N + 1)) = 1 := by
  unfold lam
  rw [expIdx_last]
  have hd : ((K ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  exact div_self hd

private noncomputable def prodP (N K : ℕ) (j : Fin (N + 2)) : ℝ :=
  ∏ l ∈ Finset.univ.erase j, (lam N K j - lam N K l)

private noncomputable def delta (N K : ℕ) (j : Fin (N + 2)) : ℝ :=
  |prodP N K j|

private lemma prodP_ne_zero (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) : prodP N K j ≠ 0 := by
  unfold prodP
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  have hlj : l ≠ j := Finset.ne_of_mem_erase hl
  exact sub_ne_zero.mpr (fun h => hlj ((lam_strictMono N K hK).injective h.symm))

private lemma delta_pos (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) : 0 < delta N K j :=
  abs_pos.mpr (prodP_ne_zero N K hK j)

private noncomputable def Tval (N K : ℕ) : ℝ :=
  (Real.sqrt 2 * Real.sqrt (delta N K (Fin.last (N + 1)) / delta N K 0))⁻¹

private lemma Tval_pos (N K : ℕ) (hK : 2 ≤ K) : 0 < Tval N K := by
  unfold Tval
  have h0 := delta_pos N K hK 0
  have h1 := delta_pos N K hK (Fin.last (N + 1))
  positivity

private noncomputable def rootX (N K : ℕ) : ℝ :=
  Real.exp (2 * Real.log (Tval N K) / ((K ^ N : ℕ) : ℝ))

private lemma rootX_pos (N K : ℕ) : 0 < rootX N K := Real.exp_pos _

private lemma rootX_pow_expIdx (N K : ℕ) (j : Fin (N + 2)) :
    (rootX N K) ^ (expIdx N K j) = Real.exp (2 * lam N K j * Real.log (Tval N K)) := by
  unfold rootX lam
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private noncomputable def coeffR (N K : ℕ) (j : Fin (N + 2)) : ℝ :=
  (prodP N K j)⁻¹ * ((rootX N K) ^ (expIdx N K j))⁻¹

private lemma coeffR_ne_zero (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) : coeffR N K j ≠ 0 := by
  unfold coeffR
  exact mul_ne_zero (inv_ne_zero (prodP_ne_zero N K hK j)) (inv_ne_zero (pow_ne_zero _ (rootX_pos N K).ne'))

private noncomputable def fPoly (N K : ℕ) : ℂ[X] :=
  ∑ j : Fin (N + 2), C (coeffR N K j : ℂ) * X ^ (expIdx N K j)

private lemma fPoly_coeff_expIdx (N K : ℕ) (hK : 2 ≤ K) (j : Fin (N + 2)) :
    (fPoly N K).coeff (expIdx N K j) = (coeffR N K j : ℂ) := by
  unfold fPoly
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : expIdx N K j ≠ expIdx N K i :=
      fun h => hij ((expIdx_strictMono N K hK).injective h).symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma fPoly_coeff_eq_zero_of_not_mem (N K : ℕ) (m : ℕ)
    (hm : m ∉ Finset.univ.image (expIdx N K)) :
    (fPoly N K).coeff m = 0 := by
  unfold fPoly
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : m ≠ expIdx N K j := by
    intro h; exact hm (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩)
  simp [hne]

private lemma fPoly_support (N K : ℕ) (hK : 2 ≤ K) :
    (fPoly N K).support = Finset.univ.image (expIdx N K) := by
  ext m
  simp only [mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hm
    by_contra hnot
    exact hm (fPoly_coeff_eq_zero_of_not_mem N K m (by simpa using hnot))
  · rintro ⟨j, rfl⟩
    rw [fPoly_coeff_expIdx N K hK j]
    exact Complex.ofReal_ne_zero.mpr (coeffR_ne_zero N K hK j)

private lemma fPoly_support_card (N K : ℕ) (hK : 2 ≤ K) :
    (fPoly N K).support.card = N + 2 := by
  rw [fPoly_support N K hK, Finset.card_image_of_injective _ (expIdx_strictMono N K hK).injective]
  simp

private lemma fPoly_coeff_zero (N K : ℕ) (hK : 2 ≤ K) :
    (fPoly N K).coeff 0 = (coeffR N K 0 : ℂ) := by
  rw [← expIdx_zero N K, fPoly_coeff_expIdx N K hK 0]

private lemma fPoly_coeff_zero_ne (N K : ℕ) (hK : 2 ≤ K) :
    (fPoly N K).coeff 0 ≠ 0 := by
  rw [fPoly_coeff_zero N K hK]
  exact Complex.ofReal_ne_zero.mpr (coeffR_ne_zero N K hK 0)

private lemma fPoly_ne_zero (N K : ℕ) (hK : 2 ≤ K) : fPoly N K ≠ 0 := by
  intro h0
  have := fPoly_coeff_zero_ne N K hK
  rw [h0, coeff_zero] at this
  exact this rfl

private lemma fPoly_natDegree (N K : ℕ) (hK : 2 ≤ K) :
    (fPoly N K).natDegree = K ^ N := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    apply fPoly_coeff_eq_zero_of_not_mem
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
    have hle : expIdx N K j ≤ expIdx N K (Fin.last (N + 1)) :=
      (expIdx_strictMono N K hK).monotone (Fin.le_last j)
    rw [expIdx_last] at hle
    omega
  · apply le_natDegree_of_ne_zero
    rw [← expIdx_last N K, fPoly_coeff_expIdx N K hK (Fin.last (N + 1))]
    exact Complex.ofReal_ne_zero.mpr (coeffR_ne_zero N K hK (Fin.last (N + 1)))

private lemma fPoly_leadingCoeff (N K : ℕ) (hK : 2 ≤ K) :
    (fPoly N K).leadingCoeff = (coeffR N K (Fin.last (N + 1)) : ℂ) := by
  rw [leadingCoeff, fPoly_natDegree N K hK, ← expIdx_last N K, fPoly_coeff_expIdx N K hK]

private lemma fPoly_rootMultiplicity (N K : ℕ) (hK : 2 ≤ K) :
    (fPoly N K).rootMultiplicity (rootX N K : ℂ) = N + 1 := by
  have hd_pos : (0 : ℝ) < ((K ^ N : ℕ) : ℝ) := by positivity
  have hd_ne : ((K ^ N : ℕ) : ℝ) ≠ 0 := hd_pos.ne'
  have heval_k : ∀ k : ℕ,
      ((derivative^[k] (fPoly N K)).eval (rootX N K : ℂ)) * (rootX N K : ℂ) ^ k =
        ((∑ j : Fin (N + 2), ((expIdx N K j).descFactorial k : ℝ) * (prodP N K j)⁻¹ : ℝ) : ℂ) := by
    intro k
    unfold fPoly
    rw [iter_deriv_linear_sum, eval_finsetSum, Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, mul_assoc, iter_deriv_X_pow_eval_mul]
    have hrx : ((rootX N K : ℂ) ^ expIdx N K j) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (rootX_pos N K).ne')
    unfold coeffR
    push_cast
    field_simp [hrx]
  have hsum_eq : ∀ k ≤ N + 1,
      (∑ j : Fin (N + 2), ((expIdx N K j).descFactorial k : ℝ) * (prodP N K j)⁻¹) =
        (scaledDescPoly ((K ^ N : ℕ) : ℝ) k).coeff (N + 1) := by
    intro k hk
    have hdeg_lt : (scaledDescPoly ((K ^ N : ℕ) : ℝ) k).degree <
        ((Finset.univ : Finset (Fin (N + 2))).card : WithBot ℕ) := by
      refine lt_of_le_of_lt degree_le_natDegree ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le ((scaledDescPoly_natDegree_le _ k).trans hk))
    have hlag := sum_eval_div_prod_eq_coeff (lam N K) (lam_strictMono N K hK).injective
      (scaledDescPoly ((K ^ N : ℕ) : ℝ) k) hdeg_lt
    rw [← hlag]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hev : (scaledDescPoly ((K ^ N : ℕ) : ℝ) k).eval (lam N K j) =
        ((expIdx N K j).descFactorial k : ℝ) := by
      unfold lam; exact scaledDescPoly_eval _ hd_ne _ _
    rw [hev, prodP]
  apply rootMultiplicity_eq_of_iter_deriv (fPoly_ne_zero N K hK)
  · intro k hk
    have hxpow : (rootX N K : ℂ) ^ k ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (rootX_pos N K).ne')
    have hmul := heval_k k
    rw [hsum_eq k (Nat.le_of_lt hk)] at hmul
    have hcoeff0 : (scaledDescPoly ((K ^ N : ℕ) : ℝ) k).coeff (N + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (scaledDescPoly_natDegree_le _ k) hk)
    rw [hcoeff0, Complex.ofReal_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hxpow
  · intro h0
    have hmul := heval_k (N + 1)
    rw [h0, zero_mul, hsum_eq (N + 1) le_rfl] at hmul
    have ⟨hdeg, hlc⟩ := scaledDescPoly_coeff_top ((K ^ N : ℕ) : ℝ) hd_ne (N + 1)
    have hcoeff_top : (scaledDescPoly ((K ^ N : ℕ) : ℝ) (N + 1)).coeff (N + 1) =
        ((K ^ N : ℕ) : ℝ) ^ (N + 1) := by
      rw [← hlc, leadingCoeff, hdeg]
    rw [hcoeff_top] at hmul
    have hne : ((((K ^ N : ℕ) : ℝ) ^ (N + 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hd_ne)
    exact hne hmul.symm

/-! ### Part 4: Exact Formula for M(f_{N, K}) and Limit 2 * sqrt 2 as K -> infty -/

private lemma M_fPoly_eq (N K : ℕ) (hK : 2 ≤ K) :
    M (fPoly N K) = 1 / Real.sqrt 2 +
      (1 / Real.sqrt 2) * ∑ i : Fin N,
        (delta N K 0 / delta N K ⟨i.val + 1, by omega⟩) *
          Real.exp (-2 * lam N K ⟨i.val + 1, by omega⟩ * Real.log (Tval N K)) +
      Real.sqrt 2 := by
  unfold M
  have hsum_norm : (∑ i ∈ Finset.range ((fPoly N K).natDegree + 1), ‖(fPoly N K).coeff i‖) =
      ∑ j : Fin (N + 2), |coeffR N K j| := by
    have hsub : (fPoly N K).support ⊆ Finset.range ((fPoly N K).natDegree + 1) := by
      intro m hm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp m hm))
    rw [← Finset.sum_subset hsub (fun m _ hm => by simp [notMem_support_iff.mp hm])]
    rw [fPoly_support N K hK, Finset.sum_image (fun a _ b _ h => (expIdx_strictMono N K hK).injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fPoly_coeff_expIdx N K hK j, Complex.norm_real, Real.norm_eq_abs]
  rw [hsum_norm, fPoly_coeff_zero N K hK, fPoly_leadingCoeff N K hK]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have hT_pos : 0 < Tval N K := Tval_pos N K hK
  have hd0_pos : 0 < delta N K 0 := delta_pos N K hK 0
  have hdlast_pos : 0 < delta N K (Fin.last (N + 1)) := delta_pos N K hK (Fin.last (N + 1))
  have habs_c : ∀ j : Fin (N + 2),
      |coeffR N K j| = (delta N K j)⁻¹ * Real.exp (-2 * lam N K j * Real.log (Tval N K)) := by
    intro j
    unfold coeffR delta
    rw [abs_mul, abs_inv, abs_inv, rootX_pow_expIdx N K j, abs_of_pos (Real.exp_pos _),
        ← Real.exp_neg]
    congr 2; ring
  have hc0 : |coeffR N K 0| = (delta N K 0)⁻¹ := by
    rw [habs_c 0, lam_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
  have hclast : |coeffR N K (Fin.last (N + 1))| = 2 / delta N K 0 := by
    rw [habs_c (Fin.last (N + 1)), lam_last N K hK]
    have hexp : Real.exp (-2 * 1 * Real.log (Tval N K)) = (Tval N K)⁻¹ ^ 2 := by
      rw [show -2 * 1 * Real.log (Tval N K) = Real.log (Tval N K) * (-2 : ℝ) by ring]
      rw [Real.exp_mul, Real.exp_log hT_pos, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast, zpow_neg, zpow_two, inv_pow, sq]
    rw [hexp]
    unfold Tval
    rw [inv_inv, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (div_nonneg hdlast_pos.le hd0_pos.le)]
    field_simp [hdlast_pos.ne', hd0_pos.ne']
  have hden : Real.sqrt (|coeffR N K 0| * |coeffR N K (Fin.last (N + 1))|) =
      Real.sqrt 2 / delta N K 0 := by
    rw [hc0, hclast]
    have h1 : (delta N K 0)⁻¹ * (2 / delta N K 0) = 2 / (delta N K 0) ^ 2 := by ring
    rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hd0_pos.le]
  rw [hden]
  have hsplit : (∑ j : Fin (N + 2), |coeffR N K j|) =
      |coeffR N K 0| +
      (∑ i : Fin N, |coeffR N K ⟨i.val + 1, by omega⟩|) +
      |coeffR N K (Fin.last (N + 1))| := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ]
    rfl
  rw [hsplit, hc0, hclast]
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hterm_last : (2 / delta N K 0) / (Real.sqrt 2 / delta N K 0) = Real.sqrt 2 := by
    field_simp [hd0_pos.ne', hsq2.ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hterm_zero : (delta N K 0)⁻¹ / (Real.sqrt 2 / delta N K 0) = 1 / Real.sqrt 2 := by
    field_simp [hd0_pos.ne', hsq2.ne']
  have hterm_mid :
      (∑ i : Fin N, |coeffR N K ⟨i.val + 1, by omega⟩|) / (Real.sqrt 2 / delta N K 0) =
      (1 / Real.sqrt 2) * ∑ i : Fin N,
        (delta N K 0 / delta N K ⟨i.val + 1, by omega⟩) *
          Real.exp (-2 * lam N K ⟨i.val + 1, by omega⟩ * Real.log (Tval N K)) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [habs_c ⟨i.val + 1, by omega⟩]
    field_simp [hd0_pos.ne', hsq2.ne']
  rw [add_div, add_div, hterm_zero, hterm_mid, hterm_last]

private lemma lam_mid_eq (N K : ℕ) (hK : 2 ≤ K) (i : Fin N) :
    lam N K ⟨i.val + 1, by omega⟩ = ((K : ℝ)⁻¹) ^ (N - i.val) := by
  unfold lam expIdx
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_pow, Nat.cast_pow, inv_pow]
  have hle : i.val ≤ N := Nat.le_of_lt i.isLt
  have hpow : (K : ℝ) ^ N = (K : ℝ) ^ i.val * (K : ℝ) ^ (N - i.val) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  field_simp [pow_ne_zero _ hK0]

private lemma delta_zero_eq (N K : ℕ) (hK : 2 ≤ K) :
    delta N K 0 = ∏ r : Fin N, ((K : ℝ)⁻¹) ^ (N - r.val) := by
  unfold delta prodP
  rw [Finset.abs_prod]
  have hcard : Finset.univ.erase (0 : Fin (N + 2)) =
      insert (Fin.last (N + 1)) (Finset.univ.image (fun r : Fin N => (⟨r.val + 1, by omega⟩ : Fin (N + 2)))) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image, true_and]
    constructor
    · intro hj
      by_cases hlast : j.val = N + 1
      · left; exact Fin.ext hlast
      · right
        have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro (rfl | ⟨r, rfl⟩)
      · exact Fin.ne_of_val_ne (by simp)
      · exact Fin.ne_of_val_ne (by simp)
  rw [hcard, Finset.prod_insert]
  · rw [lam_zero, lam_last N K hK, zero_sub, abs_neg, abs_one, one_mul]
    rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [zero_sub, abs_neg, lam_mid_eq N K hK r, abs_of_pos (by positivity)]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r hr
    have := congrArg Fin.val hr
    simp at this
    omega

private lemma delta_last_eq (N K : ℕ) (hK : 2 ≤ K) :
    delta N K (Fin.last (N + 1)) = ∏ r : Fin N, (1 - ((K : ℝ)⁻¹) ^ (N - r.val)) := by
  unfold delta prodP
  rw [Finset.abs_prod]
  have hcard : Finset.univ.erase (Fin.last (N + 1)) =
      insert (0 : Fin (N + 2)) (Finset.univ.image (fun r : Fin N => (⟨r.val + 1, by omega⟩ : Fin (N + 2)))) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image, true_and]
    constructor
    · intro hj
      by_cases h0 : j.val = 0
      · left; exact Fin.ext h0
      · right
        have hlt : j.val < N + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h => hj (Fin.ext h))
        exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro (rfl | ⟨r, rfl⟩)
      · exact Fin.ne_of_val_ne (by simp)
      · exact Fin.ne_of_val_ne (by simp; omega)
  rw [hcard, Finset.prod_insert]
  · rw [lam_last N K hK, lam_zero, sub_zero, abs_one, one_mul]
    rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [lam_mid_eq N K hK r]
    have hlt : ((K : ℝ)⁻¹) ^ (N - r.val) < 1 := by
      apply pow_lt_one₀ (by positivity) _ (by omega)
      rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < K)
    rw [abs_of_pos (sub_pos.mpr hlt)]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r hr
    have := congrArg Fin.val hr
    simp at this

private lemma tendsto_inv_nat_pow (m : ℕ) (hm : 0 < m) :
    Tendsto (fun K : ℕ => ((K : ℝ)⁻¹) ^ m) atTop (nhds 0) := by
  have h1 : Tendsto (fun K : ℕ => (K : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [zero_pow hm.ne'] using h1.pow m

private lemma tendsto_delta_last (N : ℕ) :
    Tendsto (fun K : ℕ => delta N K (Fin.last (N + 1))) atTop (nhds 1) := by
  have h1 : Tendsto (fun K : ℕ => ∏ r : Fin N, (1 - ((K : ℝ)⁻¹) ^ (N - r.val))) atTop
      (nhds (∏ _r : Fin N, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun r _ => ?_
    simpa using tendsto_const_nhds.sub (tendsto_inv_nat_pow (N - r.val) (by omega))
  simp only [Finset.prod_const_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  exact (delta_last_eq N K hK).symm

private lemma delta_mid_ratio_eq (N K : ℕ) (hK : 2 ≤ K) (i : Fin N) :
    delta N K 0 / delta N K ⟨i.val + 1, by omega⟩ =
      ((K : ℝ)⁻¹) ^ (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < i.val), (i.val - r.val)) /
      ((1 - ((K : ℝ)⁻¹) ^ (N - i.val)) *
       ∏ r ∈ Finset.univ.erase i,
         (if r.val < i.val then 1 - ((K : ℝ)⁻¹) ^ (i.val - r.val)
          else 1 - ((K : ℝ)⁻¹) ^ (r.val - i.val))) := by
  set e : ℝ := (K : ℝ)⁻¹
  have he_pos : 0 < e := by positivity
  have he_lt1 : e < 1 := by
    rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < K)
  have hmid_val : delta N K ⟨i.val + 1, by omega⟩ =
      e ^ (N - i.val) * (1 - e ^ (N - i.val)) *
      ∏ r ∈ Finset.univ.erase i,
        (if r.val < i.val then e ^ (N - i.val) * (1 - e ^ (i.val - r.val))
         else e ^ (N - r.val) * (1 - e ^ (r.val - i.val))) := by
    unfold delta prodP
    rw [Finset.abs_prod]
    set j0 : Fin (N + 2) := ⟨i.val + 1, by omega⟩
    have hcard : Finset.univ.erase j0 =
        insert (0 : Fin (N + 2)) (insert (Fin.last (N + 1))
          ((Finset.univ.erase i).image (fun r : Fin N => (⟨r.val + 1, by omega⟩ : Fin (N + 2))))) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hj
        by_cases h0 : j.val = 0
        · left; exact Fin.ext h0
        · by_cases hl : j.val = N + 1
          · right; left; exact Fin.ext hl
          · right; right
            refine ⟨⟨j.val - 1, by omega⟩, ⟨?_, Fin.ext (by dsimp; omega)⟩⟩
            intro heq
            have hv := congrArg Fin.val heq
            dsimp at hv
            exact hj (Fin.ext (by dsimp [j0]; omega))
      · rintro (rfl | rfl | ⟨r, hri, rfl⟩)
        · exact Fin.ne_of_val_ne (by simp [j0])
        · exact Fin.ne_of_val_ne (by simp [j0]; omega)
        · exact Fin.ne_of_val_ne (by simp [j0]; intro h; exact hri (Fin.ext h))
    rw [hcard, Finset.prod_insert, Finset.prod_insert]
    · rw [lam_zero, lam_last N K hK, lam_mid_eq N K hK i]
      have h1 : |e ^ (N - i.val) - 0| = e ^ (N - i.val) := by
        rw [sub_zero, abs_of_pos (pow_pos he_pos _)]
      have h2 : |e ^ (N - i.val) - 1| = 1 - e ^ (N - i.val) := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (pow_lt_one₀ he_pos.le he_lt1 (by omega)))]
      rw [h1, h2, ← mul_assoc]
      congr 1
      rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hri : r ≠ i := Finset.ne_of_mem_erase hr
      rw [lam_mid_eq N K hK r]
      split_ifs with hlt
      · have hsub : e ^ (N - i.val) - e ^ (N - r.val) =
            e ^ (N - i.val) * (1 - e ^ (i.val - r.val)) := by
          rw [mul_sub, mul_one, ← pow_add, show N - i.val + (i.val - r.val) = N - r.val by omega]
        rw [hsub, abs_of_pos (mul_pos (pow_pos he_pos _) (sub_pos.mpr (pow_lt_one₀ he_pos.le he_lt1 (by omega))))]
      · have hgt : i.val < r.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h => hri (Fin.ext h.symm))
        have hsub : e ^ (N - r.val) - e ^ (N - i.val) =
            e ^ (N - r.val) * (1 - e ^ (r.val - i.val)) := by
          rw [mul_sub, mul_one, ← pow_add, show N - r.val + (r.val - i.val) = N - i.val by omega]
        rw [abs_sub_comm, hsub, abs_of_pos (mul_pos (pow_pos he_pos _) (sub_pos.mpr (pow_lt_one₀ he_pos.le he_lt1 (by omega))))]
    · simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and]
      intro r _ hr
      have := congrArg Fin.val hr; simp at this; omega
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_or, not_exists, not_and]
      exact ⟨Fin.ne_of_val_ne (by simp), fun r _ hr => by have := congrArg Fin.val hr; simp at this⟩
  rw [delta_zero_eq N K hK, hmid_val]
  have hprod_split : (∏ r ∈ Finset.univ.erase i,
      (if r.val < i.val then e ^ (N - i.val) * (1 - e ^ (i.val - r.val))
       else e ^ (N - r.val) * (1 - e ^ (r.val - i.val)))) =
      (∏ r ∈ Finset.univ.erase i, if r.val < i.val then e ^ (N - i.val) else e ^ (N - r.val)) *
      (∏ r ∈ Finset.univ.erase i,
        if r.val < i.val then 1 - e ^ (i.val - r.val) else 1 - e ^ (r.val - i.val)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    split_ifs <;> rfl
  rw [hprod_split]
  have hnum_split : (∏ r : Fin N, e ^ (N - r.val)) =
      e ^ (N - i.val) * ∏ r ∈ Finset.univ.erase i, e ^ (N - r.val) :=
    (Finset.mul_prod_erase Finset.univ (fun r : Fin N => e ^ (N - r.val)) (Finset.mem_univ i)).symm
  have hratio_pow :
      (∏ r ∈ Finset.univ.erase i, e ^ (N - r.val)) /
      (∏ r ∈ Finset.univ.erase i, if r.val < i.val then e ^ (N - i.val) else e ^ (N - r.val)) =
      e ^ (∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < i.val), (i.val - r.val)) := by
    rw [← Finset.prod_div_distrib]
    have h1 : ∀ r ∈ Finset.univ.erase i,
        e ^ (N - r.val) / (if r.val < i.val then e ^ (N - i.val) else e ^ (N - r.val)) =
        if r.val < i.val then e ^ (i.val - r.val) else 1 := by
      intro r _
      split_ifs with hlt
      · rw [show N - r.val = (N - i.val) + (i.val - r.val) by omega, pow_add,
            mul_div_cancel_left₀ _ (pow_ne_zero _ he_pos.ne')]
      · exact div_self (pow_ne_zero _ he_pos.ne')
    rw [Finset.prod_congr rfl h1, ← Finset.prod_filter]
    have hfilt : (Finset.univ.erase i).filter (fun r : Fin N => r.val < i.val) =
        Finset.univ.filter (fun r : Fin N => r.val < i.val) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨Fin.ne_of_val_ne (by omega), h⟩⟩
    rw [hfilt, Finset.prod_pow_eq_pow_sum]
  have hden_ne1 : e ^ (N - i.val) ≠ 0 := pow_ne_zero _ he_pos.ne'
  have hden_ne2 : (∏ r ∈ Finset.univ.erase i, if r.val < i.val then e ^ (N - i.val) else e ^ (N - r.val)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r _; split_ifs <;> exact pow_ne_zero _ he_pos.ne'
  have hden_ne3 : 1 - e ^ (N - i.val) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ he_pos.le he_lt1 (by omega))).ne'
  have hden_ne4 : (∏ r ∈ Finset.univ.erase i,
      if r.val < i.val then 1 - e ^ (i.val - r.val) else 1 - e ^ (r.val - i.val)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    have hri : r ≠ i := Finset.ne_of_mem_erase hr
    split_ifs with hlt
    · exact (sub_pos.mpr (pow_lt_one₀ he_pos.le he_lt1 (by omega))).ne'
    · have hgt : i.val < r.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h => hri (Fin.ext h.symm))
      exact (sub_pos.mpr (pow_lt_one₀ he_pos.le he_lt1 (by omega))).ne'
  rw [hnum_split]
  calc (e ^ (N - i.val) * ∏ r ∈ Finset.univ.erase i, e ^ (N - r.val)) /
        (e ^ (N - i.val) * (1 - e ^ (N - i.val)) *
         ((∏ r ∈ Finset.univ.erase i, if r.val < i.val then e ^ (N - i.val) else e ^ (N - r.val)) *
          ∏ r ∈ Finset.univ.erase i, if r.val < i.val then 1 - e ^ (i.val - r.val) else 1 - e ^ (r.val - i.val)))
      = ((∏ r ∈ Finset.univ.erase i, e ^ (N - r.val)) /
         (∏ r ∈ Finset.univ.erase i, if r.val < i.val then e ^ (N - i.val) else e ^ (N - r.val))) /
        ((1 - e ^ (N - i.val)) *
         ∏ r ∈ Finset.univ.erase i, if r.val < i.val then 1 - e ^ (i.val - r.val) else 1 - e ^ (r.val - i.val)) := by
          field_simp [hden_ne1, hden_ne2, hden_ne3, hden_ne4]
    _ = _ := by rw [hratio_pow]

private lemma tendsto_delta_mid_ratio (N : ℕ) (i : Fin N) :
    Tendsto (fun K : ℕ => delta N K 0 / delta N K ⟨i.val + 1, by omega⟩) atTop
      (nhds (if i.val = 0 then 1 else 0)) := by
  set expPow : ℕ := ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < i.val), (i.val - r.val)
  have hden : Tendsto (fun K : ℕ =>
      (1 - ((K : ℝ)⁻¹) ^ (N - i.val)) *
      ∏ r ∈ Finset.univ.erase i,
        (if r.val < i.val then 1 - ((K : ℝ)⁻¹) ^ (i.val - r.val)
         else 1 - ((K : ℝ)⁻¹) ^ (r.val - i.val))) atTop (nhds 1) := by
    have h1 : Tendsto (fun K : ℕ => 1 - ((K : ℝ)⁻¹) ^ (N - i.val)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_nat_pow (N - i.val) (by omega))
    have h2 : Tendsto (fun K : ℕ => ∏ r ∈ Finset.univ.erase i,
        (if r.val < i.val then 1 - ((K : ℝ)⁻¹) ^ (i.val - r.val)
         else 1 - ((K : ℝ)⁻¹) ^ (r.val - i.val))) atTop (nhds (∏ _r ∈ Finset.univ.erase i, (1 : ℝ))) := by
      refine tendsto_finsetProd _ fun r hr => ?_
      have hri : r ≠ i := Finset.ne_of_mem_erase hr
      by_cases hlt : r.val < i.val
      · simp only [hlt, ↓reduceIte]
        simpa using tendsto_const_nhds.sub (tendsto_inv_nat_pow (i.val - r.val) (by omega))
      · simp only [hlt, ↓reduceIte]
        have hgt : i.val < r.val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h => hri (Fin.ext h.symm))
        simpa using tendsto_const_nhds.sub (tendsto_inv_nat_pow (r.val - i.val) (by omega))
    simp only [Finset.prod_const_one] at h2
    simpa using h1.mul h2
  have hnum : Tendsto (fun K : ℕ => ((K : ℝ)⁻¹) ^ expPow) atTop
      (nhds (if i.val = 0 then 1 else 0)) := by
    split_ifs with hi0
    · have hexp0 : expPow = 0 := by
        unfold expPow
        refine Finset.sum_eq_zero fun r hr => ?_
        have := (Finset.mem_filter.mp hr).2
        omega
      rw [hexp0]
      simp
    · have hexp_pos : 0 < expPow := by
        have h0mem : (⟨0, by omega⟩ : Fin N) ∈ Finset.univ.filter (fun r : Fin N => r.val < i.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hi0⟩
        have hle : i.val - 0 ≤ expPow :=
          Finset.single_le_sum (f := fun r : Fin N => i.val - r.val)
            (fun _ _ => Nat.zero_le _) h0mem
        omega
      exact tendsto_inv_nat_pow expPow hexp_pos
  have hdiv : Tendsto (fun K : ℕ => ((K : ℝ)⁻¹) ^ expPow /
      ((1 - ((K : ℝ)⁻¹) ^ (N - i.val)) *
       ∏ r ∈ Finset.univ.erase i,
         (if r.val < i.val then 1 - ((K : ℝ)⁻¹) ^ (i.val - r.val)
          else 1 - ((K : ℝ)⁻¹) ^ (r.val - i.val)))) atTop
      (nhds ((if i.val = 0 then 1 else 0) / 1)) :=
    hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  exact (delta_mid_ratio_eq N K hK i).symm

private lemma tendsto_exp_mid_term (N : ℕ) (i : Fin N) :
    Tendsto (fun K : ℕ => Real.exp (-2 * lam N K ⟨i.val + 1, by omega⟩ * Real.log (Tval N K)))
      atTop (nhds 1) := by
  suffices h : Tendsto (fun K : ℕ => -2 * lam N K ⟨i.val + 1, by omega⟩ * Real.log (Tval N K))
      atTop (nhds 0) by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h
  have hlam0 : Tendsto (fun K : ℕ => lam N K ⟨i.val + 1, by omega⟩) atTop (nhds 0) := by
    refine (tendsto_inv_nat_pow (N - i.val) (by omega)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with K hK
    exact (lam_mid_eq N K hK i).symm
  have hlogK_div_K : Tendsto (fun K : ℕ => Real.log (K : ℝ) / (K : ℝ)) atTop (nhds 0) := by
    have hreal : Tendsto (fun x : ℝ => (Real.log x) ^ 1 / (1 * x + 0)) atTop (nhds 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [Function.comp_def] using hreal.comp tendsto_natCast_atTop_atTop
  have hlam_logK : Tendsto (fun K : ℕ => lam N K ⟨i.val + 1, by omega⟩ * Real.log (K : ℝ))
      atTop (nhds 0) := by
    have hpow_le : ∀ K : ℕ, 2 ≤ K →
        |lam N K ⟨i.val + 1, by omega⟩ * Real.log (K : ℝ)| ≤ Real.log (K : ℝ) / (K : ℝ) := by
      intro K hK
      rw [lam_mid_eq N K hK i]
      have hlog_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
      have hK_pos : (0 : ℝ) < K := by positivity
      rw [abs_of_nonneg (mul_nonneg (by positivity) hlog_nn)]
      have hinv_le1 : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ K))
      have hp : ((K : ℝ)⁻¹) ^ (N - i.val) ≤ (K : ℝ)⁻¹ := by
        have h1 : 1 ≤ N - i.val := by omega
        calc ((K : ℝ)⁻¹) ^ (N - i.val) ≤ ((K : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity) hinv_le1 h1
          _ = (K : ℝ)⁻¹ := pow_one _
      calc ((K : ℝ)⁻¹) ^ (N - i.val) * Real.log (K : ℝ) ≤ (K : ℝ)⁻¹ * Real.log (K : ℝ) :=
            mul_le_mul_of_nonneg_right hp hlog_nn
        _ = Real.log (K : ℝ) / (K : ℝ) := by rw [div_eq_inv_mul]
    refine squeeze_zero_norm' ?_ hlogK_div_K
    filter_upwards [eventually_ge_atTop 2] with K hK
    simpa [Real.norm_eq_abs] using hpow_le K hK
  have hlogT_eq : ∀ K : ℕ, 2 ≤ K →
      Real.log (Tval N K) = -Real.log (Real.sqrt 2) - (1 / 2) * Real.log (delta N K (Fin.last (N + 1))) -
        ((∑ r : Fin N, (N - r.val) : ℕ) : ℝ) / 2 * Real.log (K : ℝ) := by
    intro K hK
    have hd0 : delta N K 0 = ((K : ℝ)⁻¹) ^ (∑ r : Fin N, (N - r.val)) := by
      rw [delta_zero_eq N K hK, Finset.prod_pow_eq_pow_sum]
    have hdlast_pos : 0 < delta N K (Fin.last (N + 1)) := delta_pos N K hK (Fin.last (N + 1))
    have hd0_pos : 0 < delta N K 0 := delta_pos N K hK 0
    have hK_pos : (0 : ℝ) < K := by positivity
    unfold Tval
    rw [Real.log_inv, Real.log_mul (Real.sqrt_pos.mpr (by norm_num)).ne'
        (Real.sqrt_pos.mpr (div_pos hdlast_pos hd0_pos)).ne',
        Real.log_sqrt (div_nonneg hdlast_pos.le hd0_pos.le),
        Real.log_div hdlast_pos.ne' hd0_pos.ne', hd0, Real.log_pow, Real.log_inv]
    ring
  have hlog_dlast : Tendsto (fun K : ℕ => Real.log (delta N K (Fin.last (N + 1)))) atTop (nhds 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_delta_last N)
    simpa [Function.comp_def, Real.log_one] using this
  have hcomb : Tendsto (fun K : ℕ =>
      (-2 : ℝ) * (lam N K ⟨i.val + 1, by omega⟩ * (-Real.log (Real.sqrt 2) -
        (1 / 2) * Real.log (delta N K (Fin.last (N + 1)))) -
        ((∑ r : Fin N, (N - r.val) : ℕ) : ℝ) / 2 *
          (lam N K ⟨i.val + 1, by omega⟩ * Real.log (K : ℝ)))) atTop (nhds 0) := by
    have hpart1 : Tendsto (fun K : ℕ => lam N K ⟨i.val + 1, by omega⟩ *
        (-Real.log (Real.sqrt 2) - (1 / 2) * Real.log (delta N K (Fin.last (N + 1))))) atTop (nhds 0) := by
      simpa using hlam0.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hlog_dlast))
    have hpart2 : Tendsto (fun K : ℕ => ((∑ r : Fin N, (N - r.val) : ℕ) : ℝ) / 2 *
        (lam N K ⟨i.val + 1, by omega⟩ * Real.log (K : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hlam_logK
    have hsub := hpart1.sub hpart2
    rw [sub_zero] at hsub
    simpa using (tendsto_const_nhds (x := (-2 : ℝ))).mul hsub
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  rw [hlogT_eq K hK]
  ring

private lemma tendsto_M_fPoly (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun K : ℕ => M (fPoly N K)) atTop (nhds (2 * Real.sqrt 2)) := by
  have hsum : Tendsto (fun K : ℕ => ∑ i : Fin N,
      (delta N K 0 / delta N K ⟨i.val + 1, by omega⟩) *
        Real.exp (-2 * lam N K ⟨i.val + 1, by omega⟩ * Real.log (Tval N K))) atTop
      (nhds (∑ i : Fin N, (if i.val = 0 then (1 : ℝ) else 0) * 1)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (tendsto_delta_mid_ratio N i).mul (tendsto_exp_mid_term N i)
  have hsum_val : (∑ i : Fin N, (if i.val = 0 then (1 : ℝ) else 0) * 1) = 1 := by
    rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_val] at hsum
  have htot : Tendsto (fun K : ℕ => 1 / Real.sqrt 2 +
      (1 / Real.sqrt 2) * (∑ i : Fin N,
        (delta N K 0 / delta N K ⟨i.val + 1, by omega⟩) *
          Real.exp (-2 * lam N K ⟨i.val + 1, by omega⟩ * Real.log (Tval N K))) +
      Real.sqrt 2) atTop (nhds (1 / Real.sqrt 2 + (1 / Real.sqrt 2) * 1 + Real.sqrt 2)) := by
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hsum)).add tendsto_const_nhds
  have hlim : 1 / Real.sqrt 2 + (1 / Real.sqrt 2) * 1 + Real.sqrt 2 = 2 * Real.sqrt 2 := by
    have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsq2.ne']
    nlinarith [h2]
  rw [hlim] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with K hK
  exact (M_fPoly_eq N K hK).symm

end CounterexampleProof

/--
An internal OpenAI model (see [APSSV26b]) has disproved the conjecture, constructing, for every
`n >= 1`, a polynomial `f` with `n` non-zero coefficients such that `M < 3` and with a positive real
zero of multiplicity `n - 1`.
-/
@[category research solved, AMS 12 30]
theorem erdos_990.variants.counterexample :
    ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.support.card = n ∧ M f < 3 ∧
      ∃ x : ℝ, 0 < x ∧ f.rootMultiplicity (x : ℂ) = n - 1 := by
  intro n hn
  match n with
  | 0 => omega
  | 1 =>
    refine ⟨1, by simp, ?_, ?_, 1, one_pos, ?_⟩
    · have hsupp : (1 : ℂ[X]).support = {0} := by
        ext k
        simp only [mem_support_iff, coeff_one, Finset.mem_singleton]
        rcases k with _ | k <;> simp
      rw [hsupp]; simp
    · unfold M
      simp
    · simp
  | 2 =>
    refine ⟨X - 1, by simp, ?_, ?_, 1, one_pos, ?_⟩
    · have hsupp : (X - 1 : ℂ[X]).support = {0, 1} := by
        ext k
        simp only [mem_support_iff, coeff_sub, coeff_X, coeff_one, Finset.mem_insert,
          Finset.mem_singleton]
        rcases k with _ | _ | k <;> simp
      rw [hsupp]
      decide
    · unfold M
      have h1 : (X - 1 : ℂ[X]) = X - C 1 := by simp
      have hdeg : (X - 1 : ℂ[X]).natDegree = 1 := by rw [h1, natDegree_X_sub_C]
      have hlc : (X - 1 : ℂ[X]).leadingCoeff = 1 := by rw [h1, leadingCoeff_X_sub_C]
      rw [hdeg, hlc]
      simp [Finset.sum_range_succ, coeff_one]
      norm_num
    · have h1 : (X - 1 : ℂ[X]) = X - C 1 := by simp
      rw [h1, rootMultiplicity_X_sub_C]
      simp
  | N + 3 =>
    have hN : 1 ≤ N + 1 := by omega
    have hlt : 2 * Real.sqrt 2 < 3 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] ; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hev : ∀ᶠ K : ℕ in atTop, M (CounterexampleProof.fPoly (N + 1) K) < 3 :=
      (CounterexampleProof.tendsto_M_fPoly (N + 1) hN).eventually (gt_mem_nhds hlt)
    obtain ⟨K, hMK, hK2⟩ := (hev.and (eventually_ge_atTop 2)).exists
    refine ⟨CounterexampleProof.fPoly (N + 1) K,
      CounterexampleProof.fPoly_coeff_zero_ne (N + 1) K hK2,
      CounterexampleProof.fPoly_support_card (N + 1) K hK2,
      hMK,
      CounterexampleProof.rootX (N + 1) K,
      CounterexampleProof.rootX_pos (N + 1) K,
      CounterexampleProof.fPoly_rootMultiplicity (N + 1) K hK2⟩

/--
Disproof of the sparse Erdos-Turan discrepancy conjecture using
`erdos_990.variants.counterexample` with the degenerate interval `[0, 0]`.
-/
@[category research solved, question, AMS 12 30]
theorem erdos_990 :
    ¬ ∃ C : ℝ, ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * π →
      |(rootArgCount f (Set.Icc α β) : ℝ) - (β - α) / (2 * π) * (f.natDegree : ℝ)| ≤
        C * Real.sqrt ((f.support.card : ℝ) * Real.log (M f)) := by
  rintro ⟨C, hC⟩
  set B : ℝ := max C 0 + 1
  have hB_pos : 0 < B := by positivity
  set n : ℕ := ⌈B ^ 2 * Real.log 3⌉₊ + 4
  have hn1 : 1 ≤ n := by omega
  obtain ⟨f, hf0, hsupp, hM3, x, hx_pos, hrm⟩ := erdos_990.variants.counterexample n hn1
  have hbound := hC f hf0 0 0 le_rfl le_rfl (by positivity)
  simp only [sub_self, zero_div, zero_mul, sub_zero] at hbound
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at hbound
  have hcount : n - 1 ≤ rootArgCount f (Set.Icc 0 0) := by
    rw [← hrm, ← Polynomial.count_roots]
    unfold rootArgCount
    have harg : Complex.arg (x : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hx_pos.le
    have hpred : (if Complex.arg (x : ℂ) < 0 then Complex.arg (x : ℂ) + 2 * π else Complex.arg (x : ℂ)) ∈ Set.Icc (0 : ℝ) 0 := by
      simp [harg]
    generalize f.roots = s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.count_cons, Multiset.countP_cons]
      by_cases hax : a = (x : ℂ)
      · subst hax
        simp only [↓reduceIte, hpred]
        omega
      · rw [if_neg (Ne.symm hax)]
        split_ifs <;> omega
  have hM_log : Real.log (M f) ≤ Real.log 3 := by
    by_cases hMp : 0 < M f
    · exact Real.log_le_log hMp hM3.le
    · have hM0 : M f = 0 := le_antisymm (not_lt.mp hMp) (by
        unfold M
        exact div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.sqrt_nonneg _))
      rw [hM0, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
  have hsqrt_le : Real.sqrt ((f.support.card : ℝ) * Real.log (M f)) ≤
      Real.sqrt ((n : ℝ) * Real.log 3) := by
    rw [hsupp]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hM_log (Nat.cast_nonneg n))
  have hC_le_B : C ≤ B := le_trans (le_max_left C 0) (by linarith)
  have h1 : ((n - 1 : ℕ) : ℝ) ≤ B * Real.sqrt ((n : ℝ) * Real.log 3) :=
    calc ((n - 1 : ℕ) : ℝ) ≤ (rootArgCount f (Set.Icc 0 0) : ℝ) := by exact_mod_cast hcount
      _ ≤ C * Real.sqrt ((f.support.card : ℝ) * Real.log (M f)) := hbound
      _ ≤ B * Real.sqrt ((f.support.card : ℝ) * Real.log (M f)) :=
            mul_le_mul_of_nonneg_right hC_le_B (Real.sqrt_nonneg _)
      _ ≤ B * Real.sqrt ((n : ℝ) * Real.log 3) :=
            mul_le_mul_of_nonneg_left hsqrt_le hB_pos.le
  have hsq : (((n - 1 : ℕ) : ℝ)) ^ 2 ≤ B ^ 2 * ((n : ℝ) * Real.log 3) := by
    have hnn : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (((n - 1 : ℕ) : ℝ)) ^ 2 ≤ (B * Real.sqrt ((n : ℝ) * Real.log 3)) ^ 2 :=
      pow_le_pow_left₀ hnn h1 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num)))] at h2
    exact h2
  have hceil : B ^ 2 * Real.log 3 ≤ (⌈B ^ 2 * Real.log 3⌉₊ : ℝ) := Nat.le_ceil _
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hn_ge : B ^ 2 * Real.log 3 + 4 ≤ (n : ℝ) := by
    have : (n : ℝ) = (⌈B ^ 2 * Real.log 3⌉₊ : ℝ) + 4 := by exact_mod_cast rfl
    linarith
  rw [hn_cast] at hsq
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
  nlinarith

end Erdos990

#print axioms Erdos990.erdos_990.variants.counterexample
#print axioms Erdos990.erdos_990
