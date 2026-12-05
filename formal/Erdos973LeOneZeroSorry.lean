/-
Formal proof of `Erdos973.erdos_973.variants.le_one` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/973.lean`,
blob SHA `27f859302f86ea60934b695dde10a51c10c9e373`).

What this file proves:
  `Erdos973.erdos_973.variants.le_one`: There exists `C > 1` (explicitly `C = 251 / 250`)
  such that for every `n ≥ 2`, there exists `z : ℕ → ℂ` with `z 1 = 1`, `‖z i‖ ≤ 1` for
  all `i ∈ Icc 1 n`, and `‖∑ i ∈ Icc 1 n, z i ^ k‖ < C ^ (-(n : ℝ))` for all `k ∈ Icc 2 (n + 1)`.
  Universal proof over all `n ≥ 2` via Erdős's truncated exponential polynomial construction
  (`E_m(w) = ∑_{j=0}^m w^j / j!`, reciprocal polynomial `P_m`, Vieta's formulas + Newton's
  identities for `s_2 = ... = s_m = 0`, `s_{m+1} = w₁^{m+1}/m!`, `s_{m+2} = -w₁^{m+2}/m!`,
  IVT + FTC integral lower bound for all odd `m ≥ 21`, odd `m ∈ {5,7,9,11,13,15,17,19}` via
  IVT, and exact Gaussian integer witnesses for `n ∈ {2,3,4,6,8,10,12}`).

What this file does NOT prove:
  It does not prove `erdos_973.variants.m2_bounds` or `erdos_973.variants.tang`.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

open Finset Polynomial

namespace Erdos973

section Helpers

/-- Real truncated exponential polynomial `E_m(x) = ∑_{j=0}^m x^j / j!`. -/
noncomputable def expPolyReal (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (m + 1), x ^ j / (j.factorial : ℝ)

/-- Complex truncated exponential polynomial `E_m(X) = ∑_{j=0}^m (1/j!) X^j`. -/
noncomputable def expPolyComplex (m : ℕ) : ℂ[X] :=
  ∑ j ∈ range (m + 1), C (1 / (j.factorial : ℂ)) * X ^ j

/-- Reciprocal polynomial `P_m(w₁; X) = ∑_{j=0}^m (w₁^j / j!) X^{m - j}`. -/
noncomputable def recipPoly (m : ℕ) (w₁ : ℂ) : ℂ[X] :=
  ∑ j ∈ range (m + 1), C (w₁ ^ j / (j.factorial : ℂ)) * X ^ (m - j)

lemma expPolyReal_zero (m : ℕ) : expPolyReal m 0 = 1 := by
  rw [expPolyReal, Finset.sum_range_succ']
  simp

lemma expPolyReal_continuous (m : ℕ) : Continuous (expPolyReal m) := by
  unfold expPolyReal
  fun_prop

lemma eval_expPolyComplex (m : ℕ) (w : ℂ) :
    (expPolyComplex m).eval w = ∑ j ∈ range (m + 1), w ^ j / (j.factorial : ℂ) := by
  rw [expPolyComplex, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  ring

lemma eval_recipPoly (m : ℕ) (w₁ z : ℂ) :
    (recipPoly m w₁).eval z = ∑ j ∈ range (m + 1), (w₁ ^ j / (j.factorial : ℂ)) * z ^ (m - j) := by
  rw [recipPoly, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]

lemma expPolyComplex_eval_ofReal (m : ℕ) (x : ℝ) :
    (expPolyComplex m).eval (x : ℂ) = ((expPolyReal m x : ℝ) : ℂ) := by
  rw [eval_expPolyComplex, expPolyReal]
  push_cast
  rfl

lemma expPolyComplex_eval_zero (m : ℕ) : (expPolyComplex m).eval 0 = 1 := by
  simpa [expPolyReal_zero] using expPolyComplex_eval_ofReal m 0

lemma expPolyComplex_ne_zero (m : ℕ) : expPolyComplex m ≠ 0 := by
  intro h
  have h0 := expPolyComplex_eval_zero m
  rw [h, eval_zero] at h0
  exact zero_ne_one h0

lemma recipPoly_coeff (m : ℕ) (w₁ : ℂ) {k : ℕ} (hk : k ≤ m) :
    (recipPoly m w₁).coeff k = w₁ ^ (m - k) / ((m - k).factorial : ℂ) := by
  rw [recipPoly, ← lcoeff_apply, map_sum]
  simp_rw [lcoeff_apply, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single (m - k)]
  · have hsub : m - (m - k) = k := Nat.sub_sub_self hk
    simp [hsub]
  · intro j hj hne
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne' : k ≠ m - j := by omega
    simp [hne']
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (by omega))

lemma recipPoly_coeff_gt (m : ℕ) (w₁ : ℂ) {k : ℕ} (hk : m < k) :
    (recipPoly m w₁).coeff k = 0 := by
  rw [recipPoly, ← lcoeff_apply, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [lcoeff_apply, coeff_C_mul, coeff_X_pow]
  have hne : k ≠ m - j := by omega
  simp [hne]

lemma recipPoly_natDegree (m : ℕ) (w₁ : ℂ) : (recipPoly m w₁).natDegree = m := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact recipPoly_coeff_gt m w₁ hk
  · rw [recipPoly_coeff m w₁ le_rfl]
    simp

lemma recipPoly_monic (m : ℕ) (w₁ : ℂ) : (recipPoly m w₁).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, recipPoly_natDegree, recipPoly_coeff m w₁ le_rfl]
  simp

lemma recipPoly_eval_one (m : ℕ) (w₁ : ℂ) :
    (recipPoly m w₁).eval 1 = (expPolyComplex m).eval w₁ := by
  rw [eval_recipPoly, eval_expPolyComplex]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

lemma recipPoly_eval_zero (m : ℕ) (w₁ : ℂ) :
    (recipPoly m w₁).eval 0 = w₁ ^ m / (m.factorial : ℂ) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, recipPoly_coeff m w₁ (Nat.zero_le m), Nat.sub_zero]

lemma recipPoly_eval_eq_pow_mul_expPolyComplex (m : ℕ) (w₁ z : ℂ) (hz : z ≠ 0) :
    (recipPoly m w₁).eval z = z ^ m * (expPolyComplex m).eval (w₁ / z) := by
  rw [eval_recipPoly, eval_expPolyComplex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [div_pow]
  have hpow : z ^ m = z ^ (m - j) * z ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  have hzj : z ^ j ≠ 0 := pow_ne_zero j hz
  rw [hpow]
  field_simp [hzj]

/-- If `E_m(-R) ≤ 0` for `R > 0`, then `E_m` has a minimum-modulus root `w₁ ≠ 0` with `‖w₁‖ ≤ R`. -/
lemma exists_min_root_of_expPoly_nonpos {m : ℕ} {R : ℝ} (hR : 0 < R)
    (hneg : expPolyReal m (-R) ≤ 0) :
    ∃ w₁ : ℂ, (expPolyComplex m).eval w₁ = 0 ∧ w₁ ≠ 0 ∧ ‖w₁‖ ≤ R ∧
      ∀ w : ℂ, (expPolyComplex m).eval w = 0 → ‖w₁‖ ≤ ‖w‖ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (expPolyReal m (-R)) (expPolyReal m 0) := by
    rw [expPolyReal_zero]
    exact ⟨hneg, by norm_num⟩
  have hcont : ContinuousOn (expPolyReal m) (Set.Icc (-R) 0) :=
    (expPolyReal_continuous m).continuousOn
  obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc (by linarith) hcont h0
  have hx_root : (expPolyComplex m).eval (x : ℂ) = 0 := by
    rw [expPolyComplex_eval_ofReal, hx0, Complex.ofReal_zero]
  have hx_mem : (x : ℂ) ∈ (expPolyComplex m).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (expPolyComplex_ne_zero m), IsRoot.def]
    exact hx_root
  obtain ⟨w₁, hw₁_mem, hw₁_min⟩ :=
    Finset.exists_min_image (expPolyComplex m).roots.toFinset (fun w : ℂ => ‖w‖) ⟨(x : ℂ), hx_mem⟩
  have hw₁_root : (expPolyComplex m).eval w₁ = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (expPolyComplex_ne_zero m), IsRoot.def] at hw₁_mem
    exact hw₁_mem
  have hw₁_ne : w₁ ≠ 0 := by
    intro h
    rw [h, expPolyComplex_eval_zero] at hw₁_root
    exact one_ne_zero hw₁_root
  have hw₁_le_R : ‖w₁‖ ≤ R := by
    have h1 : ‖w₁‖ ≤ ‖(x : ℂ)‖ := hw₁_min (x : ℂ) hx_mem
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have habs : |x| ≤ R := abs_le.mpr ⟨hxIcc.1, by linarith [hxIcc.2]⟩
    exact h1.trans habs
  refine ⟨w₁, hw₁_root, hw₁_ne, hw₁_le_R, fun w hw => ?_⟩
  apply hw₁_min w
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (expPolyComplex_ne_zero m), IsRoot.def]
  exact hw

/-- Power sums of the `m` roots of `recipPoly m w₁`: `s_1 = -w₁`, `s_k = 0` for `2 ≤ k ≤ m`,
    `s_{m+1} = w₁^{m+1}/m!`, `s_{m+2} = -w₁^{m+2}/m!`. -/
lemma recipPoly_roots_power_sums (m : ℕ) (hm : 1 ≤ m) (w₁ : ℂ) (hw₁ : w₁ ≠ 0)
    (hw₁_root : (expPolyComplex m).eval w₁ = 0)
    (hw₁_min : ∀ w : ℂ, (expPolyComplex m).eval w = 0 → ‖w₁‖ ≤ ‖w‖) :
    ∃ z : Fin m → ℂ,
      z ⟨0, by omega⟩ = 1 ∧
      (∀ i, ‖z i‖ ≤ 1) ∧
      (∑ i : Fin m, z i = -w₁) ∧
      (∀ k, 2 ≤ k → k ≤ m → ∑ i : Fin m, z i ^ k = 0) ∧
      (∑ i : Fin m, z i ^ (m + 1) = w₁ ^ (m + 1) / (m.factorial : ℂ)) ∧
      (∑ i : Fin m, z i ^ (m + 2) = -(w₁ ^ (m + 2) / (m.factorial : ℂ))) := by
  set P := recipPoly m w₁
  have hP_monic : P.Monic := recipPoly_monic m w₁
  have hP_deg : P.natDegree = m := recipPoly_natDegree m w₁
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = m := by
    rw [← hP_deg]
    exact Polynomial.splits_iff_card_roots.mp hP_splits
  have h1_mem : (1 : ℂ) ∈ P.roots := by
    rw [Polynomial.mem_roots hP_ne, IsRoot.def, recipPoly_eval_one]
    exact hw₁_root
  let rest := P.roots.erase 1
  have hrest_card : rest.card = m - 1 := by
    rw [Multiset.card_erase_of_mem h1_mem, hcard]
    rfl
  let L : List ℂ := 1 :: rest.toList
  have hL_len : L.length = m := by
    simp only [L, List.length_cons, Multiset.length_toList, hrest_card]
    omega
  have hL_coe : (L : Multiset ℂ) = P.roots := by
    change (1 : ℂ) ::ₘ (rest.toList : Multiset ℂ) = P.roots
    rw [Multiset.coe_toList]
    exact Multiset.cons_erase h1_mem
  let z : Fin m → ℂ := fun i => L[i.1]'(by omega)
  have hz_map : (Finset.univ.val.map z) = P.roots := by
    rw [← hL_coe]
    have h1 : (Finset.univ.val.map z) = ((List.ofFn z) : Multiset ℂ) := by
      change Multiset.map z (List.finRange m : Multiset (Fin m)) = (List.ofFn z : Multiset ℂ)
      rw [Multiset.map_coe, List.ofFn_eq_map]
    rw [h1]
    congr 1
    apply List.ext_getElem
    · simp [hL_len]
    · intro i hi1 hi2
      simp [z]
  have hz0 : z ⟨0, by omega⟩ = 1 := by simp [z, L]
  have hz_root : ∀ i : Fin m, P.eval (z i) = 0 := by
    intro i
    have hmem : z i ∈ P.roots := by
      rw [← hz_map]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact (Polynomial.mem_roots hP_ne).mp hmem
  have hz_norm : ∀ i : Fin m, ‖z i‖ ≤ 1 := by
    intro i
    have hzi_ne : z i ≠ 0 := by
      intro h0
      have hev := hz_root i
      rw [h0, recipPoly_eval_zero] at hev
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hpow : w₁ ^ m ≠ 0 := pow_ne_zero m hw₁
      exact (div_ne_zero hpow hfac) hev
    have hev := hz_root i
    rw [recipPoly_eval_eq_pow_mul_expPolyComplex m w₁ (z i) hzi_ne] at hev
    have hE : (expPolyComplex m).eval (w₁ / z i) = 0 :=
      (mul_eq_zero.mp hev).resolve_left (pow_ne_zero m hzi_ne)
    have hmin := hw₁_min (w₁ / z i) hE
    rw [norm_div] at hmin
    have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁
    have hzi_pos : 0 < ‖z i‖ := norm_pos_iff.mpr hzi_ne
    rw [le_div_iff₀ hzi_pos] at hmin
    nlinarith
  have hesymm : ∀ j, j ≤ m → (-1 : ℂ) ^ j * (MvPolynomial.esymm (Fin m) ℂ j).eval z =
      w₁ ^ j / (j.factorial : ℂ) := by
    intro j hj
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hP_splits (k := m - j) (by omega)
    rw [hP_deg, hP_monic.leadingCoeff, one_mul, Nat.sub_sub_self hj,
        recipPoly_coeff m w₁ (by omega), Nat.sub_sub_self hj] at hvieta
    have hms : P.roots.esymm j = (MvPolynomial.esymm (Fin m) ℂ j).eval z := by
      rw [← hz_map, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
      rw [MvPolynomial.esymm_eq_sum_subtype, map_sum]
      have hsub : (∑ x : {t : Finset (Fin m) // t.card = j},
            (MvPolynomial.eval z) (∏ i ∈ (x : Finset (Fin m)), MvPolynomial.X i)) =
          ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, z i := by
        rw [← Finset.sum_attach (Finset.powersetCard j (Finset.univ : Finset (Fin m)))]
        refine Finset.sum_bij (fun x _ => ⟨x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun b _ => ⟨⟨b.1, (Finset.mem_powersetCard.mp b.2).2⟩, Finset.mem_univ _, rfl⟩)
          (fun x _ => by simp [map_prod, MvPolynomial.eval_X])
      rw [hsub, Finset.sum_eq_multiset_sum]
      congr 1
      have hval : ((Finset.univ : Finset (Fin m)).powersetCard j).val.map (fun t : Finset (Fin m) => t.val) =
          (Finset.univ : Finset (Fin m)).val.powersetCard j := by
        simp [Finset.powersetCard, Multiset.map_pmap, Multiset.pmap_eq_map]
      rw [← hval, Multiset.map_map]
      apply Multiset.map_congr rfl
      intro t _
      rfl
    rw [← hms, ← hvieta]
  have hpsum_eval : ∀ k, (MvPolynomial.psum (Fin m) ℂ k).eval z = ∑ i : Fin m, z i ^ k := by
    intro k
    simp [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X]
  have hs1 : ∑ i : Fin m, z i = -w₁ := by
    have h := congrArg (MvPolynomial.eval z)
      (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℂ 1 (by omega))
    simp only [hpsum_eval, pow_one, map_sub, map_mul, map_pow, map_neg, map_one, Nat.cast_one,
      mul_one] at h
    have hfilt : (HasAntidiagonal.antidiagonal 1).filter (fun a => a.1 ∈ Set.Ioo 0 1) = ∅ := by decide
    rw [hfilt, Finset.sum_empty, map_zero, sub_zero] at h
    have he1 := hesymm 1 hm
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at he1
    have : (MvPolynomial.esymm (Fin m) ℂ 1).eval z = -w₁ := by
      linear_combination -he1
    rw [h, this]
    ring
  have hs_zero : ∀ k, 2 ≤ k → k ≤ m → ∑ i : Fin m, z i ^ k = 0 := by
    intro k
    refine Nat.strong_induction_on k (fun k ih => by
      intro hk2 hkm
      have h := congrArg (MvPolynomial.eval z)
        (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℂ k (by omega))
      simp only [hpsum_eval, map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum] at h
      have hsum_eq : ∑ a ∈ (HasAntidiagonal.antidiagonal k).filter (fun a => a.1 ∈ Set.Ioo 0 k),
          (-1 : ℂ) ^ a.1 * (MvPolynomial.esymm (Fin m) ℂ a.1).eval z *
            (∑ i : Fin m, z i ^ a.2) =
          (-1 : ℂ) ^ (k - 1) * (MvPolynomial.esymm (Fin m) ℂ (k - 1)).eval z *
            (∑ i : Fin m, z i ^ 1) := by
        rw [Finset.sum_eq_single (k - 1, 1)]
        · intro a ha hne
          rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at ha
          have ha2_ge : 2 ≤ a.2 := by
            rcases a with ⟨a1, a2⟩
            simp only [ne_eq, Prod.mk.injEq] at hne
            omega
          have ha2_lt : a.2 < k := by omega
          rw [ih a.2 ha2_lt ha2_ge (by omega), mul_zero]
        · intro hnot
          exfalso
          apply hnot
          rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo]
          exact ⟨by omega, by omega, by omega⟩
      rw [h, hsum_eq]
      simp only [pow_one, hs1]
      have hek := hesymm k hkm
      have hek1 := hesymm (k - 1) (by omega)
      rw [hek1]
      have hneg : (-1 : ℂ) ^ (k + 1) * (k : ℂ) * (MvPolynomial.esymm (Fin m) ℂ k).eval z =
          -((k : ℂ) * ((-1 : ℂ) ^ k * (MvPolynomial.esymm (Fin m) ℂ k).eval z)) := by
        rw [pow_succ]; ring
      rw [hneg, hek]
      have hfac_eq : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.factorial_succ, Nat.cast_mul]
      have hpow_eq : w₁ ^ k = w₁ ^ (k - 1) * w₁ := by
        cases k with
        | zero => omega
        | succ k' => simp [pow_succ]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac1_ne : ((k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac_eq, hpow_eq]
      field_simp [hk_ne, hfac1_ne]
      ring)
  have hsm1 : ∑ i : Fin m, z i ^ (m + 1) = w₁ ^ (m + 1) / (m.factorial : ℂ) := by
    have h0 : ∑ i : Fin m, z i * P.eval (z i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hz_root i, mul_zero]
    have hexp : ∑ i : Fin m, z i * P.eval (z i) =
        ∑ j ∈ range (m + 1), (w₁ ^ j / (j.factorial : ℂ)) * (∑ i : Fin m, z i ^ (m + 1 - j)) := by
      simp_rw [P, eval_recipPoly, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine Finset.sum_congr rfl fun i _ => ?_
      have hexp' : m + 1 - j = (m - j) + 1 := by omega
      rw [hexp', pow_succ]
      ring
    rw [hexp] at h0
    have hsplit : ∑ j ∈ range (m + 1), (w₁ ^ j / (j.factorial : ℂ)) * (∑ i : Fin m, z i ^ (m + 1 - j)) =
        (∑ i : Fin m, z i ^ (m + 1)) + (w₁ ^ m / (m.factorial : ℂ)) * (∑ i : Fin m, z i) := by
      rw [Finset.sum_range_succ]
      have hsum_range : ∑ j ∈ range m, (w₁ ^ j / (j.factorial : ℂ)) * (∑ i : Fin m, z i ^ (m + 1 - j)) =
          ∑ i : Fin m, z i ^ (m + 1) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hne
          have hjl : j < m := Finset.mem_range.mp hj
          rw [hs_zero (m + 1 - j) (by omega) (by omega), mul_zero]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      rw [hsum_range]
      simp
    rw [hsplit, hs1] at h0
    have : ∑ i : Fin m, z i ^ (m + 1) = -(w₁ ^ m / (m.factorial : ℂ) * -w₁) :=
      eq_neg_of_add_eq_zero_left h0
    rw [this, pow_succ]
    ring
  have hsm2 : ∑ i : Fin m, z i ^ (m + 2) = -(w₁ ^ (m + 2) / (m.factorial : ℂ)) := by
    have h0 : ∑ i : Fin m, z i ^ 2 * P.eval (z i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hz_root i, mul_zero]
    have hexp : ∑ i : Fin m, z i ^ 2 * P.eval (z i) =
        ∑ j ∈ range (m + 1), (w₁ ^ j / (j.factorial : ℂ)) * (∑ i : Fin m, z i ^ (m + 2 - j)) := by
      simp_rw [P, eval_recipPoly, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine Finset.sum_congr rfl fun i _ => ?_
      have hexp' : m + 2 - j = (m - j) + 2 := by omega
      rw [hexp', pow_add]
      ring
    rw [hexp] at h0
    have hcollapse : ∑ j ∈ range (m + 1), (w₁ ^ j / (j.factorial : ℂ)) * (∑ i : Fin m, z i ^ (m + 2 - j)) =
        (∑ i : Fin m, z i ^ (m + 2)) + w₁ * (∑ i : Fin m, z i ^ (m + 1)) := by
      have h01 : ({0, 1} : Finset ℕ) ⊆ range (m + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_subset h01]
      · rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)]
        simp
      · intro j hj hnot
        rw [Finset.mem_range] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [hs_zero (m + 2 - j) (by omega) (by omega), mul_zero]
    rw [hcollapse, hsm1] at h0
    have : ∑ i : Fin m, z i ^ (m + 2) = -(w₁ * (w₁ ^ (m + 1) / (m.factorial : ℂ))) :=
      eq_neg_of_add_eq_zero_left h0
    rw [this, pow_succ]
    ring
  exact ⟨z, hz0, hz_norm, hs1, hs_zero, hsm1, hsm2⟩

/-- Reindexing `Fin m → ℂ` onto `Icc 1 m` via `i ↦ i - 1`. -/
lemma sum_Icc_eq_sum_fin (m : ℕ) (f : Fin m → ℂ) :
    (∑ i ∈ Icc 1 m, if h : 1 ≤ i ∧ i ≤ m then f ⟨i - 1, by omega⟩ else 0) = ∑ i : Fin m, f i := by
  symm
  refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
  · intro i _; rw [Finset.mem_Icc]; omega
  · intro i _ j _ h; exact Fin.ext (by omega)
  · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨⟨b - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
  · intro i _; simp

/-- From `E_m(-R) ≤ 0` and `R^{m+1}/m! < C^{-m}`, deduce the Erdős 973 bound for `n = m`. -/
lemma erdos973_of_root_odd {m : ℕ} {R C : ℝ} (hm : 2 ≤ m) (hR : 0 < R) (hC : 0 < C)
    (hneg : expPolyReal m (-R) ≤ 0) (hbd : R ^ (m + 1) / (m.factorial : ℝ) < C ^ (-(m : ℝ))) :
    ∃ z : ℕ → ℂ, z 1 = 1 ∧ (∀ i ∈ Icc 1 m, ‖z i‖ ≤ 1) ∧
      (∀ k ∈ Icc 2 (m + 1), ‖∑ i ∈ Icc 1 m, z i ^ k‖ < C ^ (-(m : ℝ))) := by
  obtain ⟨w₁, hw₁_root, hw₁_ne, hw₁_le, hw₁_min⟩ := exists_min_root_of_expPoly_nonpos hR hneg
  obtain ⟨z, hz0, hz_norm, _, hs_zero, hsm1, _⟩ :=
    recipPoly_roots_power_sums m (by omega) w₁ hw₁_ne hw₁_root hw₁_min
  refine ⟨fun i => if h : 1 ≤ i ∧ i ≤ m then z ⟨i - 1, by omega⟩ else 0, ?_, ?_, ?_⟩
  · simp only [le_refl, true_and, show 1 ≤ m by omega, dite_true]
    exact hz0
  · intro i hi
    rw [Finset.mem_Icc] at hi
    simp only [hi, and_self, dite_true]
    exact hz_norm _
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hsum : (∑ i ∈ Icc 1 m, (if h : 1 ≤ i ∧ i ≤ m then z ⟨i - 1, by omega⟩ else 0) ^ k) =
        ∑ i : Fin m, z i ^ k := by
      trans ∑ i ∈ Icc 1 m, if h : 1 ≤ i ∧ i ≤ m then z ⟨i - 1, by omega⟩ ^ k else 0
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        simp [hi]
      · exact sum_Icc_eq_sum_fin m (fun i => z i ^ k)
    rw [hsum]
    by_cases hkm : k ≤ m
    · rw [hs_zero k hk.1 hkm, norm_zero]
      exact Real.rpow_pos_of_pos hC _
    · have hkeq : k = m + 1 := by omega
      rw [hkeq, hsm1, norm_div, norm_pow, Complex.norm_natCast]
      have hpow_le : ‖w₁‖ ^ (m + 1) ≤ R ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg w₁) hw₁_le _
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hpow_le hfac_pos.le) hbd

/-- From `E_m(-R) ≤ 0` and `R^{m+2}/m! < C^{-(m+1)}` (with `R ≥ 1`), deduce the Erdős 973 bound
    for `n = m + 1` by appending `z (m + 1) = 0`. -/
lemma erdos973_of_root_even {m : ℕ} {R C : ℝ} (hm : 1 ≤ m) (hR : 1 ≤ R) (hC : 0 < C)
    (hneg : expPolyReal m (-R) ≤ 0)
    (hbd : R ^ (m + 2) / (m.factorial : ℝ) < C ^ (-((m + 1 : ℕ) : ℝ))) :
    ∃ z : ℕ → ℂ, z 1 = 1 ∧ (∀ i ∈ Icc 1 (m + 1), ‖z i‖ ≤ 1) ∧
      (∀ k ∈ Icc 2 (m + 2), ‖∑ i ∈ Icc 1 (m + 1), z i ^ k‖ < C ^ (-((m + 1 : ℕ) : ℝ))) := by
  obtain ⟨w₁, hw₁_root, hw₁_ne, hw₁_le, hw₁_min⟩ :=
    exists_min_root_of_expPoly_nonpos (by linarith) hneg
  obtain ⟨z, hz0, hz_norm, _, hs_zero, hsm1, hsm2⟩ :=
    recipPoly_roots_power_sums m hm w₁ hw₁_ne hw₁_root hw₁_min
  refine ⟨fun i => if h : 1 ≤ i ∧ i ≤ m then z ⟨i - 1, by omega⟩ else 0, ?_, ?_, ?_⟩
  · simp only [le_refl, true_and, hm, dite_true]
    exact hz0
  · intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases him : i ≤ m
    · simp only [hi.1, him, and_self, dite_true]
      exact hz_norm _
    · simp only [him, and_false, dite_false, norm_zero]
      norm_num
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hsum : (∑ i ∈ Icc 1 (m + 1), (if h : 1 ≤ i ∧ i ≤ m then z ⟨i - 1, by omega⟩ else 0) ^ k) =
        ∑ i : Fin m, z i ^ k := by
      have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp [Finset.mem_Icc])]
      have hlast : (if h : 1 ≤ m + 1 ∧ m + 1 ≤ m then z ⟨m + 1 - 1, by omega⟩ else 0) ^ k = 0 := by
        simp [zero_pow (by omega : k ≠ 0)]
      rw [hlast, zero_add]
      trans ∑ i ∈ Icc 1 m, if h : 1 ≤ i ∧ i ≤ m then z ⟨i - 1, by omega⟩ ^ k else 0
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        simp [hi]
      · exact sum_Icc_eq_sum_fin m (fun i => z i ^ k)
    rw [hsum]
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    by_cases hkm : k ≤ m
    · rw [hs_zero k hk.1 hkm, norm_zero]
      exact Real.rpow_pos_of_pos hC _
    · by_cases hkm1 : k = m + 1
      · rw [hkm1, hsm1, norm_div, norm_pow, Complex.norm_natCast]
        have hpow_le : ‖w₁‖ ^ (m + 1) ≤ R ^ (m + 2) := by
          calc ‖w₁‖ ^ (m + 1) ≤ R ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg w₁) hw₁_le _
            _ ≤ R ^ (m + 2) := pow_le_pow_right₀ hR (by omega)
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right hpow_le hfac_pos.le) hbd
      · have hkm2 : k = m + 2 := by omega
        rw [hkm2, hsm2, norm_neg, norm_div, norm_pow, Complex.norm_natCast]
        have hpow_le : ‖w₁‖ ^ (m + 2) ≤ R ^ (m + 2) := pow_le_pow_left₀ (norm_nonneg w₁) hw₁_le _
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right hpow_le hfac_pos.le) hbd

/-! ### Analytic bounds for all odd `m ≥ 21` with `R = m / 3` and `C = 251 / 250` -/

/-- Derivative of `x ↦ exp x * E_m(-x)` for odd `m` is `-exp x * x^m / m!`. -/
lemma hasDerivAt_exp_mul_expPolyReal_neg {m : ℕ} (hodd : Odd m) (x : ℝ) :
    HasDerivAt (fun t => Real.exp t * expPolyReal m (-t))
      (-(Real.exp x * x ^ m / (m.factorial : ℝ))) x := by
  have hsum : HasDerivAt (fun t => expPolyReal m (-t))
      (∑ j ∈ range (m + 1), if j = 0 then 0 else -((-x) ^ (j - 1) / ((j - 1).factorial : ℝ))) x := by
    unfold expPolyReal
    refine HasDerivAt.fun_sum (u := range (m + 1))
      (A := fun j t => (-t) ^ j / (j.factorial : ℝ)) fun j _ => ?_
    by_cases hj : j = 0
    · subst hj
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const x (1 : ℝ)
    · simp only [hj, ↓reduceIte]
      have h1 : HasDerivAt (fun t : ℝ => (-t) ^ j) ((j : ℝ) * (-x) ^ (j - 1) * (-1)) x := by
        simpa using (hasDerivAt_neg x).fun_pow j
      have h2 := h1.div_const (j.factorial : ℝ)
      refine h2.congr_deriv (Eq.symm ?_)
      have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        cases j with
        | zero => omega
        | succ j' => simp [Nat.factorial_succ, Nat.cast_mul]
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
      have hfac1_ne : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hfac]
      field_simp [hj_ne, hfac1_ne]
  have hderiv_val :
      (∑ j ∈ range (m + 1), if j = 0 then 0 else -((-x) ^ (j - 1) / ((j - 1).factorial : ℝ))) =
      -(∑ j ∈ range m, (-x) ^ j / (j.factorial : ℝ)) := by
    rw [Finset.sum_range_succ']
    simp [Finset.sum_neg_distrib]
  rw [hderiv_val] at hsum
  have hmul := (Real.hasDerivAt_exp x).mul hsum
  refine hmul.congr_deriv (Eq.symm ?_)
  have hdiff : expPolyReal m (-x) - ∑ j ∈ range m, (-x) ^ j / (j.factorial : ℝ) =
      (-x) ^ m / (m.factorial : ℝ) := by
    rw [expPolyReal, Finset.sum_range_succ]
    ring
  have hneg_pow : (-x) ^ m = -(x ^ m) := hodd.neg_pow x
  calc -(Real.exp x * x ^ m / (m.factorial : ℝ))
      = Real.exp x * ((-x) ^ m / (m.factorial : ℝ)) := by rw [hneg_pow]; ring
    _ = Real.exp x * (expPolyReal m (-x) - ∑ j ∈ range m, (-x) ^ j / (j.factorial : ℝ)) := by
        rw [hdiff]
    _ = Real.exp x * expPolyReal m (-x) + Real.exp x * -(∑ j ∈ range m, (-x) ^ j / (j.factorial : ℝ)) := by
        ring

private lemma exp_natCast_mul_compat (x : ℝ) (n : ℕ) :
    Real.exp ((n : ℝ) * x) = Real.exp x ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Real.exp_add, ih, pow_succ]

/-- Elementary inequality: `exp 1 ≤ ((m + 1 : ℝ) / m) ^ (m + 1)` for `m ≥ 1`. -/
lemma exp_one_le_pow_succ {m : ℕ} (hm : 1 ≤ m) :
    Real.exp 1 ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1 : 1 - 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((m + 1 : ℕ) : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / ((m + 1 : ℕ) : ℝ)))]
  have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (Real.exp (1 / ((m + 1 : ℕ) : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]
    convert h1 using 1
    push_cast
    field_simp [hm1_pos.ne']
    ring
  have h3 : Real.exp (1 / ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
    have hpos : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hm_pos hm1_pos
    have := inv_anti₀ hpos h2
    rwa [inv_inv, inv_div] at this
  have h4 := pow_le_pow_left₀ (Real.exp_pos _).le h3 (m + 1)
  rw [← exp_natCast_mul_compat, mul_one_div_cancel hm1_pos.ne'] at h4
  exact h4

/-- Elementary inequality: `((m + 1 : ℝ) / m) ^ m ≤ exp 1` for `m ≥ 1`. -/
lemma pow_le_exp_one {m : ℕ} (hm : 1 ≤ m) :
    (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ m ≤ Real.exp 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
    have := Real.add_one_le_exp (1 / (m : ℝ))
    convert this using 1
    push_cast
    field_simp [hm_pos.ne']
    ring
  have h2 := pow_le_pow_left₀ (by positivity) h1 m
  rw [← exp_natCast_mul_compat, mul_one_div_cancel hm_pos.ne'] at h2
  exact h2

/-- Induction: `2 * (m + 1)! < exp (m/3 - 1/2) * (m/3)^(m+1)` for all `m ≥ 21`. -/
lemma exp_int_lb_induction : ∀ m : ℕ, 21 ≤ m →
    2 * ((m + 1).factorial : ℝ) < Real.exp ((m : ℝ) / 3 - 1 / 2) * ((m : ℝ) / 3) ^ (m + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have he : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he13 : (2.71828 : ℝ) ^ 13 < Real.exp 13 := by
      rw [show (13 : ℝ) = (13 : ℕ) * (1 : ℝ) by norm_num, exp_natCast_mul_compat]
      exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have hesq : (Real.exp ((21 : ℝ) / 3 - 1 / 2)) ^ 2 = Real.exp 13 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have h650 : (650 : ℝ) < Real.exp ((21 : ℝ) / 3 - 1 / 2) := by
      have hsq : (650 : ℝ) ^ 2 < (Real.exp ((21 : ℝ) / 3 - 1 / 2)) ^ 2 := by
        rw [hesq]
        calc (650 : ℝ) ^ 2 < (2.71828 : ℝ) ^ 13 := by norm_num
          _ < Real.exp 13 := he13
      nlinarith [Real.exp_pos ((21 : ℝ) / 3 - 1 / 2)]
    have hfac22 : ((21 + 1).factorial : ℝ) = 1124000727777607680000 := by norm_num [Nat.factorial]
    rw [hfac22]
    push_cast
    have hpow : ((21 : ℝ) / 3) ^ (21 + 1) = 7 ^ 22 := by norm_num
    rw [hpow]
    nlinarith [show (2 : ℝ) * 1124000727777607680000 < 650 * (7 : ℝ) ^ 22 by norm_num]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have he1 : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he13 : (1.39 : ℝ) < Real.exp (1 / 3) := by
      have hcube : (1.39 : ℝ) ^ 3 < (Real.exp (1 / 3)) ^ 3 := by
        rw [← exp_natCast_mul_compat]
        norm_num
        linarith
      nlinarith [Real.exp_pos (1 / 3), sq_nonneg (Real.exp (1 / 3))]
    have hpow_ratio : (((k + 1 : ℕ) : ℝ) / 3) ^ (k + 2) =
        (((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1)) * ((k : ℝ) / 3) ^ (k + 1) := by
      have hmul_eq : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) / 3) = ((k + 1 : ℕ) : ℝ) / 3 := by
        field_simp [hk_pos.ne']
      calc (((k + 1 : ℕ) : ℝ) / 3) ^ (k + 2)
          = (((k + 1 : ℕ) : ℝ) / 3) * (((k + 1 : ℕ) : ℝ) / 3) ^ (k + 1) := by rw [pow_succ']
        _ = (((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) / 3)) ^ (k + 1) := by
            rw [hmul_eq]
        _ = (((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1)) * ((k : ℝ) / 3) ^ (k + 1) := by
            rw [mul_pow]; ring
    have hexp_split : Real.exp (((k + 1 : ℕ) : ℝ) / 3 - 1 / 2) =
        Real.exp (1 / 3) * Real.exp ((k : ℝ) / 3 - 1 / 2) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hgrowth : (k + 2 : ℝ) ≤ Real.exp (1 / 3) * (((k + 1 : ℕ) : ℝ) / 3) *
        ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1)) := by
      have h1 : Real.exp 1 ≤ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) := exp_one_le_pow_succ (by omega)
      have h2 : (3.7 : ℝ) < Real.exp (1 / 3) * Real.exp 1 := by nlinarith
      have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 3 := by positivity
      have h3 : (3.7 : ℝ) * (((k + 1 : ℕ) : ℝ) / 3) ≤
          (Real.exp (1 / 3) * Real.exp 1) * (((k + 1 : ℕ) : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right h2.le hpos
      have h4 : (Real.exp (1 / 3) * Real.exp 1) * (((k + 1 : ℕ) : ℝ) / 3) ≤
          (Real.exp (1 / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1))) * (((k + 1 : ℕ) : ℝ) / 3) := by
        apply mul_le_mul_of_nonneg_right _ hpos
        exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      have hk_r : (21 : ℝ) ≤ k := by exact_mod_cast hk
      have hlin : (k + 2 : ℝ) ≤ (3.7 : ℝ) * (((k + 1 : ℕ) : ℝ) / 3) := by
        push_cast; linarith
      calc (k + 2 : ℝ) ≤ (3.7 : ℝ) * (((k + 1 : ℕ) : ℝ) / 3) := hlin
        _ ≤ (Real.exp (1 / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1))) * (((k + 1 : ℕ) : ℝ) / 3) :=
            h3.trans h4
        _ = Real.exp (1 / 3) * (((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1)) := by ring
    rw [hexp_split, hpow_ratio]
    have hfac_eq : (((k + 1 + 1).factorial : ℕ) : ℝ) = (k + 2 : ℝ) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    rw [hfac_eq]
    have hprod_pos : 0 < Real.exp ((k : ℝ) / 3 - 1 / 2) * ((k : ℝ) / 3) ^ (k + 1) := by positivity
    calc 2 * ((k + 2 : ℝ) * ((k + 1).factorial : ℝ))
        = (k + 2 : ℝ) * (2 * ((k + 1).factorial : ℝ)) := by ring
      _ < (k + 2 : ℝ) * (Real.exp ((k : ℝ) / 3 - 1 / 2) * ((k : ℝ) / 3) ^ (k + 1)) :=
          mul_lt_mul_of_pos_left ih (by positivity)
      _ ≤ (Real.exp (1 / 3) * (((k + 1 : ℕ) : ℝ) / 3) *
            ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1))) *
            (Real.exp ((k : ℝ) / 3 - 1 / 2) * ((k : ℝ) / 3) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hgrowth hprod_pos.le
      _ = Real.exp (1 / 3) * Real.exp ((k : ℝ) / 3 - 1 / 2) *
            ((((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1)) *
              ((k : ℝ) / 3) ^ (k + 1)) := by ring

/-- For every odd `m ≥ 21`, `E_m(-m / 3) < 0`. -/
lemma expPolyReal_neg_lt_zero_of_odd_ge_21 {m : ℕ} (hm : 21 ≤ m) (hodd : Odd m) :
    expPolyReal m (-((m : ℝ) / 3)) < 0 := by
  set R : ℝ := (m : ℝ) / 3
  have hR_ge : (7 : ℝ) ≤ R := by
    have : (21 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [R]; linarith
  have hftc : (∫ x in (0 : ℝ)..R, -(Real.exp x * x ^ m / (m.factorial : ℝ))) =
      Real.exp R * expPolyReal m (-R) - Real.exp 0 * expPolyReal m (-0) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.exp t * expPolyReal m (-t))
      (f' := fun x => -(Real.exp x * x ^ m / (m.factorial : ℝ)))
      (fun x _ => hasDerivAt_exp_mul_expPolyReal_neg hodd x)
      (Continuous.intervalIntegrable (by fun_prop) 0 R)
  rw [Real.exp_zero, neg_zero, expPolyReal_zero, mul_one, intervalIntegral.integral_neg] at hftc
  have hcont_f : Continuous (fun x : ℝ => Real.exp x * x ^ m / (m.factorial : ℝ)) := by fun_prop
  have hsplit : (∫ x in (0 : ℝ)..R, Real.exp x * x ^ m / (m.factorial : ℝ)) =
      (∫ x in (0 : ℝ)..(R - 1 / 2), Real.exp x * x ^ m / (m.factorial : ℝ)) +
      (∫ x in (R - 1 / 2)..R, Real.exp x * x ^ m / (m.factorial : ℝ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_f.intervalIntegrable 0 (R - 1 / 2))
      (hcont_f.intervalIntegrable (R - 1 / 2) R)).symm
  have hpart1 : 0 ≤ ∫ x in (0 : ℝ)..(R - 1 / 2), Real.exp x * x ^ m / (m.factorial : ℝ) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    positivity
  have hpart2 : (∫ x in (R - 1 / 2)..R, Real.exp (R - 1 / 2) * x ^ m / (m.factorial : ℝ)) ≤
      (∫ x in (R - 1 / 2)..R, Real.exp x * x ^ m / (m.factorial : ℝ)) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((Continuous.intervalIntegrable (by fun_prop) _ _))
      (hcont_f.intervalIntegrable _ _)
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hexp_le : Real.exp (R - 1 / 2) ≤ Real.exp x := Real.exp_le_exp.mpr hx.1
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le (pow_nonneg hx0 m)) hfac_pos.le
  have hpow_int : (∫ x in (R - 1 / 2)..R, Real.exp (R - 1 / 2) * x ^ m / (m.factorial : ℝ)) =
      Real.exp (R - 1 / 2) * (R ^ (m + 1) - (R - 1 / 2) ^ (m + 1)) / ((m + 1).factorial : ℝ) := by
    have hpull : (fun x : ℝ => Real.exp (R - 1 / 2) * x ^ m / (m.factorial : ℝ)) =
        (fun x : ℝ => (Real.exp (R - 1 / 2) / (m.factorial : ℝ)) * x ^ m) := by
      ext x; ring
    rw [hpull, intervalIntegral.integral_const_mul, integral_pow]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h2 ⊢
    field_simp [h1, h2]
  have hbern : (R - 1 / 2) ^ (m + 1) ≤ (1 / 2) * R ^ (m + 1) := by
    have hRhalf_pos : 0 < R - 1 / 2 := by linarith
    have hratio : R / (R - 1 / 2) = 1 + (1 / 2) / (R - 1 / 2) := by
      rw [div_eq_iff hRhalf_pos.ne', add_mul, one_mul, div_mul_cancel₀ _ hRhalf_pos.ne']
      ring
    have hge_neg2 : (-2 : ℝ) ≤ (1 / 2) / (R - 1 / 2) := by
      have : (0 : ℝ) ≤ (1 / 2) / (R - 1 / 2) := by positivity
      linarith
    have hb := one_add_mul_le_pow hge_neg2 (m + 1)
    rw [← hratio, div_pow] at hb
    have hge2 : (2 : ℝ) ≤ 1 + ((m + 1 : ℕ) : ℝ) * ((1 / 2) / (R - 1 / 2)) := by
      have hm_r : (m : ℝ) = 3 * R := by dsimp [R]; ring
      have hstep : 1 ≤ ((m + 1 : ℕ) : ℝ) * ((1 / 2) / (R - 1 / 2)) := by
        rw [mul_div_assoc', one_le_div hRhalf_pos]
        push_cast
        linarith
      linarith
    have hge2' : (2 : ℝ) ≤ R ^ (m + 1) / (R - 1 / 2) ^ (m + 1) := hge2.trans hb
    rw [le_div_iff₀ (pow_pos hRhalf_pos _)] at hge2'
    linarith
  have hint_gt1 : 1 < ∫ x in (0 : ℝ)..R, Real.exp x * x ^ m / (m.factorial : ℝ) := by
    have hlb := exp_int_lb_induction m hm
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hstep1 : 1 < Real.exp (R - 1 / 2) * ((1 / 2) * R ^ (m + 1)) / ((m + 1).factorial : ℝ) := by
      rw [one_lt_div hfac_pos]
      linarith
    have hstep2 : Real.exp (R - 1 / 2) * ((1 / 2) * R ^ (m + 1)) / ((m + 1).factorial : ℝ) ≤
        Real.exp (R - 1 / 2) * (R ^ (m + 1) - (R - 1 / 2) ^ (m + 1)) / ((m + 1).factorial : ℝ) := by
      apply div_le_div_of_nonneg_right _ hfac_pos.le
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith
    linarith
  have hgR_neg : Real.exp R * expPolyReal m (-R) < 0 := by linarith
  exact (mul_neg_iff.mp hgR_neg).resolve_right (by intro h; linarith [Real.exp_pos R, h.1]) |>.2

/-- Induction: `(m/3)^(m+2) * (251/250)^(m+1) < m!` for all `m ≥ 21`. -/
lemma power_bound_ge_21 : ∀ m : ℕ, 21 ≤ m →
    ((m : ℝ) / 3) ^ (m + 2) * ((251 : ℝ) / 250) ^ (m + 1) < (m.factorial : ℝ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have hfac21 : ((21).factorial : ℝ) = 51090942171709440000 := by norm_num [Nat.factorial]
    rw [hfac21]
    norm_num
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_ge : (21 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow_ratio : (((k + 1 : ℕ) : ℝ) / 3) ^ (k + 3) =
        (((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 2)) *
          ((k : ℝ) / 3) ^ (k + 2) := by
      have hmul_eq : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) / 3) = ((k + 1 : ℕ) : ℝ) / 3 := by
        field_simp [hk_pos.ne']
      calc (((k + 1 : ℕ) : ℝ) / 3) ^ (k + 3)
          = (((k + 1 : ℕ) : ℝ) / 3) * (((k + 1 : ℕ) : ℝ) / 3) ^ (k + 2) := by rw [pow_succ']
        _ = (((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) / 3)) ^ (k + 2) := by
            rw [hmul_eq]
        _ = (((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 2)) *
              ((k : ℝ) / 3) ^ (k + 2) := by rw [mul_pow]; ring
    have hratio_le : ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 2)) ≤ (22 / 21 : ℝ) ^ 2 * Real.exp 1 := by
      rw [pow_add]
      have h1 : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ Real.exp 1 := pow_le_exp_one (by omega)
      have h2 : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 22 / 21 := by
        rw [div_le_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 21)]
        push_cast
        linarith
      have h2sq : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 ≤ (22 / 21 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      have := mul_le_mul h1 h2sq (by positivity) (Real.exp_pos 1).le
      linarith
    have he_lt : Real.exp 1 < 2.71829 := by linarith [Real.exp_one_lt_d9]
    have hfactor : (((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 2)) *
        ((251 : ℝ) / 250) ≤ ((k + 1 : ℕ) : ℝ) := by
      have hconst : (1 / 3 : ℝ) * ((22 / 21 : ℝ) ^ 2 * 2.71829) * ((251 : ℝ) / 250) ≤ 1 := by
        norm_num
      have hlt : ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 2)) ≤ (22 / 21 : ℝ) ^ 2 * 2.71829 := by
        nlinarith
      have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    rw [hpow_ratio, pow_succ ((251 : ℝ) / 250) (k + 1)]
    have hfac_eq : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac_eq]
    calc (((k + 1 : ℕ) : ℝ) / 3 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 2) * ((k : ℝ) / 3) ^ (k + 2)) *
            (((251 : ℝ) / 250) ^ (k + 1) * ((251 : ℝ) / 250))
        = ((((k + 1 : ℕ) : ℝ) / 3) * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 2)) * ((251 : ℝ) / 250)) *
            (((k : ℝ) / 3) ^ (k + 2) * ((251 : ℝ) / 250) ^ (k + 1)) := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * (((k : ℝ) / 3) ^ (k + 2) * ((251 : ℝ) / 250) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ < ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) :=
          mul_lt_mul_of_pos_left ih (by positivity)

/-! ### Exact integer-scaled Gaussian witnesses for `n ∈ {2, 3, 4, 6, 8, 10, 12}` -/

def zMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def zPow (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => zMul (zPow x k) x

def zAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)

def zSumList : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | x :: xs => zAdd x (zSumList xs)

def zNormSq (x : ℤ × ℤ) : ℤ := x.1 ^ 2 + x.2 ^ 2

def zToComplex (x : ℤ × ℤ) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * Complex.I

lemma zToComplex_zMul (x y : ℤ × ℤ) : zToComplex (zMul x y) = zToComplex x * zToComplex y := by
  simp only [zToComplex, zMul]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

lemma zToComplex_zPow (x : ℤ × ℤ) (k : ℕ) : zToComplex (zPow x k) = (zToComplex x) ^ k := by
  induction k with
  | zero => simp [zPow, zToComplex]
  | succ k ih => rw [zPow, zToComplex_zMul, ih, pow_succ]

lemma zToComplex_zAdd (x y : ℤ × ℤ) : zToComplex (zAdd x y) = zToComplex x + zToComplex y := by
  simp only [zToComplex, zAdd]
  push_cast
  ring

lemma zToComplex_zSumList (L : List (ℤ × ℤ)) :
    zToComplex (zSumList L) = (L.map zToComplex).sum := by
  induction L with
  | nil => simp [zSumList, zToComplex]
  | cons x xs ih => rw [zSumList, zToComplex_zAdd, ih, List.map_cons, List.sum_cons]

lemma norm_sq_zToComplex (x : ℤ × ℤ) : ‖zToComplex x‖ ^ 2 = (zNormSq x : ℝ) := by
  have hre : (zToComplex x).re = (x.1 : ℝ) := by simp [zToComplex]
  have him : (zToComplex x).im = (x.2 : ℝ) := by simp [zToComplex]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him, zNormSq]
  push_cast
  ring

/-- Pure integer decidable checker for `D`-scaled Gaussian witnesses against `C = 251 / 250`. -/
def checkIntWitness (n D : ℕ) (L : List (ℤ × ℤ)) : Bool :=
  (0 < D) &&
  (L.length == n) &&
  (L.head? == some ((D : ℤ), 0)) &&
  (L.all fun x => decide (zNormSq x ≤ (D : ℤ) ^ 2)) &&
  ((List.range n).all fun j =>
    let k := j + 2
    let s := zSumList (L.map fun x => zPow x k)
    decide (zNormSq s * 251 ^ (2 * n) < (D : ℤ) ^ (2 * k) * 250 ^ (2 * n)))

lemma erdos973_of_checkIntWitness {n D : ℕ} {L : List (ℤ × ℤ)} (hn : 2 ≤ n)
    (hcheck : checkIntWitness n D L = true) :
    ∃ z : ℕ → ℂ, z 1 = 1 ∧ (∀ i ∈ Icc 1 n, ‖z i‖ ≤ 1) ∧
      (∀ k ∈ Icc 2 (n + 1), ‖∑ i ∈ Icc 1 n, z i ^ k‖ < ((251 : ℝ) / 250) ^ (-(n : ℝ))) := by
  simp only [checkIntWitness, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨hDpos, hlen⟩, hhead⟩, hnorms⟩, hsums⟩ := hcheck
  have hD_real_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hD_c_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun i => if h : 1 ≤ i ∧ i ≤ n then zToComplex (L[i - 1]'(by omega)) / (D : ℂ) else 0,
    ?_, ?_, ?_⟩
  · simp only [le_refl, true_and, show 1 ≤ n by omega, dite_true, Nat.sub_self]
    cases L with
    | nil => simp at hlen; omega
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp [hhead, zToComplex, hD_c_ne]
  · intro i hi
    rw [Finset.mem_Icc] at hi
    simp only [hi, and_self, dite_true, norm_div, Complex.norm_natCast]
    rw [div_le_one hD_real_pos]
    have hmem : L[i - 1]'(by omega) ∈ L := List.getElem_mem (by omega)
    have hle : zNormSq (L[i - 1]'(by omega)) ≤ (D : ℤ) ^ 2 := hnorms _ hmem
    have hsq : ‖zToComplex (L[i - 1]'(by omega))‖ ^ 2 ≤ (D : ℝ) ^ 2 := by
      rw [norm_sq_zToComplex]
      exact_mod_cast hle
    nlinarith [norm_nonneg (zToComplex (L[i - 1]'(by omega)))]
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hsum_eq :
        (∑ i ∈ Icc 1 n, (if h : 1 ≤ i ∧ i ≤ n then zToComplex (L[i - 1]'(by omega)) / (D : ℂ) else 0) ^ k) =
        zToComplex (zSumList (L.map fun x => zPow x k)) / (D : ℂ) ^ k := by
      rw [zToComplex_zSumList, List.map_map]
      have hfin : (∑ i ∈ Icc 1 n, (if h : 1 ≤ i ∧ i ≤ n then zToComplex (L[i - 1]'(by omega)) / (D : ℂ) else 0) ^ k) =
          ∑ i : Fin n, (zToComplex (L[i.1]'(by omega)) / (D : ℂ)) ^ k := by
        trans ∑ i ∈ Icc 1 n, if h : 1 ≤ i ∧ i ≤ n then (zToComplex (L[i - 1]'(by omega)) / (D : ℂ)) ^ k else 0
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          simp [hi]
        · exact sum_Icc_eq_sum_fin n (fun i => (zToComplex (L[i.1]'(by omega)) / (D : ℂ)) ^ k)
      rw [hfin]
      simp_rw [div_pow]
      rw [← Finset.sum_div]
      congr 1
      have hlist : (L.map (zToComplex ∘ fun x => zPow x k)) =
          List.ofFn (fun i : Fin n => (zToComplex (L[i.1]'(by omega))) ^ k) := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          simp [Function.comp_apply, zToComplex_zPow]
      rw [hlist, List.sum_ofFn]
    rw [hsum_eq, norm_div, norm_pow, Complex.norm_natCast]
    have hj : k - 2 ∈ List.range n := List.mem_range.mpr (by omega)
    have hq := hsums (k - 2) hj
    have hkeq : k - 2 + 2 = k := by omega
    rw [hkeq] at hq
    have hq_real : (zNormSq (zSumList (L.map fun x => zPow x k)) : ℝ) * (251 : ℝ) ^ (2 * n) <
        (D : ℝ) ^ (2 * k) * (250 : ℝ) ^ (2 * n) := by
      exact_mod_cast hq
    rw [← norm_sq_zToComplex] at hq_real
    have hCpos : (0 : ℝ) < (251 : ℝ) / 250 := by norm_num
    have hrpow : (((251 : ℝ) / 250) ^ (-(n : ℝ))) ^ 2 = (250 : ℝ) ^ (2 * n) / (251 : ℝ) ^ (2 * n) := by
      rw [← Real.rpow_natCast (((251 : ℝ) / 250) ^ (-(n : ℝ))) 2,
          ← Real.rpow_mul hCpos.le]
      have : (-(n : ℝ)) * (2 : ℕ) = -((2 * n : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_neg hCpos.le, Real.rpow_natCast, div_pow, inv_div]
    have hsq_lt : (‖zToComplex (zSumList (L.map fun x => zPow x k))‖ / (D : ℝ) ^ k) ^ 2 <
        (((251 : ℝ) / 250) ^ (-(n : ℝ))) ^ 2 := by
      rw [div_pow, ← pow_mul, mul_comm k 2, hrpow]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      simpa [mul_comm] using hq_real
    have hdiv_nonneg : 0 ≤ ‖zToComplex (zSumList (L.map fun x => zPow x k))‖ / (D : ℝ) ^ k := by
      positivity
    nlinarith [Real.rpow_pos_of_pos hCpos (-(n : ℝ))]

/-- Helper to convert `R ^ p / m! < (251/250)^(-n)` from a rational inequality. -/
lemma div_lt_rpow_neg_of_mul_lt {a b : ℝ} {n : ℕ} (hb : 0 < b)
    (h : a * ((251 : ℝ) / 250) ^ n < b) : a / b < ((251 : ℝ) / 250) ^ (-(n : ℝ)) := by
  have hCpos : (0 : ℝ) < (251 : ℝ) / 250 := by norm_num
  rw [Real.rpow_neg hCpos.le, Real.rpow_natCast, div_lt_iff₀ hb, inv_eq_one_div,
      one_div_mul_eq_div, lt_div_iff₀ (by positivity)]
  linarith

end Helpers

/--
Erdős proved (as described on p.35 of [Tu84b]) that such a sequence does exist with
|z_i|\leq 1. Indeed, Erdős' construction gives a value of C\approx 1.32.
-/
theorem erdos_973.variants.le_one :
    ∃ C : ℝ, C > 1 ∧
      ∀ n : ℕ, n ≥ 2 → ∃ z : ℕ → ℂ,
        z 1 = 1 ∧
        (∀ i ∈ Icc 1 n, ‖z i‖ ≤ 1) ∧
        (∀ k ∈ Icc 2 (n + 1), ‖∑ i ∈ Icc 1 n, z i ^ k‖ < C ^ (-(n : ℝ))) := by
  refine ⟨(251 : ℝ) / 250, by norm_num, fun n hn => ?_⟩
  have hCpos : (0 : ℝ) < (251 : ℝ) / 250 := by norm_num
  by_cases h21 : 21 ≤ n
  · rcases Nat.even_or_odd n with ⟨t, ht⟩ | hodd
    · have hm_ge : 21 ≤ n - 1 := by omega
      have hm_odd : Odd (n - 1) := ⟨t - 1, by omega⟩
      have hneg := expPolyReal_neg_lt_zero_of_odd_ge_21 hm_ge hm_odd
      have hbd_raw := power_bound_ge_21 (n - 1) hm_ge
      have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hbd := div_lt_rpow_neg_of_mul_lt hfac_pos hbd_raw
      have hR : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / 3 := by
        have : (21 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast hm_ge
        linarith
      have hres := erdos973_of_root_even (m := n - 1) (by omega) hR hCpos hneg.le hbd
      have heq : n - 1 + 1 = n := by omega
      have heq2 : n - 1 + 2 = n + 1 := by omega
      simpa only [heq, heq2] using hres
    · have hneg := expPolyReal_neg_lt_zero_of_odd_ge_21 h21 hodd
      have hbd_raw := power_bound_ge_21 n h21
      have hR_ge1 : (1 : ℝ) ≤ (n : ℝ) / 3 := by
        have : (21 : ℝ) ≤ n := by exact_mod_cast h21
        linarith
      have hbd_odd_raw : ((n : ℝ) / 3) ^ (n + 1) * ((251 : ℝ) / 250) ^ n < (n.factorial : ℝ) := by
        have h1 : ((n : ℝ) / 3) ^ (n + 1) ≤ ((n : ℝ) / 3) ^ (n + 2) :=
          pow_le_pow_right₀ hR_ge1 (by omega)
        have h2 : ((251 : ℝ) / 250) ^ n ≤ ((251 : ℝ) / 250) ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
        exact lt_of_le_of_lt hmul hbd_raw
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hbd := div_lt_rpow_neg_of_mul_lt hfac_pos hbd_odd_raw
      exact erdos973_of_root_odd (by omega) (by linarith) hCpos hneg.le hbd
  · interval_cases n
    · exact erdos973_of_checkIntWitness (D := 4) (by omega) (L := [(4, 0), (1, 3)]) (by decide)
    · exact erdos973_of_checkIntWitness (D := 10) (by omega)
        (L := [(10, 0), (5, 7), (5, -7)]) (by decide)
    · exact erdos973_of_checkIntWitness (D := 8) (by omega)
        (L := [(8, 0), (5, 6), (5, -6), (-1, 0)]) (by decide)
    · exact erdos973_of_root_odd (R := 11/5) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))
    · exact erdos973_of_checkIntWitness (D := 10) (by omega)
        (L := [(10, 0), (8, -6), (7, 6), (2, -9), (1, 7), (-3, -6)]) (by decide)
    · exact erdos973_of_root_odd (R := 14/5) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))
    · exact erdos973_of_checkIntWitness (D := 10) (by omega)
        (L := [(10, 0), (8, -5), (8, 5), (4, -8), (4, 7), (0, -8), (-1, 6), (-4, -5)]) (by decide)
    · exact erdos973_of_root_odd (R := 17/5) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))
    · exact erdos973_of_checkIntWitness (D := 10) (by omega)
        (L := [(10, 0), (9, -4), (9, 4), (6, -7), (5, 7), (2, -8), (1, 7), (-2, -7),
               (-2, 5), (-4, -4)]) (by decide)
    · exact erdos973_of_root_odd (R := 4) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))
    · exact erdos973_of_checkIntWitness (D := 16) (by omega)
        (L := [(16, 0), (14, -5), (14, 6), (11, -10), (11, 10), (6, -13), (5, 12),
               (1, -13), (0, 11), (-4, -10), (-4, 8), (-6, -6)]) (by decide)
    · exact erdos973_of_root_odd (R := 112/25) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))
    · exact erdos973_of_root_even (m := 13) (R := 112/25) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))
    · exact erdos973_of_root_odd (R := 51/10) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))
    · exact erdos973_of_root_even (m := 15) (R := 51/10) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))
    · exact erdos973_of_root_odd (R := 17/3) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))
    · exact erdos973_of_root_even (m := 17) (R := 17/3) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))
    · exact erdos973_of_root_odd (R := 19/3) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))
    · exact erdos973_of_root_even (m := 19) (R := 19/3) (by omega) (by norm_num) hCpos
        (by unfold expPolyReal; norm_num [Finset.sum_range_succ, Nat.factorial])
        (div_lt_rpow_neg_of_mul_lt (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]))


end Erdos973
