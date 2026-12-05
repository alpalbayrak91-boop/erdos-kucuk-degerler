import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ring Kuramoto Oscillators: Winding Number Conservation, Twisted-State Order Parameter Vanishing, and Synchronization Barrier

Target: EYLEM-83599 (SAAT-mulayimabi98-202612050105) | Package: STRAT-AC59843C65
Formalizes the exact mathematical structure underlying the 12-node ring Kuramoto simulation
(natural frequencies omega_k = (1/4) * sin(2*pi*k/12), initial q=1 twisted state, K in [0, 4]).

All theorems are proved universally over Real and Complex using Mathlib (zero `decide`, zero `sorry`).
-/

namespace KuramotoRingWinding

open scoped BigOperators
open Real Complex Finset

/-- Kuramoto nearest-neighbor ring coupling force at node k. -/
noncomputable def ringCouplingForce {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (k : Fin N) : ℝ :=
  Real.sin (θ (k + 1) - θ k) + Real.sin (θ (k - 1) - θ k)

/-- Wrapped nearest-neighbor phase difference along edge (k, k+1) with integer branch wrap m k. -/
noncomputable def wrappedDiff {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (m : Fin N → ℤ) (k : Fin N) : ℝ :=
  θ (k + 1) - θ k - 2 * Real.pi * (m k : ℝ)

/-- Real-valued discrete winding number W(θ, m) = (1 / (2*pi)) * sum_k wrappedDiff(θ, m, k). -/
noncomputable def windingNumberReal {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (m : Fin N → ℤ) : ℝ :=
  (∑ k : Fin N, wrappedDiff θ m k) / (2 * Real.pi)

/-- Kuramoto complex order parameter Z(θ) = (1 / N) * sum_k exp(i * θ_k). -/
noncomputable def orderParam {N : ℕ} [NeZero N] (θ : Fin N → ℝ) : ℂ :=
  (∑ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ))) / (N : ℂ)

/-- Uniform q-twisted state on an N-node ring with global phase offset θ₀. -/
noncomputable def twistedState (N : ℕ) [NeZero N] (q : ℤ) (θ₀ : ℝ) (k : Fin N) : ℝ :=
  θ₀ + 2 * Real.pi * (q : ℝ) * (k.val : ℝ) / (N : ℝ)

/-- Canonical integer branch-wrap assignment for the uniform q-twisted state. -/
def twistedWrap (N : ℕ) [NeZero N] (q : ℤ) (k : Fin N) : ℤ :=
  if k.val + 1 = N then -q else 0

/-- Theorem 1: Telescoping ring sum of raw phase differences vanishes identically. -/
theorem sum_ring_diff_eq_zero {N : ℕ} [NeZero N] (θ : Fin N → ℝ) :
    ∑ k : Fin N, (θ (k + 1) - θ k) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h : ∑ k : Fin N, θ (k + 1) = ∑ k : Fin N, θ k :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ (fun _ => rfl)
  rw [h, sub_self]

/-- Theorem 2: Conservation of total ring coupling torque (Newton third-law symmetry). -/
theorem sum_ringCouplingForce_eq_zero {N : ℕ} [NeZero N] (θ : Fin N → ℝ) :
    ∑ k : Fin N, ringCouplingForce θ k = 0 := by
  unfold ringCouplingForce
  rw [Finset.sum_add_distrib]
  have h : ∑ k : Fin N, Real.sin (θ (k - 1) - θ k) =
           ∑ k : Fin N, -Real.sin (θ (k + 1) - θ k) := by
    refine Fintype.sum_equiv (Equiv.subRight (1 : Fin N)) _ _ (fun k => ?_)
    simp only [Equiv.subRight_apply]
    have h1 : k - 1 + 1 = k := sub_add_cancel k 1
    rw [h1, ← Real.sin_neg, neg_sub]
  rw [h, Finset.sum_neg_distrib, add_neg_cancel]

/-- Theorem 3 (Integrality): The discrete winding number is always an exact integer,
    equal to minus the sum of edge branch wraps. -/
theorem windingNumber_eq_neg_sum_wraps {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (m : Fin N → ℤ) :
    windingNumberReal θ m = ((-(∑ k : Fin N, m k) : ℤ) : ℝ) := by
  unfold windingNumberReal wrappedDiff
  have hsum : ∑ k : Fin N, (θ (k + 1) - θ k - 2 * Real.pi * (m k : ℝ)) =
      (∑ k : Fin N, (θ (k + 1) - θ k)) - ∑ k : Fin N, (2 * Real.pi * (m k : ℝ)) := by
    rw [Finset.sum_sub_distrib]
  rw [hsum, sum_ring_diff_eq_zero, zero_sub, ← Finset.mul_sum]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  push_cast
  ring

/-- Theorem 4 (Topological Winding Number Conservation / No-Slip Invariance):
    If consecutive phase states (θ, m) and (θ', m') satisfy the strict no-slip bound
    |(θ'_{k+1} - θ'_k) - (θ_{k+1} - θ_k)| + |δ_k| + |δ'_k| < 2*pi on every edge k,
    then every edge branch wrap is unchanged (m' = m) and the winding number is conserved. -/
theorem windingNumber_conserved_of_no_slip {N : ℕ} [NeZero N]
    (θ θ' : Fin N → ℝ) (m m' : Fin N → ℤ)
    (hstep : ∀ k : Fin N,
      |(θ' (k + 1) - θ' k) - (θ (k + 1) - θ k)| +
      |wrappedDiff θ m k| + |wrappedDiff θ' m' k| < 2 * Real.pi) :
    m' = m ∧ windingNumberReal θ' m' = windingNumberReal θ m := by
  have hm : m' = m := by
    funext k
    have hid : 2 * Real.pi * ((m' k - m k : ℤ) : ℝ) =
        ((θ' (k + 1) - θ' k) - (θ (k + 1) - θ k)) +
        wrappedDiff θ m k - wrappedDiff θ' m' k := by
      unfold wrappedDiff
      push_cast
      ring
    have habs : |2 * Real.pi * ((m' k - m k : ℤ) : ℝ)| < 2 * Real.pi := by
      rw [hid]
      have htri1 : |((θ' (k + 1) - θ' k) - (θ (k + 1) - θ k)) +
          wrappedDiff θ m k - wrappedDiff θ' m' k| ≤
          |((θ' (k + 1) - θ' k) - (θ (k + 1) - θ k)) + wrappedDiff θ m k| +
          |wrappedDiff θ' m' k| := abs_sub _ _
      have htri2 : |((θ' (k + 1) - θ' k) - (θ (k + 1) - θ k)) + wrappedDiff θ m k| ≤
          |(θ' (k + 1) - θ' k) - (θ (k + 1) - θ k)| + |wrappedDiff θ m k| := abs_add_le _ _
      linarith [hstep k]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [abs_mul, abs_of_pos h2pi_pos] at habs
    have hlt1 : |((m' k - m k : ℤ) : ℝ)| < 1 := by nlinarith
    have hint : |m' k - m k| < 1 := by
      exact_mod_cast hlt1
    have hbounds : -(1 : ℤ) < m' k - m k ∧ m' k - m k < 1 := abs_lt.mp hint
    omega
  refine ⟨hm, ?_⟩
  rw [windingNumber_eq_neg_sum_wraps, windingNumber_eq_neg_sum_wraps, hm]

/-- Corollary 4a (Quarter-Turn No-Slip Criterion):
    If |δ_k| < pi/2, |δ'_k| < pi/2, and the edge increment is < pi, winding number is conserved. -/
theorem windingNumber_conserved_of_half_pi_bounds {N : ℕ} [NeZero N]
    (θ θ' : Fin N → ℝ) (m m' : Fin N → ℤ)
    (h1 : ∀ k, |wrappedDiff θ m k| < Real.pi / 2)
    (h2 : ∀ k, |wrappedDiff θ' m' k| < Real.pi / 2)
    (h3 : ∀ k, |(θ' (k + 1) - θ' k) - (θ (k + 1) - θ k)| < Real.pi) :
    windingNumberReal θ' m' = windingNumberReal θ m := by
  exact (windingNumber_conserved_of_no_slip θ θ' m m' (fun k => by
    linarith [h1 k, h2 k, h3 k])).2

/-- Theorem 5 (Topological Synchronization Barrier):
    Any configuration with non-zero winding number q = W(θ, m) must have maximum
    wrapped edge phase gap at least 2*pi*|q| / N. -/
theorem winding_edge_gap_lower_bound {N : ℕ} [NeZero N]
    (θ : Fin N → ℝ) (m : Fin N → ℤ) (M : ℝ)
    (hM : ∀ k : Fin N, |wrappedDiff θ m k| ≤ M) :
    2 * Real.pi * |windingNumberReal θ m| / (N : ℝ) ≤ M := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsum_abs : |∑ k : Fin N, wrappedDiff θ m k| ≤ (N : ℝ) * M := by
    calc |∑ k : Fin N, wrappedDiff θ m k|
        ≤ ∑ k : Fin N, |wrappedDiff θ m k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, M := Finset.sum_le_sum (fun k _ => hM k)
      _ = (N : ℝ) * M := by simp
  have hW : 2 * Real.pi * |windingNumberReal θ m| = |∑ k : Fin N, wrappedDiff θ m k| := by
    unfold windingNumberReal
    rw [abs_div, abs_of_pos h2pi_pos]
    field_simp [h2pi_pos.ne']
  rw [hW, div_le_iff₀ hNpos]
  linarith

/-- Helper: Value of (k + 1).val on Fin N. -/
private lemma fin_add_one_val {N : ℕ} [NeZero N] (k : Fin N) :
    ((k + 1 : Fin N).val : ℝ) =
      if k.val + 1 = N then 0 else (k.val : ℝ) + 1 := by
  have hN : 0 < N := NeZero.pos N
  by_cases h : k.val + 1 = N
  · simp only [h, ↓reduceIte]
    have hval : (k + 1 : Fin N).val = 0 := by
      change (k.val + 1 % N) % N = 0
      by_cases hN1 : N = 1
      · subst hN1; omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < N), h, Nat.mod_self]
    simp [hval]
  · simp only [h, ↓reduceIte]
    have hlt : k.val + 1 < N := by omega
    have hval : (k + 1 : Fin N).val = k.val + 1 := by
      change (k.val + 1 % N) % N = k.val + 1
      rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt hlt]
    simp [hval]

/-- Theorem 6 (Twisted State Edge Gap & Winding Number):
    On the uniform q-twisted state with canonical wrap, every edge has exact wrapped
    difference 2*pi*q/N and exact winding number q. -/
theorem twistedState_wrappedDiff {N : ℕ} [NeZero N] (q : ℤ) (θ₀ : ℝ) (k : Fin N) :
    wrappedDiff (twistedState N q θ₀) (twistedWrap N q) k =
      2 * Real.pi * (q : ℝ) / (N : ℝ) := by
  unfold wrappedDiff twistedState twistedWrap
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fin_add_one_val]
  split_ifs with h
  · have hk : (k.val : ℝ) = (N : ℝ) - 1 := by
      have : (k.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast h
      linarith
    rw [hk]
    push_cast
    field_simp [hN]
    ring
  · push_cast
    field_simp [hN]
    ring

theorem twistedState_windingNumber {N : ℕ} [NeZero N] (q : ℤ) (θ₀ : ℝ) :
    windingNumberReal (twistedState N q θ₀) (twistedWrap N q) = (q : ℝ) := by
  unfold windingNumberReal
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [twistedState_wrappedDiff]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN, hpi]

/-- Theorem 7 (Twisted States Are Exact Equilibria of the Homogeneous Ring Kuramoto Model):
    For all N >= 1, q in Z, θ₀ in R, and every node k, the ring coupling force vanishes. -/
theorem twistedState_is_equilibrium {N : ℕ} [NeZero N] (q : ℤ) (θ₀ : ℝ) (k : Fin N) :
    ringCouplingForce (twistedState N q θ₀) k = 0 := by
  unfold ringCouplingForce
  have hfwd : Real.sin (twistedState N q θ₀ (k + 1) - twistedState N q θ₀ k) =
      Real.sin (2 * Real.pi * (q : ℝ) / (N : ℝ)) := by
    have hdiff := twistedState_wrappedDiff q θ₀ k
    unfold wrappedDiff at hdiff
    have heq : twistedState N q θ₀ (k + 1) - twistedState N q θ₀ k =
        2 * Real.pi * (q : ℝ) / (N : ℝ) + (twistedWrap N q k : ℝ) * (2 * Real.pi) := by
      linarith
    rw [heq, Real.sin_add_int_mul_two_pi]
  have hbwd : Real.sin (twistedState N q θ₀ (k - 1) - twistedState N q θ₀ k) =
      -Real.sin (2 * Real.pi * (q : ℝ) / (N : ℝ)) := by
    have hdiff := twistedState_wrappedDiff q θ₀ (k - 1)
    unfold wrappedDiff at hdiff
    have h1 : k - 1 + 1 = k := sub_add_cancel k 1
    rw [h1] at hdiff
    have heq : twistedState N q θ₀ (k - 1) - twistedState N q θ₀ k =
        -(2 * Real.pi * (q : ℝ) / (N : ℝ)) + (-(twistedWrap N q (k - 1)) : ℤ) * (2 * Real.pi) := by
      push_cast
      linarith
    rw [heq, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  rw [hfwd, hbwd, add_neg_cancel]

/-- Helper: Geometric sum of N-th roots of unity vanishes whenever N does not divide q. -/
theorem sum_roots_of_unity_eq_zero {N : ℕ} [NeZero N] (q : ℤ) (hndvd : ¬ ((N : ℤ) ∣ q)) :
    ∑ k : Fin N, Complex.exp (Complex.I * (2 * Real.pi * (q : ℝ) * (k.val : ℝ) / (N : ℝ))) = 0 := by
  set ζ : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ))
  have hpow : ∀ k : Fin N,
      Complex.exp (Complex.I * (2 * Real.pi * (q : ℝ) * (k.val : ℝ) / (N : ℝ))) = ζ ^ k.val := by
    intro k
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) N]
  have hζN : ζ ^ N = 1 := by
    rw [← Complex.exp_natCast_mul]
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have harg : (N : ℂ) * (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hN]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I q
  have hζne1 : ζ ≠ 1 := by
    intro h1
    have hre : ζ.re = 1 := by rw [h1, Complex.one_re]
    have hζre : ζ.re = Real.cos (2 * Real.pi * (q : ℝ) / (N : ℝ)) := by
      have harg : Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) =
          ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := mul_comm _ _
      simp only [ζ, harg, Complex.exp_ofReal_mul_I_re]
    rw [hζre, Real.cos_eq_one_iff] at hre
    rcases hre with ⟨m, hm⟩
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hq_real : (q : ℝ) = ((N : ℤ) * m : ℤ) := by
      have h1' : (m : ℝ) * (2 * Real.pi) * (N : ℝ) = 2 * Real.pi * (q : ℝ) := by
        have := congrArg (fun x => x * (N : ℝ)) hm
        simpa [div_mul_cancel₀ _ hN] using this
      push_cast
      nlinarith [Real.pi_pos]
    have hq_int : q = (N : ℤ) * m := Int.cast_injective hq_real
    exact hndvd ⟨m, hq_int⟩
  have hgeom := geom_sum_mul ζ N
  rw [hζN, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne1)

/-- Theorem 8 (Exact Order Parameter Vanishing on Non-Trivial Twisted States):
    Whenever N does not divide q, the Kuramoto complex order parameter Z and its modulus r = ||Z||
    vanish identically on the uniform q-twisted state. -/
theorem twistedState_orderParam_eq_zero {N : ℕ} [NeZero N] (q : ℤ) (θ₀ : ℝ)
    (hndvd : ¬ ((N : ℤ) ∣ q)) :
    orderParam (twistedState N q θ₀) = 0 ∧ ‖orderParam (twistedState N q θ₀)‖ = 0 := by
  have hZ : orderParam (twistedState N q θ₀) = 0 := by
    unfold orderParam twistedState
    have hfac : ∀ k : Fin N,
        Complex.exp (Complex.I * ((θ₀ + 2 * Real.pi * (q : ℝ) * (k.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ₀ : ℂ)) *
        Complex.exp (Complex.I * (2 * Real.pi * (q : ℝ) * (k.val : ℝ) / (N : ℝ))) := by
      intro k
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [hfac]
    rw [← Finset.mul_sum, sum_roots_of_unity_eq_zero q hndvd, mul_zero, zero_div]
  exact ⟨hZ, by rw [hZ, norm_zero]⟩

/-- Theorem 9 (Synchronized State q = 0 Achieves Unit Order Parameter r = 1). -/
theorem syncState_orderParam_norm_eq_one {N : ℕ} [NeZero N] (θ₀ : ℝ) :
    ‖orderParam (twistedState N 0 θ₀)‖ = 1 := by
  unfold orderParam twistedState
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hN]
  have harg : Complex.I * (θ₀ : ℂ) = (θ₀ : ℂ) * Complex.I := mul_comm _ _
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I θ₀

/-- Theorem 10 (Zero Mean Natural Frequency for Sinusoidal Ring Profiles):
    For any N >= 2 and amplitude A, sum_{k=0}^{N-1} A * sin(2*pi*k/N) = 0. -/
theorem sinusoidal_freq_sum_zero {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) (A : ℝ) :
    ∑ k : Fin N, A * Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) = 0 := by
  rw [← Finset.mul_sum]
  have hndvd : ¬ ((N : ℤ) ∣ (1 : ℤ)) := by
    intro h
    have hle := Int.le_of_dvd (by norm_num) h
    omega
  have hsumC := sum_roots_of_unity_eq_zero (N := N) 1 hndvd
  have him : (∑ k : Fin N,
      Complex.exp (Complex.I * (2 * Real.pi * ((1 : ℤ) : ℝ) * (k.val : ℝ) / (N : ℝ)))).im = 0 := by
    rw [hsumC, Complex.zero_im]
  rw [Complex.im_sum] at him
  have hterm : ∀ k : Fin N,
      (Complex.exp (Complex.I * (2 * Real.pi * ((1 : ℤ) : ℝ) * (k.val : ℝ) / (N : ℝ)))).im =
      Real.sin (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) := by
    intro k
    have harg : Complex.I * (2 * Real.pi * ((1 : ℤ) : ℝ) * (k.val : ℝ) / (N : ℝ)) =
        ((2 * Real.pi * (k.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
  simp_rw [hterm] at him
  rw [him, mul_zero]

/-- Corollary 11 (Exact Specialization to EYLEM-83599 / SAAT-mulayimabi98-202612050105:
    N = 12, q = 1, A = 1/4). -/
theorem eylem83599_n12_q1_summary (θ₀ : ℝ) :
    windingNumberReal (twistedState 12 1 θ₀) (twistedWrap 12 1) = 1 ∧
    orderParam (twistedState 12 1 θ₀) = 0 ∧
    ‖orderParam (twistedState 12 1 θ₀)‖ = 0 ∧
    (∀ k : Fin 12, ringCouplingForce (twistedState 12 1 θ₀) k = 0) ∧
    (∑ k : Fin 12, (1 / 4 : ℝ) * Real.sin (2 * Real.pi * (k.val : ℝ) / (12 : ℝ))) = 0 := by
  have hndvd : ¬ ((12 : ℤ) ∣ (1 : ℤ)) := by omega
  have hord := twistedState_orderParam_eq_zero (N := 12) 1 θ₀ hndvd
  exact ⟨by simpa using twistedState_windingNumber (N := 12) 1 θ₀,
         hord.1, hord.2,
         fun k => twistedState_is_equilibrium (N := 12) 1 θ₀ k,
         sinusoidal_freq_sum_zero (N := 12) (by omega) (1 / 4)⟩

#print axioms sum_ring_diff_eq_zero
#print axioms sum_ringCouplingForce_eq_zero
#print axioms windingNumber_eq_neg_sum_wraps
#print axioms windingNumber_conserved_of_no_slip
#print axioms winding_edge_gap_lower_bound
#print axioms twistedState_is_equilibrium
#print axioms twistedState_orderParam_eq_zero
#print axioms syncState_orderParam_norm_eq_one
#print axioms sinusoidal_freq_sum_zero
#print axioms eylem83599_n12_q1_summary

end KuramotoRingWinding
