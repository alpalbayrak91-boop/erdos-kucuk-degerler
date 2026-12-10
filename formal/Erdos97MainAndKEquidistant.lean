/-
Copyright 2025 The Formal Conjectures Authors (problem statements, Apache-2.0).
Proofs by AlpLab (2026, Apache-2.0).

Scope of verification (FormalConjectures/ErdosProblems/97.lean):
- Proves:
  1. `Erdos97.exists_convexIndep_hasNUnitDistanceProperty` (arbitrary `k : ℕ`, `HasNUnitDistanceProperty (k + 1) A`)
  2. `Erdos97.erdos_97` (live upstream signature)
  3. `Erdos97.erdos_97.variants.k_equidistant` (live upstream signature)
  4. `Erdos97.erdos_97.variants.three_unit_distance` (IS-LEANKAPI-E97-3UD)
  5. `Erdos97.erdos_97.variants.three_equidistant`
  6. `Erdos97.isCut_no_unit_rhombus` and `Erdos97.isCut_hasNUnitDistance_card_ge` (`2 * (k * (k - 1) + 1) ≤ V.card`)
- Does NOT prove `Erdos97.erdos_97.variants.three_unit_distance_cut_min` (`n = 20`; this file establishes `14 ≤ V.card`).
-/
import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

open EuclideanGeometry
open Real

namespace Erdos97

def HasNEquidistantPointsAt (n : ℕ) (A : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ r : ℝ, r > 0 ∧ (A.filter fun q ↦ dist p q = r).card ≥ n

def HasNEquidistantPointsOn (n : ℕ) (A : Finset ℝ²) (B : Finset ℝ²) : Prop :=
  ∀ p ∈ B, HasNEquidistantPointsAt n A p

def HasNEquidistantProperty (n : ℕ) (A : Finset ℝ²) : Prop :=
  HasNEquidistantPointsOn n A A

def HasNUnitDistancePointsAt (n : ℕ) (A : Finset ℝ²) (p : ℝ²) : Prop :=
  (A.filter fun q ↦ dist p q = 1).card ≥ n

def HasNUnitDistancePointsOn (n : ℕ) (A : Finset ℝ²) (B : Finset ℝ²) : Prop :=
  ∀ p ∈ B, HasNUnitDistancePointsAt n A p

def HasNUnitDistanceProperty (n : ℕ) (A : Finset ℝ²) : Prop :=
  HasNUnitDistancePointsOn n A A

def IsCut (V A B : Finset ℝ²) : Prop :=
  A ∪ B = V ∧ Disjoint A B ∧
  Disjoint (convexHull ℝ (A : Set ℝ²)) (convexHull ℝ (B : Set ℝ²))

section UniversalUnitDistanceProof

open scoped BigOperators ComplexConjugate Topology

/-! ### 1. Embedding `ℂ → ℝ²` and support-functional convexity -/

private noncomputable def c2r (z : ℂ) : ℝ² := !₂[z.re, z.im]

private lemma c2r_apply_zero (z : ℂ) : c2r z 0 = z.re := rfl
private lemma c2r_apply_one (z : ℂ) : c2r z 1 = z.im := rfl

private lemma dist_c2r (z w : ℂ) : dist (c2r z) (c2r w) = ‖z - w‖ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [c2r_apply_zero, c2r_apply_one, Real.dist_eq, sq_abs]
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, sq]

private lemma c2r_injective : Function.Injective c2r := by
  intro z w h
  have h0 : z.re = w.re := congr_arg (fun v : ℝ² => v 0) h
  have h1 : z.im = w.im := congr_arg (fun v : ℝ² => v 1) h
  exact Complex.ext h0 h1

private def Hh (z w : ℂ) : ℝ :=
  z.re * (w.re - z.re) + z.im * (w.im - z.im)

private lemma two_mul_Hh (z w : ℂ) :
    2 * Hh z w = ‖w‖ ^ 2 - ‖z‖ ^ 2 - ‖w - z‖ ^ 2 := by
  simp only [Hh, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private lemma Hh_neg_of_eq_norm {z w : ℂ} (hnorm : ‖z‖ = ‖w‖) (hne : z ≠ w) :
    Hh z w < 0 := by
  have h2 := two_mul_Hh z w
  have hpos : 0 < ‖w - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  rw [hnorm] at h2
  linarith

private lemma Hh_rot_bound (z w u v : ℂ) (hu : ‖u‖ = 1) (_hv : ‖v‖ = 1) :
    |Hh (z * u) (w * v) - Hh z w| ≤ ‖z‖ * ‖w‖ * (‖u - 1‖ + ‖v - 1‖) := by
  have h1 : Hh (z * u) (w * v) - Hh z w = (conj z * w * (conj u * v - 1)).re := by
    have hu2 : u.re * u.re + u.im * u.im = 1 := by
      have := Complex.sq_norm u
      rw [hu, one_pow, Complex.normSq_apply] at this
      linarith
    simp only [Hh, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    have hsq : (z.re * u.re - z.im * u.im) * (z.re * u.re - z.im * u.im) +
        (z.re * u.im + z.im * u.re) * (z.re * u.im + z.im * u.re) =
        (z.re * z.re + z.im * z.im) * (u.re * u.re + u.im * u.im) := by ring
    rw [hu2, mul_one] at hsq
    linarith
  rw [h1]
  calc |(conj z * w * (conj u * v - 1)).re|
      ≤ ‖conj z * w * (conj u * v - 1)‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * ‖w‖ * ‖conj u * v - 1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj]
    _ ≤ ‖z‖ * ‖w‖ * (‖u - 1‖ + ‖v - 1‖) := by
        gcongr
        have hcu : conj u * u = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
          norm_num
        have heq : conj u * v - 1 = conj u * (v - u) := by
          rw [mul_sub, hcu]
        rw [heq, norm_mul, Complex.norm_conj, hu, one_mul]
        have htri : v - u = (v - 1) - (u - 1) := by ring
        rw [htri]
        calc ‖(v - 1) - (u - 1)‖ ≤ ‖v - 1‖ + ‖u - 1‖ := norm_sub_le _ _
          _ = ‖u - 1‖ + ‖v - 1‖ := add_comm _ _

private lemma convexIndep_of_Hh {P : Finset ℂ}
    (h : ∀ z ∈ P, ∀ w ∈ P, z ≠ w → Hh z w < 0) :
    ConvexIndep ((P.image c2r : Finset ℝ²) : Set ℝ²) := by
  intro p hp hmem
  rw [Finset.mem_coe, Finset.mem_image] at hp
  rcases hp with ⟨z, hzP, rfl⟩
  let L : ℝ² → ℝ := fun x => z.re * x 0 + z.im * x 1
  have hconv : Convex ℝ {x : ℝ² | L x < L (c2r z)} := by
    intro x hx y hy a b ha hb hab
    change L (a • x + b • y) < L (c2r z)
    have hlin : L (a • x + b • y) = a * L x + b * L y := by
      simp only [L, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]; exact hy
    · have h1 : a * L x < a * L (c2r z) := mul_lt_mul_of_pos_left hx ha'
      have h2 : b * L y ≤ b * L (c2r z) := mul_le_mul_of_nonneg_left (le_of_lt hy) hb
      have h3 : a * L (c2r z) + b * L (c2r z) = L (c2r z) := by linear_combination hab * L (c2r z)
      linarith
  have hsub : ((P.image c2r : Finset ℝ²) : Set ℝ²) \ {c2r z} ⊆ {x : ℝ² | L x < L (c2r z)} := by
    intro q hq
    rcases hq with ⟨hqP, hqne⟩
    rw [Finset.mem_coe, Finset.mem_image] at hqP
    rcases hqP with ⟨w, hwP, rfl⟩
    have hwz : z ≠ w := fun heq => hqne (by simp [heq])
    have hlt := h z hzP w hwP hwz
    change L (c2r w) < L (c2r z)
    simp only [L, c2r_apply_zero, c2r_apply_one, Hh] at hlt ⊢
    linarith
  have hlt : L (c2r z) < L (c2r z) := convexHull_min hsub hconv hmem
  exact lt_irrefl _ hlt

private lemma convexIndep_subset {S T : Set ℝ²} (hST : S ⊆ T) (hT : ConvexIndep T) :
    ConvexIndep S := by
  intro a ha hmem
  exact hT a (hST ha) (convexHull_mono (Set.sdiff_subset_sdiff_left hST) hmem)

/-! ### 2. Parametric minimum-degree deletion lemma for arbitrary `k : ℕ` -/

private lemma exists_min_deg (k : ℕ) (P : Finset ℝ²)
    (h : 2 * k * P.card < ∑ p ∈ P, (P.filter fun q => dist p q = 1).card) :
    ∃ A : Finset ℝ², A ⊆ P ∧ A.Nonempty ∧ HasNUnitDistanceProperty (k + 1) A := by
  classical
  induction hcard : P.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hall : ∀ p ∈ P, (P.filter fun q => dist p q = 1).card ≥ k + 1
    · refine ⟨P, Finset.Subset.rfl, ?_, hall⟩
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne] at h
    · push Not at hall
      rcases hall with ⟨v, hvP, hvdeg⟩
      let P' := P.erase v
      have hcard' : P'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hvP
      have hsum_drop :
          ∑ p ∈ P, (P.filter fun q => dist p q = 1).card ≤
            (∑ p ∈ P', (P'.filter fun q => dist p q = 1).card) + 2 * k := by
        rw [← Finset.add_sum_erase _ _ hvP]
        have hterm : ∀ p ∈ P',
            (P.filter fun q => dist p q = 1).card ≤
              (P'.filter fun q => dist p q = 1).card + if dist p v = 1 then 1 else 0 := by
          intro p _
          have hsub : P.filter (fun q => dist p q = 1) ⊆
              (P'.filter (fun q => dist p q = 1)) ∪
                (if dist p v = 1 then {v} else ∅) := by
            intro q hq
            rw [Finset.mem_filter] at hq
            by_cases hqv : q = v
            · subst hqv
              rw [Finset.mem_union]
              right
              simp [hq.2]
            · rw [Finset.mem_union]
              left
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqv, hq.1⟩, hq.2⟩
          calc (P.filter fun q => dist p q = 1).card
              ≤ ((P'.filter fun q => dist p q = 1) ∪
                  (if dist p v = 1 then {v} else ∅)).card := Finset.card_le_card hsub
            _ ≤ (P'.filter fun q => dist p q = 1).card +
                  (if dist p v = 1 then ({v} : Finset ℝ²) else ∅).card := Finset.card_union_le _ _
            _ = (P'.filter fun q => dist p q = 1).card + if dist p v = 1 then 1 else 0 := by
                split_ifs <;> simp
        have hsum1 := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib] at hsum1
        have hsum_if : (∑ p ∈ P', if dist p v = 1 then 1 else 0) ≤
            (P.filter fun q => dist v q = 1).card := by
          rw [← Finset.card_filter]
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨Finset.mem_of_mem_erase hp.1, by rw [dist_comm]; exact hp.2⟩
        change (P.filter fun q => dist v q = 1).card +
          ∑ p ∈ P', (P.filter fun q => dist p q = 1).card ≤ _
        omega
      have hP'card : P'.card + 1 = P.card := Finset.card_erase_add_one hvP
      have hmul : 2 * k * P.card = 2 * k * P'.card + 2 * k := by
        rw [← hP'card]; ring
      have h' : 2 * k * P'.card < ∑ p ∈ P', (P'.filter fun q => dist p q = 1).card := by
        omega
      rcases ih P'.card hcard' P' h' rfl with ⟨A, hAP', hAne, hAk⟩
      exact ⟨A, hAP'.trans (Finset.erase_subset v P), hAne, hAk⟩

/-! ### 3. Polymorphic products of rotations lemma -/

private lemma products_of_rotations
    {L R E : Type*} [Fintype L] [Fintype R] [Fintype E]
    [DecidableEq L] [DecidableEq R] [DecidableEq E]
    (l : E → L) (r : E → R)
    (hsimple : Function.Injective fun e => (l e, r e))
    (q : ℕ) (hq : 2 ≤ q)
    (b : L ⊕ R → ℂ)
    (hb_ne : ∀ i, b i ≠ 0)
    (hb_le : ∀ i, ‖b i‖ ≤ 1)
    (hb_norm_inj : Function.Injective fun i => ‖b i‖)
    (w : E → ℂ)
    (hw_norm : ∀ e, ‖w e‖ = 1)
    (hw_unit : ∀ e, ‖b (.inl (l e)) - b (.inr (r e)) * w e‖ = 1)
    (hH : ∀ i j, i ≠ j → Hh (b i) (b j) < -2 * ((q - 1 : ℝ) * ∑ e : E, ‖w e - 1‖))
    (hW_inj : Function.Injective (fun a : E → Fin q => ∏ e : E, w e ^ (a e).val)) :
    let W : (E → Fin q) → ℂ := fun a => ∏ e : E, w e ^ (a e).val
    let P : Finset ℂ := Finset.univ.image (fun x : (L ⊕ R) × (E → Fin q) => b x.1 * W x.2)
    P.card = Fintype.card (L ⊕ R) * q ^ Fintype.card E ∧
    (∀ z ∈ P, ∀ z' ∈ P, z ≠ z' → Hh z z' < 0) ∧
    2 * Fintype.card E * (q - 1) * q ^ (Fintype.card E - 1) ≤
      ∑ p ∈ P.image c2r, ((P.image c2r).filter fun p' => dist p p' = 1).card := by
  classical
  intro W P
  have hW_norm : ∀ a : E → Fin q, ‖W a‖ = 1 := by
    intro a
    simp only [W, norm_prod, norm_pow, hw_norm, one_pow, Finset.prod_const_one]
  have hW_dist : ∀ a : E → Fin q, ‖W a - 1‖ ≤ (q - 1 : ℝ) * ∑ e : E, ‖w e - 1‖ := by
    intro a
    have hpow : ∀ (u : ℂ) (k : ℕ), ‖u‖ = 1 → ‖u ^ k - 1‖ ≤ (k : ℝ) * ‖u - 1‖ := by
      intro u k hu
      induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : u ^ (k + 1) - 1 = u ^ k * (u - 1) + (u ^ k - 1) := by ring
        rw [hsplit]
        calc ‖u ^ k * (u - 1) + (u ^ k - 1)‖
            ≤ ‖u ^ k * (u - 1)‖ + ‖u ^ k - 1‖ := norm_add_le _ _
          _ = ‖u - 1‖ + ‖u ^ k - 1‖ := by rw [norm_mul, norm_pow, hu, one_pow, one_mul]
          _ ≤ ‖u - 1‖ + (k : ℝ) * ‖u - 1‖ := by linarith
          _ = ((k + 1 : ℕ) : ℝ) * ‖u - 1‖ := by push_cast; ring
    have hprod : ∀ (s : Finset E), ‖(∏ e ∈ s, w e ^ (a e).val) - 1‖ ≤
        ∑ e ∈ s, ‖w e ^ (a e).val - 1‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert e s hes ih =>
        rw [Finset.prod_insert hes, Finset.sum_insert hes]
        set x := w e ^ (a e).val
        set y := ∏ e' ∈ s, w e' ^ (a e').val
        have hx : ‖x‖ = 1 := by simp [x, hw_norm]
        have hsplit : x * y - 1 = x * (y - 1) + (x - 1) := by ring
        rw [hsplit]
        calc ‖x * (y - 1) + (x - 1)‖
            ≤ ‖x * (y - 1)‖ + ‖x - 1‖ := norm_add_le _ _
          _ = ‖y - 1‖ + ‖x - 1‖ := by rw [norm_mul, hx, one_mul]
          _ ≤ (∑ e' ∈ s, ‖w e' ^ (a e').val - 1‖) + ‖x - 1‖ := by linarith
          _ = ‖x - 1‖ + ∑ e' ∈ s, ‖w e' ^ (a e').val - 1‖ := add_comm _ _
    calc ‖W a - 1‖ ≤ ∑ e : E, ‖w e ^ (a e).val - 1‖ := hprod Finset.univ
      _ ≤ ∑ e : E, ((a e).val : ℝ) * ‖w e - 1‖ := Finset.sum_le_sum fun e _ => hpow _ _ (hw_norm e)
      _ ≤ ∑ e : E, (q - 1 : ℝ) * ‖w e - 1‖ := by
          apply Finset.sum_le_sum; intro e _
          have hle : ((a e).val : ℝ) ≤ (q - 1 : ℝ) := by
            have h' : (a e).val + 1 ≤ q := (a e).isLt
            have : ((a e).val : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h'
            linarith
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = (q - 1 : ℝ) * ∑ e : E, ‖w e - 1‖ := (Finset.mul_sum _ _ _).symm
  have hidx_inj : Function.Injective (fun x : (L ⊕ R) × (E → Fin q) => b x.1 * W x.2) := by
    intro ⟨i, a⟩ ⟨j, a'⟩ hEq
    have hnorm : ‖b i‖ = ‖b j‖ := by
      have := congr_arg norm hEq
      simpa only [norm_mul, hW_norm, mul_one] using this
    have hij : i = j := hb_norm_inj hnorm
    subst hij
    have ha : W a = W a' := mul_left_cancel₀ (hb_ne i) hEq
    exact Prod.ext rfl (hW_inj ha)
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  · intro z hz z' hz' hne
    rw [Finset.mem_image] at hz hz'
    rcases hz with ⟨⟨i, a⟩, _, rfl⟩
    rcases hz' with ⟨⟨j, a'⟩, _, rfl⟩
    by_cases hij : i = j
    · subst hij
      exact Hh_neg_of_eq_norm (by simp [hW_norm]) hne
    · have hrot := Hh_rot_bound (b i) (b j) (W a) (W a') (hW_norm a) (hW_norm a')
      have h1 : ‖b i‖ * ‖b j‖ ≤ 1 := by
        calc ‖b i‖ * ‖b j‖ ≤ 1 * 1 := mul_le_mul (hb_le i) (hb_le j) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h2 : 0 ≤ ‖W a - 1‖ + ‖W a' - 1‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have h3 : ‖b i‖ * ‖b j‖ * (‖W a - 1‖ + ‖W a' - 1‖) ≤ 1 * (‖W a - 1‖ + ‖W a' - 1‖) :=
        mul_le_mul_of_nonneg_right h1 h2
      have h4 := hW_dist a
      have h5 := hW_dist a'
      have h6 := hH i j hij
      have h7 := (abs_le.mp hrot).2
      linarith
  · let PR := P.image c2r
    have hsum_eq : ∑ p ∈ PR, (PR.filter fun p' => dist p p' = 1).card =
        ((PR ×ˢ PR).filter fun uv => dist uv.1 uv.2 = 1).card := by
      rw [Finset.card_filter, Finset.sum_product]
      congr 1; ext p; rw [Finset.card_filter]
    rw [hsum_eq]
    let Dom := (Finset.univ : Finset (E × (E → Fin q))).filter fun ea => (ea.2 ea.1).val + 1 < q
    let f : Bool × (E × (E → Fin q)) → ℝ² × ℝ² := fun ⟨dir, e, a⟩ =>
      let u := c2r (b (Sum.inl (l e)) * W a)
      let a' := if h : (a e).val + 1 < q then Function.update a e ⟨(a e).val + 1, h⟩ else a
      let v := c2r (b (Sum.inr (r e)) * W a')
      if dir then (u, v) else (v, u)
    let S := (Finset.univ : Finset Bool) ×ˢ Dom
    have hS_sub : S.image f ⊆ (PR ×ˢ PR).filter (fun uv => dist uv.1 uv.2 = 1) := by
      intro uv huv
      rw [Finset.mem_image] at huv
      rcases huv with ⟨⟨dir, e, a⟩, hmem, rfl⟩
      rw [Finset.mem_product] at hmem
      have hlt : (a e).val + 1 < q := (Finset.mem_filter.mp hmem.2).2
      let a' : E → Fin q := Function.update a e ⟨(a e).val + 1, hlt⟩
      have hWa' : W a' = W a * w e := by
        simp only [W]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
        have hrest : ∏ x ∈ Finset.univ.erase e, w x ^ (a' x).val =
            ∏ x ∈ Finset.univ.erase e, w x ^ (a x).val := by
          apply Finset.prod_congr rfl
          intro x hx
          have hxe : x ≠ e := Finset.ne_of_mem_erase hx
          simp [a', Function.update_of_ne hxe]
        rw [hrest]
        have hae : (a' e).val = (a e).val + 1 := by simp [a']
        rw [hae, pow_succ]
        ring
      have hdist : dist (c2r (b (.inl (l e)) * W a)) (c2r (b (.inr (r e)) * W a')) = 1 := by
        rw [dist_c2r, hWa']
        have hfac : b (.inl (l e)) * W a - b (.inr (r e)) * (W a * w e) =
            (b (.inl (l e)) - b (.inr (r e)) * w e) * W a := by ring
        rw [hfac, norm_mul, hw_unit e, hW_norm a, one_mul]
      have huP : c2r (b (Sum.inl (l e)) * W a) ∈ PR :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl (l e), a)))
      have hvP : c2r (b (Sum.inr (r e)) * W a') ∈ PR :=
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inr (r e), a')))
      have hf_eq : f (dir, e, a) =
          if dir then (c2r (b (.inl (l e)) * W a), c2r (b (.inr (r e)) * W a'))
          else (c2r (b (.inr (r e)) * W a'), c2r (b (.inl (l e)) * W a)) := by
        simp only [f, a', hlt, ↓reduceDIte]
      rw [hf_eq, Finset.mem_filter, Finset.mem_product]
      cases dir <;> simp [huP, hvP, hdist, dist_comm]
    have hf_inj : Set.InjOn f S := by
      rintro ⟨d1, e1, a1⟩ h1 ⟨d2, e2, a2⟩ h2 hEq
      have hlt1 : (a1 e1).val + 1 < q := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
      have hlt2 : (a2 e2).val + 1 < q := (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2
      let a1' : E → Fin q := Function.update a1 e1 ⟨(a1 e1).val + 1, hlt1⟩
      let a2' : E → Fin q := Function.update a2 e2 ⟨(a2 e2).val + 1, hlt2⟩
      have hf1 : f (d1, e1, a1) =
          if d1 then (c2r (b (.inl (l e1)) * W a1), c2r (b (.inr (r e1)) * W a1'))
          else (c2r (b (.inr (r e1)) * W a1'), c2r (b (.inl (l e1)) * W a1)) := by
        simp only [f, a1', hlt1, ↓reduceDIte]
      have hf2 : f (d2, e2, a2) =
          if d2 then (c2r (b (.inl (l e2)) * W a2), c2r (b (.inr (r e2)) * W a2'))
          else (c2r (b (.inr (r e2)) * W a2'), c2r (b (.inl (l e2)) * W a2)) := by
        simp only [f, a2', hlt2, ↓reduceDIte]
      rw [hf1, hf2] at hEq
      cases d1 <;> cases d2
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
        have hL : (Sum.inl (l e1), a1) = (Sum.inl (l e2), a2) := hidx_inj (c2r_injective hEq.2)
        have hR : (Sum.inr (r e1), a1') = (Sum.inr (r e2), a2') := hidx_inj (c2r_injective hEq.1)
        have hl : l e1 = l e2 := Sum.inl.inj (congr_arg Prod.fst hL)
        have hr : r e1 = r e2 := Sum.inr.inj (congr_arg Prod.fst hR)
        have he : e1 = e2 := hsimple (Prod.ext hl hr)
        have ha : a1 = a2 := congr_arg Prod.snd hL
        subst he; subst ha; rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
        have hC : (Sum.inr (r e1), a1') = (Sum.inl (l e2), a2) := hidx_inj (c2r_injective hEq.1)
        exact absurd (congr_arg Prod.fst hC) (by simp)
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
        have hC : (Sum.inl (l e1), a1) = (Sum.inr (r e2), a2') := hidx_inj (c2r_injective hEq.1)
        exact absurd (congr_arg Prod.fst hC) (by simp)
      · simp only [↓reduceIte, Prod.mk.injEq] at hEq
        have hL : (Sum.inl (l e1), a1) = (Sum.inl (l e2), a2) := hidx_inj (c2r_injective hEq.1)
        have hR : (Sum.inr (r e1), a1') = (Sum.inr (r e2), a2') := hidx_inj (c2r_injective hEq.2)
        have hl : l e1 = l e2 := Sum.inl.inj (congr_arg Prod.fst hL)
        have hr : r e1 = r e2 := Sum.inr.inj (congr_arg Prod.fst hR)
        have he : e1 = e2 := hsimple (Prod.ext hl hr)
        have ha : a1 = a2 := congr_arg Prod.snd hL
        subst he; subst ha; rfl
    have hDom_card : Dom.card = Fintype.card E * (q - 1) * q ^ (Fintype.card E - 1) := by
      have hsplit : Dom.card = ∑ e : E,
          ((Finset.univ : Finset (E → Fin q)).filter fun a => (a e).val + 1 < q).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
      rw [hsplit]
      have hconst : ∀ e : E,
          ((Finset.univ : Finset (E → Fin q)).filter fun a => (a e).val + 1 < q).card =
            (q - 1) * q ^ (Fintype.card E - 1) := by
        intro e
        let equiv : (E → Fin q) ≃ Fin q × ({x : E // x ≠ e} → Fin q) :=
          { toFun := fun a => (a e, fun x => a x.1)
            invFun := fun p x => if h : x = e then p.1 else p.2 ⟨x, h⟩
            left_inv := fun a => by ext x; by_cases h : x = e <;> simp [h]
            right_inv := fun ⟨v, g⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by simp [hx]) }
        have h1 : ((Finset.univ : Finset (E → Fin q)).filter fun a => (a e).val + 1 < q).card =
            ((Finset.univ : Finset (Fin q)).filter fun v => v.val + 1 < q).card *
              Fintype.card ({x : E // x ≠ e} → Fin q) := by
          rw [← Finset.card_univ, ← Finset.card_product]
          apply Finset.card_bij (fun a _ => equiv a)
          · intro a ha
            rw [Finset.mem_filter] at ha
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩, Finset.mem_univ _⟩
          · intro a1 _ a2 _ h; exact equiv.injective h
          · intro p hp
            refine ⟨equiv.symm p, ?_, equiv.apply_symm_apply p⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hpe : (equiv.symm p) e = p.1 := by simp [equiv]
            rw [hpe]
            exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        rw [h1, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        congr 1
        have h2 : ((Finset.univ : Finset (Fin q)).filter fun v => v.val + 1 < q) =
            Finset.univ.erase ⟨q - 1, by omega⟩ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            Fin.ext_iff, Fin.val_mk]
          have := v.isLt
          constructor <;> intro h' <;> omega
        rw [h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl fun e _ => hconst e, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      ring
    calc 2 * Fintype.card E * (q - 1) * q ^ (Fintype.card E - 1)
        = S.card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, hDom_card]; ring
      _ = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ ((PR ×ˢ PR).filter fun uv => dist uv.1 uv.2 = 1).card := Finset.card_le_card hS_sub


/-! ### 4. Parametric middle-levels graph `(d, d + 1)` over `Fin (2 * d + 1)` and base-5 digits -/

private abbrev MLL (d : ℕ) := {s : Finset (Fin (2 * d + 1)) // s.card = d}
private abbrev MLR (d : ℕ) := {s : Finset (Fin (2 * d + 1)) // s.card = d + 1}
private abbrev MLE (d : ℕ) := {p : MLL d × MLR d // p.1.1 ⊆ p.2.1}

private lemma card_MLL_eq_MLR (d : ℕ) : Fintype.card (MLL d) = Fintype.card (MLR d) := by
  refine Fintype.card_congr ?_
  exact
    { toFun := fun s => ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega⟩
      invFun := fun t => ⟨t.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, t.2]; omega⟩
      left_inv := fun s => by ext1; exact compl_compl s.1
      right_inv := fun t => by ext1; exact compl_compl t.1 }

private lemma card_MLE_eq (d : ℕ) : Fintype.card (MLE d) = (d + 1) * Fintype.card (MLL d) := by
  classical
  have h1 : Fintype.card (MLE d) =
      ∑ s : MLL d, (Finset.univ.filter fun t : MLR d => s.1 ⊆ t.1).card := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => (Finset.card_filter _ _).symm
  rw [h1]
  have hdeg : ∀ s : MLL d, (Finset.univ.filter fun t : MLR d => s.1 ⊆ t.1).card = d + 1 := by
    intro s
    have hcompl : s.1ᶜ.card = d + 1 := by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega
    refine Eq.trans ?_ hcompl
    apply Finset.card_bij (fun t _ => (t.1 \ s.1).min' (by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have := Finset.card_le_card hsub
      rw [s.2, t.2] at this; omega))
    · intro t ht
      have hmem := Finset.min'_mem (t.1 \ s.1) (by
        rw [Finset.sdiff_nonempty]; intro hsub; have := Finset.card_le_card hsub
        rw [s.2, t.2] at this; omega)
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hmem).2
    · intro t1 ht1 t2 ht2 hEq
      have hst1 : s.1 ⊆ t1.1 := (Finset.mem_filter.mp ht1).2
      have hst2 : s.1 ⊆ t2.1 := (Finset.mem_filter.mp ht2).2
      have hc1 : (t1.1 \ s.1).card = 1 := by rw [Finset.card_sdiff_of_subset hst1, t1.2, s.2]; omega
      have hc2 : (t2.1 \ s.1).card = 1 := by rw [Finset.card_sdiff_of_subset hst2, t2.2, s.2]; omega
      rcases Finset.card_eq_one.mp hc1 with ⟨x1, hx1⟩
      rcases Finset.card_eq_one.mp hc2 with ⟨x2, hx2⟩
      have hm1 : (t1.1 \ s.1).min' (by rw [hx1]; exact Finset.singleton_nonempty _) = x1 := by simp [hx1]
      have hm2 : (t2.1 \ s.1).min' (by rw [hx2]; exact Finset.singleton_nonempty _) = x2 := by simp [hx2]
      rw [hm1, hm2] at hEq
      ext1
      rw [← Finset.sdiff_union_of_subset hst1, ← Finset.sdiff_union_of_subset hst2, hx1, hx2, hEq]
    · intro x hx
      have hxns : x ∉ s.1 := Finset.mem_compl.mp hx
      let t : MLR d := ⟨insert x s.1, by rw [Finset.card_insert_of_notMem hxns, s.2]⟩
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert x s.1⟩, ?_⟩
      have hdiff : t.1 \ s.1 = {x} := by
        ext y; simp [t, hxns]
      simp [hdiff]
  rw [Finset.sum_congr rfl fun s _ => hdeg s, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private lemma nonempty_MLL (d : ℕ) : Nonempty (MLL d) := by
  let f : Fin d ↪ Fin (2 * d + 1) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
  refine ⟨⟨Finset.univ.map f, ?_⟩⟩
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma nonempty_MLR (d : ℕ) : Nonempty (MLR d) := by
  let f : Fin (d + 1) ↪ Fin (2 * d + 1) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
  refine ⟨⟨Finset.univ.map f, ?_⟩⟩
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_MLL_pos (d : ℕ) : 0 < Fintype.card (MLL d) := by
  haveI := nonempty_MLL d
  exact Fintype.card_pos

private lemma card_MLE_pos (d : ℕ) : 0 < Fintype.card (MLE d) := by
  rw [card_MLE_eq d]
  exact Nat.mul_pos (by omega) (card_MLL_pos d)

private def digitX {N : ℕ} (s : Finset (Fin N)) : ℝ := ∑ j ∈ s, (5 : ℝ) ^ j.val
private def digitT {N : ℕ} (s : Finset (Fin N)) : ℝ := 1 + ∑ j ∈ s, (25 : ℝ) ^ j.val

private lemma digitT_pos {N : ℕ} (s : Finset (Fin N)) : 0 < digitT s := by
  unfold digitT
  have : 0 ≤ ∑ j ∈ s, (25 : ℝ) ^ j.val := Finset.sum_nonneg fun _ _ => by positivity
  linarith

private lemma digit_edge {d : ℕ} (e : MLE d) :
    digitT e.1.2.1 - digitT e.1.1.1 = (digitX e.1.2.1 - digitX e.1.1.1) ^ 2 ∧
    0 < digitX e.1.2.1 - digitX e.1.1.1 := by
  have hst : e.1.1.1 ⊆ e.1.2.1 := e.2
  have hcard : (e.1.2.1 \ e.1.1.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset hst, e.1.2.2, e.1.1.2]; omega
  rcases Finset.card_eq_one.mp hcard with ⟨j, hj⟩
  have hjns : j ∉ e.1.1.1 := (Finset.mem_sdiff.mp (by rw [hj]; exact Finset.mem_singleton_self j)).2
  have ht : e.1.2.1 = insert j e.1.1.1 := by
    rw [← Finset.sdiff_union_of_subset hst, hj, Finset.singleton_union]
  have hX : digitX e.1.2.1 - digitX e.1.1.1 = (5 : ℝ) ^ j.val := by
    simp only [digitX, ht, Finset.sum_insert hjns]; ring
  have hT : digitT e.1.2.1 - digitT e.1.1.1 = (25 : ℝ) ^ j.val := by
    simp only [digitT, ht, Finset.sum_insert hjns]; ring
  rw [hX, hT]
  refine ⟨?_, by positivity⟩
  have : (25 : ℝ) = (5 : ℝ) ^ 2 := by norm_num
  rw [this, ← pow_mul, ← pow_mul, mul_comm]

private lemma digit_bounds {N : ℕ} {s t : Finset (Fin N)} (hne : s ≠ t) :
    digitX s ≠ digitX t ∧ digitT s ≠ digitT t ∧
    |digitT t - digitT s| < (50 / 27 : ℝ) * (digitX t - digitX s) ^ 2 := by
  classical
  let D := symmDiff s t
  have hDne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hne (symmDiff_eq_bot.mp h)
  let h := D.max' hDne
  have hhD : h ∈ D := Finset.max'_mem D hDne
  have hle_max : ∀ j ∈ D, j ≤ h := fun j hj => Finset.le_max' D j hj
  have hsum_diff : ∀ (f : Fin N → ℝ),
      (∑ j ∈ t, f j) - (∑ j ∈ s, f j) =
        (∑ j ∈ t \ s, f j) - (∑ j ∈ s \ t, f j) := by
    intro f
    have h1 : (∑ j ∈ t \ s, f j) + (∑ j ∈ t ∩ s, f j) = ∑ j ∈ t, f j := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter t s), Finset.sdiff_union_inter]
    have h2 : (∑ j ∈ s \ t, f j) + (∑ j ∈ s ∩ t, f j) = ∑ j ∈ s, f j := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at h2
    linarith
  have h_abs_split : ∀ (b : ℝ), 1 < b →
      let M := b ^ h.val
      let rem := (M - 1) / (b - 1)
      M - rem ≤ |(∑ j ∈ t, b ^ j.val) - (∑ j ∈ s, b ^ j.val)| ∧
      |(∑ j ∈ t, b ^ j.val) - (∑ j ∈ s, b ^ j.val)| ≤ M + rem := by
    intro b hb M rem
    have hb0 : 0 < b := by linarith
    have hgeom : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < h), b ^ j.val ≤ rem := by
      have hsub : (Finset.univ.filter (fun j : Fin N => j < h)).image Fin.val ⊆ Finset.range h.val := by
        intro k hk
        rw [Finset.mem_image] at hk
        rcases hk with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < h), b ^ j.val =
          ∑ k ∈ (Finset.univ.filter (fun j : Fin N => j < h)).image Fin.val, b ^ k := by
        rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext hxy)]
      rw [hsum_eq]
      calc ∑ k ∈ (Finset.univ.filter (fun j : Fin N => j < h)).image Fin.val, b ^ k
          ≤ ∑ k ∈ Finset.range h.val, b ^ k := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (b ^ h.val - 1) / (b - 1) := geom_sum_eq (ne_of_gt hb) h.val
    have hrest_le : |∑ j ∈ (t \ s).erase h, b ^ j.val - ∑ j ∈ (s \ t).erase h, b ^ j.val| ≤ rem := by
      have hdisj : Disjoint ((t \ s).erase h) ((s \ t).erase h) :=
        ((Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      have hunion_sub : ((t \ s).erase h) ∪ ((s \ t).erase h) ⊆
          Finset.univ.filter (fun j : Fin N => j < h) := by
        intro j hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_union] at hj
        have hjne : j ≠ h := by rcases hj with hj | hj <;> exact (Finset.mem_erase.mp hj).1
        have hjD : j ∈ D := by
          rcases hj with hj | hj
          · exact Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2))
          · exact Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2))
        exact lt_of_le_of_ne (hle_max j hjD) hjne
      have ha0 : 0 ≤ ∑ j ∈ (t \ s).erase h, b ^ j.val := Finset.sum_nonneg fun _ _ => by positivity
      have hb0' : 0 ≤ ∑ j ∈ (s \ t).erase h, b ^ j.val := Finset.sum_nonneg fun _ _ => by positivity
      calc |∑ j ∈ (t \ s).erase h, b ^ j.val - ∑ j ∈ (s \ t).erase h, b ^ j.val|
          ≤ (∑ j ∈ (t \ s).erase h, b ^ j.val) + (∑ j ∈ (s \ t).erase h, b ^ j.val) := by
            rw [abs_le]; constructor <;> linarith
        _ = ∑ j ∈ ((t \ s).erase h) ∪ ((s \ t).erase h), b ^ j.val :=
            (Finset.sum_union hdisj).symm
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < h), b ^ j.val :=
            Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun _ _ _ => by positivity)
        _ ≤ rem := hgeom
    rw [hsum_diff]
    rcases Finset.mem_symmDiff.mp hhD with ⟨hhs, hhnt⟩ | ⟨hht, hhns⟩
    · have h1 : h ∈ s \ t := Finset.mem_sdiff.mpr ⟨hhs, hhnt⟩
      have h2 : h ∉ t \ s := fun hm => hhnt (Finset.mem_sdiff.mp hm).1
      rw [← Finset.add_sum_erase _ _ h1, ← Finset.erase_eq_of_notMem h2]
      set R := (∑ j ∈ (t \ s).erase h, b ^ j.val) - (∑ j ∈ (s \ t).erase h, b ^ j.val)
      have heq : (∑ j ∈ (t \ s).erase h, b ^ j.val) - (M + ∑ j ∈ (s \ t).erase h, b ^ j.val) = R - M := by
        simp [R, M]; ring
      rw [heq]
      have hR := abs_le.mp hrest_le
      have hM0 : 0 ≤ M := by positivity
      constructor
      · have := neg_le_abs (R - M); linarith
      · rw [abs_le]; constructor <;> linarith
    · have h1 : h ∈ t \ s := Finset.mem_sdiff.mpr ⟨hht, hhns⟩
      have h2 : h ∉ s \ t := fun hm => hhns (Finset.mem_sdiff.mp hm).1
      rw [← Finset.add_sum_erase _ _ h1, ← Finset.erase_eq_of_notMem h2]
      set R := (∑ j ∈ (t \ s).erase h, b ^ j.val) - (∑ j ∈ (s \ t).erase h, b ^ j.val)
      have heq : (M + ∑ j ∈ (t \ s).erase h, b ^ j.val) - (∑ j ∈ (s \ t).erase h, b ^ j.val) = M + R := by
        simp [R, M]; ring
      rw [heq]
      have hR := abs_le.mp hrest_le
      have hM0 : 0 ≤ M := by positivity
      constructor
      · have := le_abs_self (M + R); linarith
      · rw [abs_le]; constructor <;> linarith
  have hX := h_abs_split 5 (by norm_num)
  have hT := h_abs_split 25 (by norm_num)
  have hXeq : digitX t - digitX s = (∑ j ∈ t, (5 : ℝ) ^ j.val) - (∑ j ∈ s, (5 : ℝ) ^ j.val) := rfl
  have hTeq : digitT t - digitT s = (∑ j ∈ t, (25 : ℝ) ^ j.val) - (∑ j ∈ s, (25 : ℝ) ^ j.val) := by
    simp only [digitT]; ring
  rw [← hXeq] at hX
  rw [← hTeq] at hT
  set M : ℝ := (5 : ℝ) ^ h.val
  have hMpos : 0 < M := by positivity
  have hM2 : (25 : ℝ) ^ h.val = M ^ 2 := by
    have : (25 : ℝ) = (5 : ℝ) ^ 2 := by norm_num
    rw [this, ← pow_mul, ← pow_mul, mul_comm]
  rw [hM2] at hT
  have hXlo : (3 / 4 : ℝ) * M < |digitX t - digitX s| := by linarith [hX.1]
  have hTlo : 0 < |digitT t - digitT s| := by nlinarith [hT.1]
  have hThi : |digitT t - digitT s| < (25 / 24 : ℝ) * M ^ 2 := by linarith [hT.2]
  refine ⟨?_, ?_, ?_⟩
  · intro heq; rw [heq, sub_self, abs_zero] at hXlo; linarith
  · intro heq; rw [heq, sub_self, abs_zero] at hTlo; linarith
  · have hXsq : (9 / 16 : ℝ) * M ^ 2 < (digitX t - digitX s) ^ 2 := by
      have : ((3 / 4 : ℝ) * M) ^ 2 < |digitX t - digitX s| ^ 2 := by nlinarith
      rw [sq_abs] at this
      nlinarith
    nlinarith

/-! ### 5. Seed points and exact unit-distance rotation corrections -/

/-! ### 5. Seed points and O(eps^3) rotation corrections -/

private noncomputable def Cval {N : ℕ} (s : Finset (Fin N)) : ℝ := (digitX s) ^ 2 + digitT s / 2
private noncomputable def Dval {N : ℕ} (s : Finset (Fin N)) : ℝ := -(digitX s) ^ 2 + digitT s / 2

private noncomputable def seedPt {d : ℕ} (ε : ℝ) : MLL d ⊕ MLR d → ℂ
  | .inl A => ((ε * digitX A.1 : ℝ) : ℂ) + ((-1 / 2 + ε ^ 2 * Cval A.1 : ℝ) : ℂ) * Complex.I
  | .inr B => ((-ε * digitX B.1 : ℝ) : ℂ) + ((1 / 2 + ε ^ 2 * Dval B.1 : ℝ) : ℂ) * Complex.I

private lemma seedPt_inl_re {d : ℕ} (ε : ℝ) (A : MLL d) : (seedPt ε (.inl A)).re = ε * digitX A.1 := by
  simp [seedPt]

private lemma seedPt_inl_im {d : ℕ} (ε : ℝ) (A : MLL d) : (seedPt ε (.inl A)).im = -1 / 2 + ε ^ 2 * Cval A.1 := by
  simp [seedPt]

private lemma seedPt_inr_re {d : ℕ} (ε : ℝ) (B : MLR d) : (seedPt ε (.inr B)).re = -ε * digitX B.1 := by
  simp [seedPt]

private lemma seedPt_inr_im {d : ℕ} (ε : ℝ) (B : MLR d) : (seedPt ε (.inr B)).im = 1 / 2 + ε ^ 2 * Dval B.1 := by
  simp [seedPt]

private lemma seed_edge_norm_sq {d : ℕ} (ε : ℝ) (e : MLE d) :
    ‖seedPt ε (.inr e.1.2) - seedPt ε (.inl e.1.1)‖ ^ 2 =
      1 + ε ^ 4 * (Dval e.1.2.1 - Cval e.1.1.1) ^ 2 := by
  have hedge := (digit_edge e).1
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, seedPt_inr_re, seedPt_inr_im, seedPt_inl_re, seedPt_inl_im, Cval, Dval]
  nlinarith

private noncomputable def corrW {d : ℕ} (e : MLE d) (ε : ℝ) : ℂ :=
  let A := e.1.1.1
  let B := e.1.2.1
  let Z := conj (seedPt ε (.inl e.1.1)) * seedPt ε (.inr e.1.2)
  let ξ := Z.re
  let τ := (digitX A - digitX B) / 2 + ε ^ 2 * (digitX A * Dval B + digitX B * Cval A)
  let M := Dval B - Cval A
  let F := τ ^ 2 - ε ^ 2 * M ^ 2 * ξ - (1 / 4) * ε ^ 6 * M ^ 4
  (((ξ + ε ^ 4 * M ^ 2 / 2 : ℝ) : ℂ) + ((-ε * Real.sqrt F : ℝ) : ℂ) * Complex.I) / Z

private lemma seed_exists_good_eps (d q : ℕ) (hq : 2 ≤ q) :
    ∃ ε > 0,
      (∀ i, seedPt ε i ≠ 0) ∧
      (∀ i, ‖seedPt ε i‖ < 1) ∧
      (Function.Injective fun i => ‖seedPt ε i‖) ∧
      (∀ e, ‖corrW e ε‖ = 1) ∧
      (∀ e, ‖seedPt ε (.inl e.1.1) - seedPt ε (.inr e.1.2) * corrW e ε‖ = 1) ∧
      (∀ e, (conj (seedPt ε (.inl e.1.1)) * seedPt ε (.inr e.1.2) * corrW e ε).im < 0) ∧
      (∀ i j, i ≠ j → Hh (seedPt ε i) (seedPt ε j) < -2 * ((((q : ℝ) - 1) * ∑ e : MLE d, ‖corrW e ε - 1‖))) := by
  classical
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  -- Helper: a * ε^2 + b * ε^4 < -c * ε^2 eventually when a < -c
  have hpoly_neg : ∀ (a b c : ℝ), a < -c →
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), a * ε ^ 2 + b * ε ^ 4 < -c * ε ^ 2 := by
    intro a b c hab
    have hcont : Continuous (fun ε : ℝ => a + b * ε ^ 2 + c) := by fun_prop
    have h0 : a + b * (0 : ℝ) ^ 2 + c < 0 := by linarith
    filter_upwards [eventually_nhdsWithin_of_forall (fun _ hx => hx),
      nhdsWithin_le_nhds (hcont.continuousAt.eventually (Iio_mem_nhds h0))] with ε hpos hlt
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hpos
    nlinarith
  have hHh_pair : ∀ i j : MLL d ⊕ MLR d, i ≠ j →
      ∃ c > 0, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Hh (seedPt ε i) (seedPt ε j) < -c * ε ^ 2 := by
    intro i j hij
    cases i with
    | inl A =>
      cases j with
      | inl A' =>
        have hne : A.1 ≠ A'.1 := fun h => hij (by congr 1; exact Subtype.ext h)
        have hdb := digit_bounds hne
        have hpos : 0 < (digitX A'.1 - digitX A.1) ^ 2 / 27 := by
          have : digitX A'.1 - digitX A.1 ≠ 0 := sub_ne_zero.mpr hdb.1.symm; positivity
        refine ⟨(digitX A'.1 - digitX A.1) ^ 2 / 27, hpos, ?_⟩
        have hcoeff : -((digitX A'.1 - digitX A.1) ^ 2 / 2) - (digitT A'.1 - digitT A.1) / 4 <
            -((digitX A'.1 - digitX A.1) ^ 2 / 27) := by linarith [(abs_lt.mp hdb.2.2).1]
        filter_upwards [hpoly_neg _ (Cval A.1 * (Cval A'.1 - Cval A.1)) _ hcoeff] with ε hε
        have hexp : Hh (seedPt ε (.inl A)) (seedPt ε (.inl A')) =
            (-((digitX A'.1 - digitX A.1) ^ 2 / 2) - (digitT A'.1 - digitT A.1) / 4) * ε ^ 2 +
            (Cval A.1 * (Cval A'.1 - Cval A.1)) * ε ^ 4 := by
          simp only [Hh, seedPt_inl_re, seedPt_inl_im, Cval]; ring
        linarith
      | inr B =>
        refine ⟨1 / 4, by norm_num, ?_⟩
        have hcont : Continuous (fun ε : ℝ => Hh (seedPt ε (.inl A)) (seedPt ε (.inr B)) + (1 / 4) * ε ^ 2) := by
          unfold Hh seedPt; fun_prop
        have h0 : Hh (seedPt 0 (.inl A)) (seedPt 0 (.inr B)) + (1 / 4) * (0 : ℝ) ^ 2 < 0 := by
          simp [Hh, seedPt]; norm_num
        filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.eventually (Iio_mem_nhds h0))] with ε hε
        linarith
    | inr B =>
      cases j with
      | inl A =>
        refine ⟨1 / 4, by norm_num, ?_⟩
        have hcont : Continuous (fun ε : ℝ => Hh (seedPt ε (.inr B)) (seedPt ε (.inl A)) + (1 / 4) * ε ^ 2) := by
          unfold Hh seedPt; fun_prop
        have h0 : Hh (seedPt 0 (.inr B)) (seedPt 0 (.inl A)) + (1 / 4) * (0 : ℝ) ^ 2 < 0 := by
          simp [Hh, seedPt]; norm_num
        filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.eventually (Iio_mem_nhds h0))] with ε hε
        linarith
      | inr B' =>
        have hne : B.1 ≠ B'.1 := fun h => hij (by congr 1; exact Subtype.ext h)
        have hdb := digit_bounds hne
        have hpos : 0 < (digitX B'.1 - digitX B.1) ^ 2 / 27 := by
          have : digitX B'.1 - digitX B.1 ≠ 0 := sub_ne_zero.mpr hdb.1.symm; positivity
        refine ⟨(digitX B'.1 - digitX B.1) ^ 2 / 27, hpos, ?_⟩
        have hcoeff : -((digitX B'.1 - digitX B.1) ^ 2 / 2) + (digitT B'.1 - digitT B.1) / 4 <
            -((digitX B'.1 - digitX B.1) ^ 2 / 27) := by linarith [(abs_lt.mp hdb.2.2).2]
        filter_upwards [hpoly_neg _ (Dval B.1 * (Dval B'.1 - Dval B.1)) _ hcoeff] with ε hε
        have hexp : Hh (seedPt ε (.inr B)) (seedPt ε (.inr B')) =
            (-((digitX B'.1 - digitX B.1) ^ 2 / 2) + (digitT B'.1 - digitT B.1) / 4) * ε ^ 2 +
            (Dval B.1 * (Dval B'.1 - Dval B.1)) * ε ^ 4 := by
          simp only [Hh, seedPt_inr_re, seedPt_inr_im, Dval]; ring
        linarith
  choose cfun hcpos hcev using hHh_pair
  obtain ⟨cmin, hcmin_pos, hcmin_le⟩ :
      ∃ cmin > 0, ∀ (i j : MLL d ⊕ MLR d) (h : i ≠ j), cmin ≤ cfun i j h := by
    haveI : Nonempty (MLL d ⊕ MLR d) := ⟨Sum.inl (nonempty_MLL d).some⟩
    let f : (MLL d ⊕ MLR d) × (MLL d ⊕ MLR d) → ℝ := fun p => if h : p.1 ≠ p.2 then cfun p.1 p.2 h else 1
    refine ⟨Finset.univ.inf' Finset.univ_nonempty f, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]; intro p _
      dsimp only [f]; split_ifs with h
      · exact hcpos p.1 p.2 h
      · norm_num
    · intro i j hij
      have := Finset.inf'_le f (Finset.mem_univ (i, j))
      simpa only [f, hij, ↓reduceDIte] using this
  have hHh_all : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ i j, i ≠ j → Hh (seedPt ε i) (seedPt ε j) < -cmin * ε ^ 2 := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · have hle : cmin ≤ cfun i j hij := hcmin_le i j hij
      filter_upwards [hcev i j hij] with ε hε _
      nlinarith [sq_nonneg ε]
  have hnorm_bounds : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∀ i, seedPt ε i ≠ 0) ∧ (∀ i, ‖seedPt ε i‖ < 1) := by
    rw [Filter.eventually_and, Filter.eventually_all, Filter.eventually_all]
    constructor
    · intro i
      have hcont : Continuous (fun ε : ℝ => ‖seedPt ε i‖) := by cases i <;> unfold seedPt <;> fun_prop
      have h0 : 0 < ‖seedPt 0 i‖ := by cases i <;> simp [seedPt, Complex.norm_def, Complex.normSq_apply]
      filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.eventually (Ioi_mem_nhds h0))] with ε hε
      exact norm_pos_iff.mp hε
    · intro i
      have hcont : Continuous (fun ε : ℝ => ‖seedPt ε i‖) := by cases i <;> unfold seedPt <;> fun_prop
      have h0 : ‖seedPt 0 i‖ < 1 := by
        cases i <;> simp [seedPt, Complex.norm_def, Complex.normSq_apply] <;> norm_num
        all_goals (have h4 : Real.sqrt 4 = 2 := by norm_num; rw [h4]; norm_num)
      exact nhdsWithin_le_nhds (hcont.continuousAt.eventually (Iio_mem_nhds h0))
  have hnorm_inj : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Function.Injective (fun i => ‖seedPt ε i‖) := by
    have hpair : ∀ (i j : MLL d ⊕ MLR d), i ≠ j → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖seedPt ε i‖ ^ 2 ≠ ‖seedPt ε j‖ ^ 2 := by
      intro i j hij
      have hsqL : ∀ (A : MLL d) (ε : ℝ),
          ‖seedPt ε (.inl A)‖ ^ 2 = 1 / 4 - ε ^ 2 * digitT A.1 / 2 + ε ^ 4 * (Cval A.1) ^ 2 := by
        intro A ε; rw [Complex.sq_norm, Complex.normSq_apply]; simp only [seedPt_inl_re, seedPt_inl_im, Cval]; ring
      have hsqR : ∀ (B : MLR d) (ε : ℝ),
          ‖seedPt ε (.inr B)‖ ^ 2 = 1 / 4 + ε ^ 2 * digitT B.1 / 2 + ε ^ 4 * (Dval B.1) ^ 2 := by
        intro B ε; rw [Complex.sq_norm, Complex.normSq_apply]; simp only [seedPt_inr_re, seedPt_inr_im, Dval]; ring
      have hnz : ∀ (a b : ℝ), a ≠ 0 →
          ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), a * ε ^ 2 + b * ε ^ 4 ≠ 0 := by
        intro a b ha
        have hcont : Continuous (fun ε : ℝ => a + b * ε ^ 2) := by fun_prop
        have h0 : a + b * (0 : ℝ) ^ 2 ≠ 0 := by simpa using ha
        filter_upwards [eventually_nhdsWithin_of_forall (fun _ hx => hx),
          nhdsWithin_le_nhds (hcont.continuousAt.eventually (isOpen_ne.mem_nhds h0))] with ε hpos hne
        have hε2 : ε ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hpos)
        have : a * ε ^ 2 + b * ε ^ 4 = (a + b * ε ^ 2) * ε ^ 2 := by ring
        rw [this]; exact mul_ne_zero hne hε2
      cases i with
      | inl A =>
        cases j with
        | inl A' =>
          have hne : A.1 ≠ A'.1 := fun h => hij (by congr 1; exact Subtype.ext h)
          have ha : (digitT A'.1 - digitT A.1) / 2 ≠ 0 := by
            have := (digit_bounds hne).2.1; intro h; apply this; linarith
          filter_upwards [hnz _ ((Cval A.1) ^ 2 - (Cval A'.1) ^ 2) ha] with ε hε heq
          rw [hsqL A, hsqL A'] at heq; apply hε; linarith
        | inr B =>
          have ha : -(digitT A.1 + digitT B.1) / 2 ≠ 0 := by
            have := digitT_pos A.1; have := digitT_pos B.1; linarith
          filter_upwards [hnz _ ((Cval A.1) ^ 2 - (Dval B.1) ^ 2) ha] with ε hε heq
          rw [hsqL A, hsqR B] at heq; apply hε; linarith
      | inr B =>
        cases j with
        | inl A =>
          have ha : (digitT B.1 + digitT A.1) / 2 ≠ 0 := by
            have := digitT_pos A.1; have := digitT_pos B.1; linarith
          filter_upwards [hnz _ ((Dval B.1) ^ 2 - (Cval A.1) ^ 2) ha] with ε hε heq
          rw [hsqR B, hsqL A] at heq; apply hε; linarith
        | inr B' =>
          have hne : B.1 ≠ B'.1 := fun h => hij (by congr 1; exact Subtype.ext h)
          have ha : (digitT B.1 - digitT B'.1) / 2 ≠ 0 := by
            have := (digit_bounds hne).2.1; intro h; apply this; linarith
          filter_upwards [hnz _ ((Dval B.1) ^ 2 - (Dval B'.1) ^ 2) ha] with ε hε heq
          rw [hsqR B, hsqR B'] at heq; apply hε; linarith
    have hfin : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ i j, i ≠ j → ‖seedPt ε i‖ ^ 2 ≠ ‖seedPt ε j‖ ^ 2 := by
      rw [Filter.eventually_all]; intro i
      rw [Filter.eventually_all]; intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h => absurd hij h
      · filter_upwards [hpair i j hij] with ε hε _; exact hε
    filter_upwards [hfin] with ε hε i j hij
    by_contra hne
    exact hε i j hne (by rw [hij])
  -- Properties of corrW e ε for each edge e
  have hcorr_edge : ∀ e : MLE d, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖corrW e ε‖ = 1 ∧
      ‖seedPt ε (.inl e.1.1) - seedPt ε (.inr e.1.2) * corrW e ε‖ = 1 ∧
      (conj (seedPt ε (.inl e.1.1)) * seedPt ε (.inr e.1.2) * corrW e ε).im < 0 ∧
      ‖corrW e ε - 1‖ < (cmin / (2 * ((q : ℝ) - 1) * (Fintype.card (MLE d) : ℝ))) * ε ^ 2 := by
    intro e
    let A := e.1.1.1
    let B := e.1.2.1
    let M := Dval B - Cval A
    let Zf : ℝ → ℂ := fun ε => conj (seedPt ε (.inl e.1.1)) * seedPt ε (.inr e.1.2)
    let τf : ℝ → ℝ := fun ε => (digitX A - digitX B) / 2 + ε ^ 2 * (digitX A * Dval B + digitX B * Cval A)
    let Ff : ℝ → ℝ := fun ε => (τf ε) ^ 2 - ε ^ 2 * M ^ 2 * (Zf ε).re - (1 / 4) * ε ^ 6 * M ^ 4
    have hZim : ∀ ε, (Zf ε).im = ε * τf ε := by
      intro ε; simp only [Zf, τf, Complex.mul_im, Complex.conj_re, Complex.conj_im, seedPt_inl_re, seedPt_inl_im, seedPt_inr_re, seedPt_inr_im]; ring
    have hZ0 : Zf 0 = (-1 / 4 : ℂ) := by
      apply Complex.ext <;> simp [Zf, seedPt] <;> norm_num
    have hτ0 : τf 0 < 0 := by
      have := (digit_edge e).2; simp only [τf]; linarith
    have hF0 : 0 < Ff 0 := by
      simp only [Ff]; nlinarith
    have hZcont : Continuous Zf := by unfold Zf seedPt; fun_prop
    have hτcont : Continuous τf := by unfold τf; fun_prop
    have hFcont : Continuous Ff := by unfold Ff τf Zf seedPt; fun_prop
    have hZne : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), Zf ε ≠ 0 := by
      refine nhdsWithin_le_nhds (hZcont.continuousAt.eventually (isOpen_ne.mem_nhds ?_))
      rw [hZ0]; norm_num
    have hFpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < Ff ε :=
      nhdsWithin_le_nhds (hFcont.continuousAt.eventually (Ioi_mem_nhds hF0))
    have hτneg : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), τf ε < 0 :=
      nhdsWithin_le_nhds (hτcont.continuousAt.eventually (Iio_mem_nhds hτ0))
    -- Bound on ‖corrW e ε - 1‖ / ε^2 → 0
    let g : ℝ → ℂ := fun ε =>
      (((ε * M ^ 2 / 2 : ℝ) : ℂ) +
        ((-((-M ^ 2 * (Zf ε).re - (1 / 4) * ε ^ 4 * M ^ 4) / (Real.sqrt (Ff ε) - τf ε)) : ℝ) : ℂ) * Complex.I) / Zf ε
    have hg_cont : ContinuousAt g 0 := by
      have hden1 : Real.sqrt (Ff 0) - τf 0 ≠ 0 := by
        have : 0 < Real.sqrt (Ff 0) := Real.sqrt_pos.mpr hF0
        linarith
      have hden2 : Zf 0 ≠ 0 := by rw [hZ0]; norm_num
      unfold g
      fun_prop (disch := assumption)
    have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ε * ‖g ε‖ < (cmin / (2 * ((q : ℝ) - 1) * (Fintype.card (MLE d) : ℝ))) := by
      have hcont_m : ContinuousAt (fun ε : ℝ => ε * ‖g ε‖) 0 := continuousAt_id.mul hg_cont.norm
      have hval0 : (0 : ℝ) * ‖g 0‖ < (cmin / (2 * ((q : ℝ) - 1) * (Fintype.card (MLE d) : ℝ))) := by
        rw [zero_mul]
        have hcardpos : (0 : ℝ) < (Fintype.card (MLE d) : ℝ) := by exact_mod_cast (card_MLE_pos d)
        positivity
      exact nhdsWithin_le_nhds (hcont_m.eventually (Iio_mem_nhds hval0))
    filter_upwards [eventually_nhdsWithin_of_forall (fun _ hx => hx),
      hZne, hFpos, hτneg, hsmall] with ε hεpos hZ hF hτ hsm
    let numC : ℂ := (((Zf ε).re + ε ^ 4 * M ^ 2 / 2 : ℝ) : ℂ) + ((-ε * Real.sqrt (Ff ε) : ℝ) : ℂ) * Complex.I
    have hnum_re : numC.re = (Zf ε).re + ε ^ 4 * M ^ 2 / 2 := by simp [numC]
    have hnum_im : numC.im = -ε * Real.sqrt (Ff ε) := by simp [numC]
    have hcorr_def : corrW e ε = numC / Zf ε := rfl
    have hnum_sq : ‖numC‖ ^ 2 = ‖Zf ε‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply, hnum_re, hnum_im, hZim]
      have hsqF : Real.sqrt (Ff ε) ^ 2 = Ff ε := Real.sq_sqrt (le_of_lt hF)
      have : (-ε * Real.sqrt (Ff ε)) * (-ε * Real.sqrt (Ff ε)) = ε ^ 2 * Real.sqrt (Ff ε) ^ 2 := by ring
      rw [this, hsqF]
      simp only [Ff]; ring
    have hw_norm : ‖corrW e ε‖ = 1 := by
      rw [hcorr_def, norm_div]
      have hnum_eq : ‖numC‖ = ‖Zf ε‖ := by nlinarith [norm_nonneg (Zf ε), norm_nonneg numC]
      rw [hnum_eq, div_self (norm_ne_zero_iff.mpr hZ)]
    have hZw : Zf ε * corrW e ε = numC := by
      rw [hcorr_def, mul_div_cancel₀ _ hZ]
    refine ⟨hw_norm, ?_, ?_, ?_⟩
    · have hsq : ‖seedPt ε (.inl e.1.1) - seedPt ε (.inr e.1.2) * corrW e ε‖ ^ 2 = 1 := by
        have h1 : ‖seedPt ε (.inl e.1.1) - seedPt ε (.inr e.1.2) * corrW e ε‖ ^ 2 =
            ‖seedPt ε (.inl e.1.1)‖ ^ 2 + ‖seedPt ε (.inr e.1.2)‖ ^ 2 - 2 * (Zf ε * corrW e ε).re := by
          have hw2 : (corrW e ε).re ^ 2 + (corrW e ε).im ^ 2 = 1 := by
            have := Complex.sq_norm (corrW e ε); rw [hw_norm, one_pow, Complex.normSq_apply] at this; linarith
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Zf]
          nlinarith
        have h2 : ‖seedPt ε (.inr e.1.2) - seedPt ε (.inl e.1.1)‖ ^ 2 =
            ‖seedPt ε (.inl e.1.1)‖ ^ 2 + ‖seedPt ε (.inr e.1.2)‖ ^ 2 - 2 * (Zf ε).re := by
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.conj_re, Complex.conj_im, Zf]
          ring
        have h3 := seed_edge_norm_sq ε e
        rw [hZw, hnum_re] at h1
        linarith
      nlinarith [norm_nonneg (seedPt ε (.inl e.1.1) - seedPt ε (.inr e.1.2) * corrW e ε)]
    · change (Zf ε * corrW e ε).im < 0
      rw [hZw, hnum_im]
      have hε' : 0 < ε := hεpos
      have : 0 < Real.sqrt (Ff ε) := Real.sqrt_pos.mpr hF
      nlinarith
    · have hden_pos : 0 < Real.sqrt (Ff ε) - τf ε := by
        have : 0 < Real.sqrt (Ff ε) := Real.sqrt_pos.mpr hF; linarith
      have hdiff_eq : corrW e ε - 1 = ((ε ^ 3 : ℝ) : ℂ) * g ε := by
        rw [hcorr_def, div_sub_one hZ]
        have hnum : numC - Zf ε =
            ((ε ^ 3 : ℝ) : ℂ) * (((ε * M ^ 2 / 2 : ℝ) : ℂ) +
              ((-((-M ^ 2 * (Zf ε).re - (1 / 4) * ε ^ 4 * M ^ 4) / (Real.sqrt (Ff ε) - τf ε)) : ℝ) : ℂ) * Complex.I) := by
          apply Complex.ext
          · simp [hnum_re]; ring
          · simp only [Complex.sub_im, hnum_im, hZim, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
              zero_mul, add_zero, zero_add, sub_zero]
            have hsqF : Real.sqrt (Ff ε) ^ 2 = Ff ε := Real.sq_sqrt (le_of_lt hF)
            have hrat : Real.sqrt (Ff ε) + τf ε =
                ε ^ 2 * (-M ^ 2 * (Zf ε).re - (1 / 4) * ε ^ 4 * M ^ 4) / (Real.sqrt (Ff ε) - τf ε) := by
              rw [eq_div_iff (ne_of_gt hden_pos)]
              have : (Real.sqrt (Ff ε) + τf ε) * (Real.sqrt (Ff ε) - τf ε) = Real.sqrt (Ff ε) ^ 2 - (τf ε) ^ 2 := by ring
              rw [this, hsqF]; simp only [Ff]; ring
            have : -ε * Real.sqrt (Ff ε) - ε * τf ε = -ε * (Real.sqrt (Ff ε) + τf ε) := by ring
            rw [this, hrat]; ring
        rw [hnum, mul_div_assoc]
      rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hεpos 3)]
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hεpos
      have : ε ^ 3 * ‖g ε‖ = (ε * ‖g ε‖) * ε ^ 2 := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right hsm hε2
  have hall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ε ∧
      (∀ i, seedPt ε i ≠ 0) ∧
      (∀ i, ‖seedPt ε i‖ < 1) ∧
      Function.Injective (fun i => ‖seedPt ε i‖) ∧
      (∀ e, ‖corrW e ε‖ = 1) ∧
      (∀ e, ‖seedPt ε (.inl e.1.1) - seedPt ε (.inr e.1.2) * corrW e ε‖ = 1) ∧
      (∀ e, (conj (seedPt ε (.inl e.1.1)) * seedPt ε (.inr e.1.2) * corrW e ε).im < 0) ∧
      (∀ i j, i ≠ j → Hh (seedPt ε i) (seedPt ε j) < -2 * ((((q : ℝ) - 1) * ∑ e : MLE d, ‖corrW e ε - 1‖))) := by
    filter_upwards [eventually_nhdsWithin_of_forall (fun _ hx => hx),
      hnorm_bounds, hnorm_inj, hHh_all, Filter.eventually_all.mpr hcorr_edge] with
      ε hpos hnb hinj hHh hce
    refine ⟨hpos, hnb.1, hnb.2, hinj, fun e => (hce e).1, fun e => (hce e).2.1,
      fun e => (hce e).2.2.1, ?_⟩
    intro i j hij
    have hsum : ∑ e : MLE d, ‖corrW e ε - 1‖ < cmin / (2 * ((q : ℝ) - 1)) * ε ^ 2 := by
      have hne : (Finset.univ : Finset (MLE d)).Nonempty := by
        have : Nonempty (MLE d) := Fintype.card_pos_iff.mp (card_MLE_pos d)
        exact Finset.univ_nonempty
      calc ∑ e : MLE d, ‖corrW e ε - 1‖
          < ∑ _e : MLE d, (cmin / (2 * ((q : ℝ) - 1) * (Fintype.card (MLE d) : ℝ))) * ε ^ 2 :=
            Finset.sum_lt_sum_of_nonempty hne (fun e _ => (hce e).2.2.2)
        _ = (Fintype.card (MLE d) : ℝ) * ((cmin / (2 * ((q : ℝ) - 1) * (Fintype.card (MLE d) : ℝ))) * ε ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = cmin / (2 * ((q : ℝ) - 1)) * ε ^ 2 := by
            have hc : (Fintype.card (MLE d) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (card_MLE_pos d)
            have hqne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hqm1
            field_simp
    have hmul : 2 * (((q : ℝ) - 1) * ∑ e : MLE d, ‖corrW e ε - 1‖) < cmin * ε ^ 2 := by
      have h1 : (2 * ((q : ℝ) - 1)) * (∑ e : MLE d, ‖corrW e ε - 1‖) <
          (2 * ((q : ℝ) - 1)) * (cmin / (2 * ((q : ℝ) - 1)) * ε ^ 2) :=
        mul_lt_mul_of_pos_left hsum (by positivity)
      have h2 : (2 * ((q : ℝ) - 1)) * (cmin / (2 * ((q : ℝ) - 1)) * ε ^ 2) = cmin * ε ^ 2 := by
        have hqne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hqm1
        field_simp
      linarith
    have := hHh i j hij
    linarith
  haveI : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  exact hall.exists

/-! ### 6. Mixed derivative and radius separation -/

private noncomputable def cFun (r s : ℝ) : ℝ := (r ^ 2 + s ^ 2 - 1) / (2 * r * s)
private noncomputable def γFun (r s : ℝ) : ℝ := Real.arccos (cFun r s)

private lemma hasDerivAt_γFun_snd {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hc1 : -1 < cFun r s) (hc2 : cFun r s < 1) :
    HasDerivAt (fun s' => γFun r s')
      (-((1 - (cFun r s) ^ 2) ^ (-(1 / 2 : ℝ))) * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2))) s := by
  have hcs : HasDerivAt (fun s' => cFun r s') ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2)) s := by
    have hnum : HasDerivAt (fun s' => r ^ 2 + s' ^ 2 - 1) (2 * s) s := by
      have h1 := ((hasDerivAt_pow 2 s).const_add (r ^ 2)).sub_const 1
      simpa using h1
    have hden : HasDerivAt (fun s' => 2 * r * s') (2 * r) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * r)
    have hq := hnum.div hden (by positivity : 2 * r * s ≠ 0)
    exact hq.congr_deriv (by field_simp; ring)
  have harc : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - (cFun r s) ^ 2))) (cFun r s) :=
    Real.hasDerivAt_arccos (ne_of_gt hc1) (ne_of_lt hc2)
  have hcomp := harc.comp s hcs
  refine hcomp.congr_deriv ?_
  have h1c : 0 < 1 - (cFun r s) ^ 2 := by nlinarith
  rw [Real.rpow_neg (le_of_lt h1c), ← Real.sqrt_eq_rpow]
  ring

private lemma deriv_γFun_snd {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hc1 : -1 < cFun r s) (hc2 : cFun r s < 1) :
    deriv (fun s' => γFun r s') s =
      -(Real.sqrt (1 - (cFun r s) ^ 2))⁻¹ * ((s ^ 2 - r ^ 2 + 1) / (2 * r * s ^ 2)) := by
  rw [(hasDerivAt_γFun_snd hr hs hc1 hc2).deriv]
  have h1c : 0 < 1 - (cFun r s) ^ 2 := by nlinarith
  rw [Real.rpow_neg (le_of_lt h1c), ← Real.sqrt_eq_rpow]

private lemma hasDerivAt_mixed_γFun {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hc1 : -1 < cFun r s) (hc2 : cFun r s < 1) :
    HasDerivAt (fun r' => -(Real.sqrt (1 - (cFun r' s) ^ 2))⁻¹ * ((s ^ 2 - r' ^ 2 + 1) / (2 * r' * s ^ 2)))
      (1 / (r ^ 2 * s ^ 2 * (Real.sqrt (1 - (cFun r s) ^ 2)) ^ 3)) r := by
  have h1c : 0 < 1 - (cFun r s) ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - (cFun r s) ^ 2) := Real.sqrt_pos.mpr h1c
  have hcr : HasDerivAt (fun r' => cFun r' s) ((r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s)) r := by
    have hnum : HasDerivAt (fun r' => r' ^ 2 + s ^ 2 - 1) (2 * r) r := by
      have h1 := ((hasDerivAt_pow 2 r).add_const (s ^ 2)).sub_const 1
      simpa using h1
    have hden : HasDerivAt (fun r' => 2 * r' * s) (2 * s) r := by
      have h1 := ((hasDerivAt_id r).const_mul 2).mul_const s
      simpa using h1
    have hq := hnum.div hden (by positivity : 2 * r * s ≠ 0)
    exact hq.congr_deriv (by field_simp; ring)
  have hcs_r : HasDerivAt (fun r' => (s ^ 2 - r' ^ 2 + 1) / (2 * r' * s ^ 2))
      (-(r ^ 2 + s ^ 2 + 1) / (2 * r ^ 2 * s ^ 2)) r := by
    have hnum : HasDerivAt (fun r' => s ^ 2 - r' ^ 2 + 1) (-(2 * r)) r := by
      have h1 := ((hasDerivAt_const r (s ^ 2)).sub (hasDerivAt_pow 2 r)).add_const 1
      simpa using h1
    have hden : HasDerivAt (fun r' => 2 * r' * s ^ 2) (2 * s ^ 2) r := by
      have h1 := ((hasDerivAt_id r).const_mul 2).mul_const (s ^ 2)
      simpa using h1
    have hq := hnum.div hden (by positivity : 2 * r * s ^ 2 ≠ 0)
    exact hq.congr_deriv (by field_simp; ring)
  have h1mc2 : HasDerivAt (fun r' => 1 - (cFun r' s) ^ 2)
      (-2 * cFun r s * ((r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s))) r := by
    have h1 := (hasDerivAt_const r 1).sub (hcr.pow 2)
    exact h1.congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun r' => Real.sqrt (1 - (cFun r' s) ^ 2))
      ((-2 * cFun r s * ((r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s))) / (2 * Real.sqrt (1 - (cFun r s) ^ 2))) r := by
    have h1 := (Real.hasDerivAt_sqrt (ne_of_gt h1c)).comp r h1mc2
    exact h1.congr_deriv (by ring)
  have hinv : HasDerivAt (fun r' => -(Real.sqrt (1 - (cFun r' s) ^ 2))⁻¹)
      (((-2 * cFun r s * ((r ^ 2 - s ^ 2 + 1) / (2 * r ^ 2 * s))) / (2 * Real.sqrt (1 - (cFun r s) ^ 2))) /
        (Real.sqrt (1 - (cFun r s) ^ 2)) ^ 2) r := by
    have h1 := (hsqrt.inv (ne_of_gt hsq_pos)).neg
    exact h1.congr_deriv (by ring)
  have hprod := hinv.mul hcs_r
  refine hprod.congr_deriv ?_
  have hsq2 : (Real.sqrt (1 - (cFun r s) ^ 2)) ^ 2 = 1 - (cFun r s) ^ 2 := Real.sq_sqrt (le_of_lt h1c)
  have hsq3 : (Real.sqrt (1 - (cFun r s) ^ 2)) ^ 3 =
      (1 - (cFun r s) ^ 2) * Real.sqrt (1 - (cFun r s) ^ 2) := by
    rw [pow_succ, hsq2]
  have hsq_ne : Real.sqrt (1 - (cFun r s) ^ 2) ≠ 0 := ne_of_gt hsq_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have h1c_ne : 1 - (cFun r s) ^ 2 ≠ 0 := ne_of_gt h1c
  rw [hsq3, hsq2]
  simp only [cFun]
  field_simp
  ring

private lemma exists_separated_radii_gen
    {L R E : Type*} [Fintype L] [Fintype R] [Fintype E]
    [DecidableEq L] [DecidableEq R] [DecidableEq E]
    (l : E → L) (r : E → R)
    (hsimple : Function.Injective fun e => (l e, r e))
    (hEne : Nonempty E) (hLne : Nonempty L) (hRne : Nonempty R) (q : ℕ)
    (a0 : L ⊕ R → ℂ) (w0 : E → ℂ)
    (hb_ne0 : ∀ i, a0 i ≠ 0)
    (hb_lt1 : ∀ i, ‖a0 i‖ < 1)
    (hb_inj0 : Function.Injective fun i => ‖a0 i‖)
    (hw0_norm : ∀ e, ‖w0 e‖ = 1)
    (hw0_unit : ∀ e, ‖a0 (.inl (l e)) - a0 (.inr (r e)) * w0 e‖ = 1)
    (hw0_im : ∀ e, (conj (a0 (.inl (l e))) * a0 (.inr (r e)) * w0 e).im < 0)
    (hHh0 : ∀ i j, i ≠ j → Hh (a0 i) (a0 j) < -2 * ((((q : ℝ) - 1) * ∑ e : E, ‖w0 e - 1‖))) :
    ∃ (b : L ⊕ R → ℂ) (w : E → ℂ),
      (∀ i, b i ≠ 0) ∧
      (∀ i, ‖b i‖ ≤ 1) ∧
      (Function.Injective fun i => ‖b i‖) ∧
      (∀ e, ‖w e‖ = 1) ∧
      (∀ e, ‖b (.inl (l e)) - b (.inr (r e)) * w e‖ = 1) ∧
      (∀ i j, i ≠ j → Hh (b i) (b j) < -2 * (((q : ℝ) - 1) * ∑ e : E, ‖w e - 1‖)) ∧
      Function.Injective (fun a : E → Fin q => ∏ e : E, w e ^ (a e).val) := by
  classical
  let ρ0 : L ⊕ R → ℝ := fun i => ‖a0 i‖
  let α : L ⊕ R → ℂ := fun i => a0 i / (ρ0 i : ℂ)
  have hρ0_pos : ∀ i, 0 < ρ0 i := fun i => norm_pos_iff.mpr (hb_ne0 i)
  have hα_norm : ∀ i, ‖α i‖ = 1 := by
    intro i; simp only [α, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ0_pos i)]
    exact div_self (ne_of_gt (hρ0_pos i))
  have hseed_eq : ∀ i, (ρ0 i : ℂ) * α i = a0 i := by
    intro i; simp only [α]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hρ0_pos i)))
  let θ : E → ℝ := fun e => Complex.arg (α (.inl (l e)) / α (.inr (r e)))
  have hθ_eq : ∀ e, Complex.exp (Complex.I * (θ e : ℂ)) = α (.inl (l e)) / α (.inr (r e)) := by
    intro e
    have hnorm1 : ‖α (.inl (l e)) / α (.inr (r e))‖ = 1 := by
      rw [norm_div, hα_norm, hα_norm, div_one]
    have h := Complex.norm_mul_exp_arg_mul_I (α (.inl (l e)) / α (.inr (r e)))
    rw [hnorm1, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  let wRot : (L ⊕ R → ℝ) → E → ℂ := fun ρ e =>
    Complex.exp (Complex.I * ((θ e - γFun (ρ (.inl (l e))) (ρ (.inr (r e)))) : ℝ))
  have hwRot_norm : ∀ ρ e, ‖wRot ρ e‖ = 1 := by
    intro ρ e; simp only [wRot, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hρ0_c_and_w : ∀ e : E,
      -1 < cFun (ρ0 (.inl (l e))) (ρ0 (.inr (r e))) ∧
      cFun (ρ0 (.inl (l e))) (ρ0 (.inr (r e))) < 1 ∧
      wRot ρ0 e = w0 e := by
    intro e
    set aA := a0 (.inl (l e))
    set aB := a0 (.inr (r e))
    set rA := ρ0 (.inl (l e))
    set rB := ρ0 (.inr (r e))
    have hre : (conj aA * aB * w0 e).re = (rA ^ 2 + rB ^ 2 - 1) / 2 := by
      have hsq : ‖aA - aB * w0 e‖ ^ 2 = 1 := by rw [hw0_unit e, one_pow]
      have hw2 : (w0 e).re ^ 2 + (w0 e).im ^ 2 = 1 := by
        have := Complex.sq_norm (w0 e); rw [hw0_norm e, one_pow, Complex.normSq_apply] at this; linarith
      have hA2 : aA.re ^ 2 + aA.im ^ 2 = rA ^ 2 := by
        have := Complex.sq_norm aA; rw [Complex.normSq_apply] at this; change aA.re ^ 2 + aA.im ^ 2 = ‖aA‖ ^ 2; linarith
      have hB2 : aB.re ^ 2 + aB.im ^ 2 = rB ^ 2 := by
        have := Complex.sq_norm aB; rw [Complex.normSq_apply] at this; change aB.re ^ 2 + aB.im ^ 2 = ‖aB‖ ^ 2; linarith
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hsq ⊢
      nlinarith
    have hnormZ : ‖conj aA * aB * w0 e‖ = rA * rB := by
      rw [norm_mul, norm_mul, Complex.norm_conj, hw0_norm e, mul_one]
    have him : (conj aA * aB * w0 e).im < 0 := hw0_im e
    have hre_sq_lt : (conj aA * aB * w0 e).re ^ 2 < (rA * rB) ^ 2 := by
      have hsq := Complex.sq_norm (conj aA * aB * w0 e)
      rw [hnormZ, Complex.normSq_apply] at hsq
      nlinarith [sq_pos_of_neg him]
    have hrAB : 0 < rA * rB := mul_pos (hρ0_pos _) (hρ0_pos _)
    have hc_eq : cFun rA rB = (conj aA * aB * w0 e).re / (rA * rB) := by
      rw [hre]; unfold cFun; field_simp
    have hc1 : -1 < cFun rA rB := by rw [hc_eq, lt_div_iff₀ hrAB]; nlinarith
    have hc2 : cFun rA rB < 1 := by rw [hc_eq, div_lt_iff₀ hrAB]; nlinarith
    refine ⟨hc1, hc2, ?_⟩
    have hunit_prod : conj (α (.inl (l e))) * α (.inr (r e)) * w0 e =
        Complex.exp (-(Complex.I * (γFun rA rB : ℂ))) := by
      have hscale : conj aA * aB * w0 e = ((rA * rB : ℝ) : ℂ) * (conj (α (.inl (l e))) * α (.inr (r e)) * w0 e) := by
        have hA : aA = (rA : ℂ) * α (.inl (l e)) := (hseed_eq _).symm
        have hB : aB = (rB : ℂ) * α (.inr (r e)) := (hseed_eq _).symm
        rw [hA, hB, map_mul, Complex.conj_ofReal]; push_cast; ring
      set u := conj (α (.inl (l e))) * α (.inr (r e)) * w0 e
      have hu_re : u.re = cFun rA rB := by
        have h1 : (conj aA * aB * w0 e).re = rA * rB * u.re := by
          rw [hscale]; simp [Complex.mul_re]
        rw [hc_eq, h1]; field_simp [ne_of_gt hrAB]
      have hu_im_neg : u.im < 0 := by
        have h2 : (conj aA * aB * w0 e).im = rA * rB * u.im := by
          rw [hscale]; simp [Complex.mul_im]
        nlinarith
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_mul, Complex.norm_conj, hα_norm, hw0_norm, mul_one]
      have hu_im : u.im = -Real.sin (γFun rA rB) := by
        have hsin_eq : Real.sin (γFun rA rB) = Real.sqrt (1 - (cFun rA rB) ^ 2) :=
          Real.sin_arccos (cFun rA rB)
        have hsin_pos : 0 ≤ Real.sin (γFun rA rB) := by rw [hsin_eq]; exact Real.sqrt_nonneg _
        have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
          have := Complex.sq_norm u; rw [hu_norm, one_pow, Complex.normSq_apply] at this; linarith
        have hcs2 : Real.sin (γFun rA rB) ^ 2 = 1 - (cFun rA rB) ^ 2 := by
          rw [hsin_eq, Real.sq_sqrt (by nlinarith)]
        rw [hu_re] at hu2
        nlinarith
      apply Complex.ext
      · rw [hu_re, show -(Complex.I * (γFun rA rB : ℂ)) = ((-(γFun rA rB) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        exact (Real.cos_arccos (le_of_lt hc1) (le_of_lt hc2)).symm
      · rw [hu_im, show -(Complex.I * (γFun rA rB : ℂ)) = ((-(γFun rA rB) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have hαA_conj : conj (α (.inl (l e))) * α (.inl (l e)) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]; norm_num
    have hαB_ne : α (.inr (r e)) ≠ 0 := norm_pos_iff.mp (by rw [hα_norm]; norm_num)
    have hw0_eq : w0 e = (α (.inl (l e)) / α (.inr (r e))) * Complex.exp (-(Complex.I * (γFun rA rB : ℂ))) := by
      rw [← hunit_prod]
      field_simp [hαB_ne]
      linear_combination -(w0 e * hαA_conj)
    rw [hw0_eq, ← hθ_eq e, ← Complex.exp_add]
    unfold wRot; congr 1; push_cast; ring
  let U : Set (L ⊕ R → ℝ) :=
    {ρ | (∀ i, 0 < ρ i ∧ ρ i < 1) ∧
         (∀ i j, i ≠ j → ρ i ≠ ρ j) ∧
         (∀ e, -1 < cFun (ρ (.inl (l e))) (ρ (.inr (r e))) ∧ cFun (ρ (.inl (l e))) (ρ (.inr (r e))) < 1) ∧
         (∀ i j, i ≠ j → Hh ((ρ i : ℂ) * α i) ((ρ j : ℂ) * α j) < -2 * ((((q : ℝ) - 1) * ∑ e : E, ‖wRot ρ e - 1‖)))}
  have hρ0_U : ρ0 ∈ U := by
    refine ⟨fun i => ⟨hρ0_pos i, hb_lt1 i⟩, fun i j hij h => hij (hb_inj0 h),
      fun e => ⟨(hρ0_c_and_w e).1, (hρ0_c_and_w e).2.1⟩, ?_⟩
    intro i j hij
    rw [hseed_eq i, hseed_eq j]
    have hsum_eq : ∑ e : E, ‖wRot ρ0 e - 1‖ = ∑ e : E, ‖w0 e - 1‖ :=
      Finset.sum_congr rfl fun e _ => by rw [(hρ0_c_and_w e).2.2]
    rw [hsum_eq]; exact hHh0 i j hij
  have hU_open : IsOpen U := by
    let U1 : Set (L ⊕ R → ℝ) := ⋂ i, {ρ | 0 < ρ i ∧ ρ i < 1}
    let U2 : Set (L ⊕ R → ℝ) := ⋂ p : {p : (L ⊕ R) × (L ⊕ R) // p.1 ≠ p.2}, {ρ | ρ p.1.1 ≠ ρ p.1.2}
    let U3 : Set (L ⊕ R → ℝ) := ⋂ e : E, {ρ | -1 < cFun (ρ (.inl (l e))) (ρ (.inr (r e))) ∧ cFun (ρ (.inl (l e))) (ρ (.inr (r e))) < 1}
    have hU1_open : IsOpen U1 := isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter (isOpen_lt (continuous_apply i) continuous_const)
    have hU2_open : IsOpen U2 := isOpen_iInter_of_finite fun p =>
      isOpen_ne_fun (continuous_apply p.1.1) (continuous_apply p.1.2)
    have hc_cont_on : ∀ e : E, ContinuousOn (fun ρ : L ⊕ R → ℝ => cFun (ρ (.inl (l e))) (ρ (.inr (r e)))) U1 := by
      intro e; unfold cFun
      apply ContinuousOn.div
      · exact (((continuous_apply (Sum.inl (l e))).pow 2).add ((continuous_apply (Sum.inr (r e))).pow 2) |>.sub continuous_const).continuousOn
      · exact ((continuous_const.mul (continuous_apply (Sum.inl (l e)))).mul (continuous_apply (Sum.inr (r e)))).continuousOn
      · intro ρ hρ
        have h1 : 0 < ρ (.inl (l e)) := (Set.mem_iInter.mp hρ (.inl (l e))).1
        have h2 : 0 < ρ (.inr (r e)) := (Set.mem_iInter.mp hρ (.inr (r e))).1
        positivity
    have hU13_open : IsOpen (U1 ∩ U3) := by
      have heq : U1 ∩ U3 = ⋂ e : E, (U1 ∩ {ρ | -1 < cFun (ρ (.inl (l e))) (ρ (.inr (r e))) ∧ cFun (ρ (.inl (l e))) (ρ (.inr (r e))) < 1}) := by
        ext ρ; simp only [U3, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, h3⟩ e => ⟨h1, h3 e⟩, fun h => ⟨(h hEne.some).1, fun e => (h e).2⟩⟩
      rw [heq]
      refine isOpen_iInter_of_finite fun e => (hc_cont_on e).isOpen_inter_preimage hU1_open isOpen_Ioo
    have hwRot_cont_on : ∀ e : E, ContinuousOn (fun ρ : L ⊕ R → ℝ => wRot ρ e) (U1 ∩ U3) := by
      intro e; unfold wRot γFun
      have hc' : ContinuousOn (fun ρ => cFun (ρ (.inl (l e))) (ρ (.inr (r e)))) (U1 ∩ U3) :=
        (hc_cont_on e).mono Set.inter_subset_left
      have hγ : ContinuousOn (fun ρ => Real.arccos (cFun (ρ (.inl (l e))) (ρ (.inr (r e))))) (U1 ∩ U3) :=
        Real.continuous_arccos.comp_continuousOn hc'
      exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hγ)))
    have hU4_open : IsOpen ((U1 ∩ U3) ∩ ⋂ p : {p : (L ⊕ R) × (L ⊕ R) // p.1 ≠ p.2},
        {ρ | Hh ((ρ p.1.1 : ℂ) * α p.1.1) ((ρ p.1.2 : ℂ) * α p.1.2) < -2 * ((((q : ℝ) - 1) * ∑ e : E, ‖wRot ρ e - 1‖))}) := by
      have heq : (U1 ∩ U3) ∩ ⋂ p : {p : (L ⊕ R) × (L ⊕ R) // p.1 ≠ p.2},
          {ρ | Hh ((ρ p.1.1 : ℂ) * α p.1.1) ((ρ p.1.2 : ℂ) * α p.1.2) < -2 * ((((q : ℝ) - 1) * ∑ e : E, ‖wRot ρ e - 1‖))} =
          ⋂ p : {p : (L ⊕ R) × (L ⊕ R) // p.1 ≠ p.2},
            ((U1 ∩ U3) ∩ {ρ | Hh ((ρ p.1.1 : ℂ) * α p.1.1) ((ρ p.1.2 : ℂ) * α p.1.2) -
              (-2 * ((((q : ℝ) - 1) * ∑ e : E, ‖wRot ρ e - 1‖))) < 0}) := by
        ext ρ; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, sub_lt_zero]
        exact ⟨fun ⟨h13, h4⟩ p => ⟨h13, h4 p⟩, fun h => ⟨(h ⟨(Sum.inl hLne.some, Sum.inr hRne.some), by simp⟩).1, fun p => (h p).2⟩⟩
      rw [heq]
      refine isOpen_iInter_of_finite fun p => ?_
      have hL : ContinuousOn (fun ρ : L ⊕ R → ℝ => Hh ((ρ p.1.1 : ℂ) * α p.1.1) ((ρ p.1.2 : ℂ) * α p.1.2)) (U1 ∩ U3) := by
        unfold Hh
        have hc1 : Continuous (fun ρ : L ⊕ R → ℝ => ((ρ p.1.1 : ℂ) * α p.1.1).re) :=
          Complex.continuous_re.comp ((Complex.continuous_ofReal.comp (continuous_apply p.1.1)).mul continuous_const)
        have hc2 : Continuous (fun ρ : L ⊕ R → ℝ => ((ρ p.1.2 : ℂ) * α p.1.2).re) :=
          Complex.continuous_re.comp ((Complex.continuous_ofReal.comp (continuous_apply p.1.2)).mul continuous_const)
        have hc3 : Continuous (fun ρ : L ⊕ R → ℝ => ((ρ p.1.1 : ℂ) * α p.1.1).im) :=
          Complex.continuous_im.comp ((Complex.continuous_ofReal.comp (continuous_apply p.1.1)).mul continuous_const)
        have hc4 : Continuous (fun ρ : L ⊕ R → ℝ => ((ρ p.1.2 : ℂ) * α p.1.2).im) :=
          Complex.continuous_im.comp ((Complex.continuous_ofReal.comp (continuous_apply p.1.2)).mul continuous_const)
        exact ((hc1.mul (hc2.sub hc1)).add (hc3.mul (hc4.sub hc3))).continuousOn
      have hR : ContinuousOn (fun ρ : L ⊕ R → ℝ => -2 * ((((q : ℝ) - 1) * ∑ e : E, ‖wRot ρ e - 1‖))) (U1 ∩ U3) :=
        continuousOn_const.mul (continuousOn_const.mul (continuousOn_finsetSum _ fun e _ =>
          ((hwRot_cont_on e).sub continuousOn_const).norm))
      exact (hL.sub hR).isOpen_inter_preimage hU13_open isOpen_Iio
    have hU_eq : U = ((U1 ∩ U3) ∩ ⋂ p : {p : (L ⊕ R) × (L ⊕ R) // p.1 ≠ p.2},
        {ρ | Hh ((ρ p.1.1 : ℂ) * α p.1.1) ((ρ p.1.2 : ℂ) * α p.1.2) < -2 * ((((q : ℝ) - 1) * ∑ e : E, ‖wRot ρ e - 1‖))}) ∩ U2 := by
      ext ρ; simp only [U, U1, U2, U3, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h3⟩, fun i j hij => h4 i j hij⟩, fun i j hij => h2 i j hij⟩,
             fun ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩ => ⟨h1, fun i j hij => h2 i j hij, h3, fun i j hij => h4 i j hij⟩⟩
    rw [hU_eq]; exact hU4_open.inter hU2_open
  have hstep : ∀ (a b : E → Fin q), a ≠ b → ∀ (V : Set (L ⊕ R → ℝ)),
      IsOpen V → V ⊆ U → V.Nonempty →
      let V' := V ∩ {ρ | ∏ e : E, wRot ρ e ^ (a e).val ≠ ∏ e : E, wRot ρ e ^ (b e).val}
      IsOpen V' ∧ V' ⊆ U ∧ V'.Nonempty := by
    intro a b hab V hVopen hVU hVne V'
    have hw_contV : ∀ e : E, ContinuousOn (fun ρ => wRot ρ e) V := by
      intro e
      have hc_contV : ContinuousOn (fun ρ => cFun (ρ (.inl (l e))) (ρ (.inr (r e)))) V := by
        unfold cFun
        apply ContinuousOn.div
        · exact (((continuous_apply (Sum.inl (l e))).pow 2).add ((continuous_apply (Sum.inr (r e))).pow 2) |>.sub continuous_const).continuousOn
        · exact ((continuous_const.mul (continuous_apply (Sum.inl (l e)))).mul (continuous_apply (Sum.inr (r e)))).continuousOn
        · intro ρ hρ
          have h1 := (hVU hρ).1 (.inl (l e))
          have h2 := (hVU hρ).1 (.inr (r e))
          linarith [mul_pos h1.1 h2.1]
      unfold wRot γFun
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub (Real.continuous_arccos.comp_continuousOn hc_contV))))
    have hV'_open : IsOpen V' := by
      have h1 : ContinuousOn (fun ρ => (∏ e : E, wRot ρ e ^ (a e).val) - (∏ e : E, wRot ρ e ^ (b e).val)) V :=
        (continuousOn_finsetProd _ fun e _ => (hw_contV e).pow _).sub
          (continuousOn_finsetProd _ fun e _ => (hw_contV e).pow _)
      have heq : V' = V ∩ (fun ρ => (∏ e : E, wRot ρ e ^ (a e).val) - (∏ e : E, wRot ρ e ^ (b e).val)) ⁻¹' {z : ℂ | z ≠ 0} := by
        ext ρ; simp [V', sub_ne_zero]
      rw [heq]; exact h1.isOpen_inter_preimage hVopen isOpen_ne
    refine ⟨hV'_open, Set.inter_subset_left.trans hVU, ?_⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hVsub : ∀ ρ ∈ V, ∏ e : E, wRot ρ e ^ (a e).val = ∏ e : E, wRot ρ e ^ (b e).val := by
      intro ρ hρ; by_contra hne
      have : ρ ∈ V' := ⟨hρ, hne⟩; rw [hemp] at this; exact this
    rcases hVne with ⟨ρs, hρsV⟩
    rw [Metric.isOpen_iff] at hVopen
    rcases hVopen ρs hρsV with ⟨δ, hδpos, hball⟩
    have hex : ∃ e0 : E, a e0 ≠ b e0 := by
      by_contra h; push Not at h; exact hab (funext h)
    rcases hex with ⟨e0, he0⟩
    let i0 : L ⊕ R := .inl (l e0)
    let j0 : L ⊕ R := .inr (r e0)
    let upd : ℝ → ℝ → (L ⊕ R → ℝ) := fun r0 s0 => Function.update (Function.update ρs i0 r0) j0 s0
    have hupd_mem : ∀ r0 s0, |r0 - ρs i0| < δ → |s0 - ρs j0| < δ → upd r0 s0 ∈ V := by
      intro r0 s0 hr hs
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hδpos]
      intro k
      by_cases hkj : k = j0
      · subst hkj; simp only [upd, Function.update_self, Real.dist_eq]; exact hs
      · by_cases hki : k = i0
        · subst hki; simp only [upd, Function.update_of_ne hkj, Function.update_self, Real.dist_eq]; exact hr
        · simp only [upd, Function.update_of_ne hkj, Function.update_of_ne hki, dist_self]; exact hδpos
    let Φ : (L ⊕ R → ℝ) → ℝ := fun ρ =>
      ∑ e : E, ((a e).val - (b e).val : ℝ) * (θ e - γFun (ρ (.inl (l e))) (ρ (.inr (r e))))
    have hexp_one : ∀ ρ ∈ V, Complex.exp (Complex.I * (Φ ρ : ℂ)) = 1 := by
      intro ρ hρ
      have hprod_eq := hVsub ρ hρ
      have hLHS : ∏ e : E, wRot ρ e ^ (a e).val =
          Complex.exp (Complex.I * ∑ e : E, ((a e).val : ℂ) * ((θ e - γFun (ρ (.inl (l e))) (ρ (.inr (r e)))) : ℂ)) := by
        rw [Finset.mul_sum, Complex.exp_sum]
        apply Finset.prod_congr rfl; intro e _
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hRHS : ∏ e : E, wRot ρ e ^ (b e).val =
          Complex.exp (Complex.I * ∑ e : E, ((b e).val : ℂ) * ((θ e - γFun (ρ (.inl (l e))) (ρ (.inr (r e)))) : ℂ)) := by
        rw [Finset.mul_sum, Complex.exp_sum]
        apply Finset.prod_congr rfl; intro e _
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hLHS, hRHS] at hprod_eq
      have hdiv := (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr hprod_eq
      rw [← Complex.exp_sub] at hdiv
      convert hdiv using 2
      simp only [Φ, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; ext e; ring
    let g : ℝ → ℝ → ℝ := fun r0 s0 => Φ (upd r0 s0)
    have hg_const : ∀ r0 s0, |r0 - ρs i0| < δ → |s0 - ρs j0| < δ → g r0 s0 = g (ρs i0) (ρs j0) := by
      have hInt : ∀ r0 s0, |r0 - ρs i0| < δ → |s0 - ρs j0| < δ → ∃ k : ℤ, g r0 s0 = k * (2 * Real.pi) := by
        intro r0 s0 hr hs
        have h1 := hexp_one (upd r0 s0) (hupd_mem r0 s0 hr hs)
        rw [mul_comm Complex.I, Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩; refine ⟨k, ?_⟩
        have hre := congr_arg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.intCast_re, Complex.intCast_im, Complex.ofReal_ofNat, Complex.re_ofNat, Complex.im_ofNat,
          Complex.mul_re, mul_one, mul_zero, add_zero, zero_mul, sub_zero] at hre
        linarith
      have hΦ_cont : ContinuousOn Φ V := by
        refine continuousOn_finsetSum _ fun e _ => continuousOn_const.mul (continuousOn_const.sub ?_)
        have hc_contV : ContinuousOn (fun ρ => cFun (ρ (.inl (l e))) (ρ (.inr (r e)))) V := by
          unfold cFun
          apply ContinuousOn.div
          · exact (((continuous_apply (Sum.inl (l e))).pow 2).add ((continuous_apply (Sum.inr (r e))).pow 2) |>.sub continuous_const).continuousOn
          · exact ((continuous_const.mul (continuous_apply (Sum.inl (l e)))).mul (continuous_apply (Sum.inr (r e)))).continuousOn
          · intro ρ hρ; have h1 := (hVU hρ).1 (.inl (l e)); have h2 := (hVU hρ).1 (.inr (r e))
            exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt h1.1)) (ne_of_gt h2.1)
        exact Real.continuous_arccos.comp_continuousOn hc_contV
      have hconst_int_iv : ∀ (f : ℝ → ℝ) (x0 : ℝ),
          ContinuousOn f (Set.Ioo (x0 - δ) (x0 + δ)) →
          (∀ x ∈ Set.Ioo (x0 - δ) (x0 + δ), ∃ k : ℤ, f x = k) →
          ∀ x ∈ Set.Ioo (x0 - δ) (x0 + δ), f x = f x0 := by
        intro f x0 hf hint x hx
        have hconn : IsConnected (Set.Ioo (x0 - δ) (x0 + δ)) := ⟨⟨x0, by linarith, by linarith⟩, isPreconnected_Ioo⟩
        have hpre := (hconn.image f hf).isPreconnected
        have hx0 : x0 ∈ Set.Ioo (x0 - δ) (x0 + δ) := ⟨by linarith, by linarith⟩
        by_contra hne
        rcases hint x hx with ⟨k1, hk1⟩
        rcases hint x0 hx0 with ⟨k2, hk2⟩
        have hk_ne : k1 ≠ k2 := fun h => hne (by rw [hk1, hk2, h])
        have hmid : (min k1 k2 : ℝ) + 1 / 2 ∈ f '' Set.Ioo (x0 - δ) (x0 + δ) := by
          rcases lt_or_gt_of_ne hk_ne with hlt | hgt
          · have hle1 : (k1 : ℝ) ≤ (min k1 k2 : ℝ) + 1 / 2 := by rw [min_eq_left (by exact_mod_cast le_of_lt hlt)]; linarith
            have hle2 : (min k1 k2 : ℝ) + 1 / 2 ≤ (k2 : ℝ) := by
              rw [min_eq_left (by exact_mod_cast le_of_lt hlt)]; have : (k1 : ℝ) + 1 ≤ (k2 : ℝ) := by exact_mod_cast hlt; linarith
            exact hpre.Icc_subset ⟨x, hx, rfl⟩ ⟨x0, hx0, rfl⟩ ⟨by rw [hk1]; exact hle1, by rw [hk2]; exact hle2⟩
          · have hle1 : (k2 : ℝ) ≤ (min k1 k2 : ℝ) + 1 / 2 := by rw [min_eq_right (by exact_mod_cast le_of_lt hgt)]; linarith
            have hle2 : (min k1 k2 : ℝ) + 1 / 2 ≤ (k1 : ℝ) := by
              rw [min_eq_right (by exact_mod_cast le_of_lt hgt)]; have : (k2 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hgt; linarith
            exact hpre.Icc_subset ⟨x0, hx0, rfl⟩ ⟨x, hx, rfl⟩ ⟨by rw [hk2]; exact hle1, by rw [hk1]; exact hle2⟩
        rcases hmid with ⟨xm, hxm, hfxm⟩
        rcases hint xm hxm with ⟨km, hkm⟩
        have : (2 * km : ℤ) = 2 * min k1 k2 + 1 := by
          have h' : ((2 * km : ℤ) : ℝ) = ((2 * min k1 k2 + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast h'
        omega
      have hconst_s : ∀ r0, |r0 - ρs i0| < δ → ∀ s0, |s0 - ρs j0| < δ → g r0 s0 = g r0 (ρs j0) := by
        intro r0 hr s0 hs
        have hupd_cont : Continuous (fun s' => upd r0 s') := by
          rw [continuous_pi_iff]; intro k
          by_cases hkj : k = j0
          · subst hkj; simp [upd]; exact continuous_id
          · simp [upd, Function.update_of_ne hkj]; exact continuous_const
        have hmaps : Set.MapsTo (fun s' => upd r0 s') (Set.Ioo (ρs j0 - δ) (ρs j0 + δ)) V := by
          intro s' hs'; exact hupd_mem r0 s' hr (abs_sub_lt_iff.mpr ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)
        have hcont_s : ContinuousOn (fun s' => g r0 s' / (2 * Real.pi)) (Set.Ioo (ρs j0 - δ) (ρs j0 + δ)) :=
          (hΦ_cont.comp hupd_cont.continuousOn hmaps).div_const (2 * Real.pi)
        have hint_s : ∀ s' ∈ Set.Ioo (ρs j0 - δ) (ρs j0 + δ), ∃ k : ℤ, g r0 s' / (2 * Real.pi) = k := by
          intro s' hs'
          rcases hInt r0 s' hr (abs_sub_lt_iff.mpr ⟨by linarith [hs'.2], by linarith [hs'.1]⟩) with ⟨k, hk⟩
          exact ⟨k, by rw [hk, mul_div_cancel_right₀ _ (by positivity : 2 * Real.pi ≠ 0)]⟩
        have hs_mem : s0 ∈ Set.Ioo (ρs j0 - δ) (ρs j0 + δ) := by have := abs_lt.mp hs; exact ⟨by linarith, by linarith⟩
        exact (div_left_inj' (by positivity : 2 * Real.pi ≠ 0)).mp (hconst_int_iv _ (ρs j0) hcont_s hint_s s0 hs_mem)
      have hconst_r : ∀ r0, |r0 - ρs i0| < δ → g r0 (ρs j0) = g (ρs i0) (ρs j0) := by
        intro r0 hr
        have hupd_cont : Continuous (fun r' => upd r' (ρs j0)) := by
          rw [continuous_pi_iff]; intro k
          by_cases hkj : k = j0
          · subst hkj; simp [upd]; exact continuous_const
          · by_cases hki : k = i0
            · subst hki; simp [upd, Function.update_of_ne hkj]; exact continuous_id
            · simp [upd, Function.update_of_ne hkj, Function.update_of_ne hki]; exact continuous_const
        have hmaps : Set.MapsTo (fun r' => upd r' (ρs j0)) (Set.Ioo (ρs i0 - δ) (ρs i0 + δ)) V := by
          intro r' hr'; exact hupd_mem r' (ρs j0) (abs_sub_lt_iff.mpr ⟨by linarith [hr'.2], by linarith [hr'.1]⟩) (by simpa using hδpos)
        have hcont_r : ContinuousOn (fun r' => g r' (ρs j0) / (2 * Real.pi)) (Set.Ioo (ρs i0 - δ) (ρs i0 + δ)) :=
          (hΦ_cont.comp hupd_cont.continuousOn hmaps).div_const (2 * Real.pi)
        have hint_r : ∀ r' ∈ Set.Ioo (ρs i0 - δ) (ρs i0 + δ), ∃ k : ℤ, g r' (ρs j0) / (2 * Real.pi) = k := by
          intro r' hr'
          rcases hInt r' (ρs j0) (abs_sub_lt_iff.mpr ⟨by linarith [hr'.2], by linarith [hr'.1]⟩) (by simpa using hδpos) with ⟨k, hk⟩
          exact ⟨k, by rw [hk, mul_div_cancel_right₀ _ (by positivity : 2 * Real.pi ≠ 0)]⟩
        have hr_mem : r0 ∈ Set.Ioo (ρs i0 - δ) (ρs i0 + δ) := by have := abs_lt.mp hr; exact ⟨by linarith, by linarith⟩
        exact (div_left_inj' (by positivity : 2 * Real.pi ≠ 0)).mp (hconst_int_iv _ (ρs i0) hcont_r hint_r r0 hr_mem)
      intro r0 s0 hr hs; exact (hconst_s r0 hr s0 hs).trans (hconst_r r0 hr)
    have hds_zero : ∀ r0, |r0 - ρs i0| < δ → deriv (fun s0 => g r0 s0) (ρs j0) = 0 := by
      intro r0 hr
      have hev : (fun s0 => g r0 s0) =ᶠ[𝓝 (ρs j0)] (fun _ => g (ρs i0) (ρs j0)) := by
        filter_upwards [Metric.ball_mem_nhds (ρs j0) hδpos] with s0 hs
        exact hg_const r0 s0 hr (by simpa [Real.dist_eq] using hs)
      rw [hev.deriv_eq, deriv_const]
    have hmixed_zero : deriv (fun r0 => deriv (fun s0 => g r0 s0) (ρs j0)) (ρs i0) = 0 := by
      have hev : (fun r0 => deriv (fun s0 => g r0 s0) (ρs j0)) =ᶠ[𝓝 (ρs i0)] (fun _ => (0 : ℝ)) := by
        filter_upwards [Metric.ball_mem_nhds (ρs i0) hδpos] with r0 hr
        exact hds_zero r0 (by simpa [Real.dist_eq] using hr)
      rw [hev.deriv_eq, deriv_const]
    have hds_explicit : ∀ r0, |r0 - ρs i0| < δ →
        deriv (fun s0 => g r0 s0) (ρs j0) =
          -((a e0).val - (b e0).val : ℝ) * (-(Real.sqrt (1 - (cFun r0 (ρs j0)) ^ 2))⁻¹ * ((ρs j0 ^ 2 - r0 ^ 2 + 1) / (2 * r0 * ρs j0 ^ 2))) +
          ∑ e ∈ (Finset.univ.erase e0).filter (fun e => r e = r e0),
            -((a e).val - (b e).val : ℝ) * (-(Real.sqrt (1 - (cFun (ρs (.inl (l e))) (ρs j0)) ^ 2))⁻¹ * ((ρs j0 ^ 2 - ρs (.inl (l e)) ^ 2 + 1) / (2 * ρs (.inl (l e)) * ρs j0 ^ 2))) := by
      intro r0 hr
      have hρrU : upd r0 (ρs j0) ∈ U := hVU (hupd_mem r0 (ρs j0) hr (by simpa using hδpos))
      have hterm_deriv : ∀ e : E,
          HasDerivAt (fun s0 => ((a e).val - (b e).val : ℝ) * (θ e - γFun (upd r0 s0 (.inl (l e))) (upd r0 s0 (.inr (r e)))))
            (if r e = r e0 then
              -((a e).val - (b e).val : ℝ) *
                (-(Real.sqrt (1 - (cFun (upd r0 (ρs j0) (.inl (l e))) (ρs j0)) ^ 2))⁻¹ *
                  ((ρs j0 ^ 2 - (upd r0 (ρs j0) (.inl (l e))) ^ 2 + 1) / (2 * (upd r0 (ρs j0) (.inl (l e))) * ρs j0 ^ 2)))
             else 0) (ρs j0) := by
        intro e
        have hL_const : ∀ s0, upd r0 s0 (.inl (l e)) = upd r0 (ρs j0) (.inl (l e)) := by
          intro s0; simp [upd, j0]
        by_cases heR : r e = r e0
        · simp only [heR, ↓reduceIte]
          have hR_id : ∀ s0, upd r0 s0 (.inr (r e)) = s0 := by intro s0; simp [upd, j0, heR]
          have hfun : (fun s0 => ((a e).val - (b e).val : ℝ) * (θ e - γFun (upd r0 s0 (.inl (l e))) (upd r0 s0 (.inr (r e))))) =
              (fun s0 => ((a e).val - (b e).val : ℝ) * (θ e - γFun (upd r0 (ρs j0) (.inl (l e))) s0)) := by
            ext s0; rw [hL_const s0, hR_id s0]
          rw [hfun]
          have hr_pos : 0 < upd r0 (ρs j0) (.inl (l e)) := (hρrU.1 (.inl (l e))).1
          have hs_pos : 0 < ρs j0 := by
            have := (hρrU.1 (.inr (r e))).1; simpa [upd, j0, heR] using this
          have hc_rng := hρrU.2.2.1 e
          rw [hR_id (ρs j0)] at hc_rng
          have hγd := hasDerivAt_γFun_snd hr_pos hs_pos hc_rng.1 hc_rng.2
          have h1c : 0 < 1 - (cFun (upd r0 (ρs j0) (.inl (l e))) (ρs j0)) ^ 2 := by nlinarith [hc_rng.1, hc_rng.2]
          have hsub := ((hasDerivAt_const (ρs j0) (θ e)).sub hγd).const_mul ((a e).val - (b e).val : ℝ)
          convert hsub using 1
          rw [Real.rpow_neg (le_of_lt h1c), ← Real.sqrt_eq_rpow]; ring
        · simp only [heR, ↓reduceIte]
          have hR_const : ∀ s0, upd r0 s0 (.inr (r e)) = upd r0 (ρs j0) (.inr (r e)) := by
            intro s0
            have hne : (Sum.inr (r e) : L ⊕ R) ≠ j0 := by simp [j0, heR]
            simp [upd, Function.update_of_ne hne]
          have hfun : (fun s0 => ((a e).val - (b e).val : ℝ) * (θ e - γFun (upd r0 s0 (.inl (l e))) (upd r0 s0 (.inr (r e))))) =
              fun _ => ((a e).val - (b e).val : ℝ) * (θ e - γFun (upd r0 (ρs j0) (.inl (l e))) (upd r0 (ρs j0) (.inr (r e)))) := by
            ext s0; rw [hL_const s0, hR_const s0]
          rw [hfun]; exact hasDerivAt_const _ _
      have hsum_d := HasDerivAt.sum fun e (_ : e ∈ Finset.univ) => hterm_deriv e
      have hg_eq : (fun s0 => g r0 s0) = fun s0 => ∑ e : E, ((a e).val - (b e).val : ℝ) * (θ e - γFun (upd r0 s0 (.inl (l e))) (upd r0 s0 (.inr (r e)))) := rfl
      rw [hg_eq, hsum_d.deriv, ← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
      have he0_L : upd r0 (ρs j0) (.inl (l e0)) = r0 := by simp [upd, i0, j0]
      simp only [↓reduceIte, he0_L]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      apply Finset.sum_congr rfl
      intro e he
      have he_ne : e ≠ e0 := (Finset.mem_erase.mp (Finset.mem_filter.mp he).1).1
      have he_R : r e = r e0 := (Finset.mem_filter.mp he).2
      have he_L_ne : l e ≠ l e0 := fun hL => he_ne (hsimple (Prod.ext hL he_R))
      have he_L : upd r0 (ρs j0) (.inl (l e)) = ρs (.inl (l e)) := by
        have h1 : (Sum.inl (l e) : L ⊕ R) ≠ j0 := by simp [j0]
        have h2 : (Sum.inl (l e) : L ⊕ R) ≠ i0 := by simp [i0, he_L_ne]
        simp [upd, Function.update_of_ne h1, Function.update_of_ne h2]
      rw [he_L]
    have hρsU : ρs ∈ U := hVU hρsV
    have hmixed_nz : deriv (fun r0 => deriv (fun s0 => g r0 s0) (ρs j0)) (ρs i0) =
        -((a e0).val - (b e0).val : ℝ) * (1 / (ρs i0 ^ 2 * ρs j0 ^ 2 * (Real.sqrt (1 - (cFun (ρs i0) (ρs j0)) ^ 2)) ^ 3)) := by
      have hev : (fun r0 => deriv (fun s0 => g r0 s0) (ρs j0)) =ᶠ[𝓝 (ρs i0)]
          fun r0 => -((a e0).val - (b e0).val : ℝ) * (-(Real.sqrt (1 - (cFun r0 (ρs j0)) ^ 2))⁻¹ * ((ρs j0 ^ 2 - r0 ^ 2 + 1) / (2 * r0 * ρs j0 ^ 2))) +
            ∑ e ∈ (Finset.univ.erase e0).filter (fun e => r e = r e0),
              -((a e).val - (b e).val : ℝ) * (-(Real.sqrt (1 - (cFun (ρs (.inl (l e))) (ρs j0)) ^ 2))⁻¹ * ((ρs j0 ^ 2 - ρs (.inl (l e)) ^ 2 + 1) / (2 * ρs (.inl (l e)) * ρs j0 ^ 2))) := by
        filter_upwards [Metric.ball_mem_nhds (ρs i0) hδpos] with r0 hr
        exact hds_explicit r0 (by simpa [Real.dist_eq] using hr)
      rw [hev.deriv_eq]
      have hr0 : 0 < ρs i0 := (hρsU.1 i0).1
      have hs0 : 0 < ρs j0 := (hρsU.1 j0).1
      have hc0 := hρsU.2.2.1 e0
      have hmd := (hasDerivAt_mixed_γFun hr0 hs0 hc0.1 hc0.2).const_mul (-((a e0).val - (b e0).val : ℝ))
      exact (hmd.add_const _).deriv
    rw [hmixed_zero] at hmixed_nz
    have hlam_ne : -((a e0).val - (b e0).val : ℝ) ≠ 0 := by
      intro h; apply he0; apply Fin.ext
      have : ((a e0).val : ℝ) = ((b e0).val : ℝ) := by linarith
      exact_mod_cast this
    have hhr0 : 0 < ρs i0 := (hρsU.1 i0).1
    have hhs0 : 0 < ρs j0 := (hρsU.1 j0).1
    have hhc0 := hρsU.2.2.1 e0
    have h1c0 : 0 < 1 - (cFun (ρs i0) (ρs j0)) ^ 2 := by nlinarith [hhc0.1, hhc0.2]
    have hsq0 : 0 < Real.sqrt (1 - (cFun (ρs i0) (ρs j0)) ^ 2) := Real.sqrt_pos.mpr h1c0
    have hpos_val : 0 < 1 / (ρs i0 ^ 2 * ρs j0 ^ 2 * (Real.sqrt (1 - (cFun (ρs i0) (ρs j0)) ^ 2)) ^ 3) := by positivity
    exact mul_ne_zero hlam_ne (ne_of_gt hpos_val) hmixed_nz.symm
  let badSet : Set ((E → Fin q) × (E → Fin q)) := {p | p.1 ≠ p.2}
  have hbadFin : badSet.Finite := Set.toFinite badSet
  have hex_sub : ∀ (S : Set ((E → Fin q) × (E → Fin q))), S.Finite →
      (∀ p ∈ S, p.1 ≠ p.2) →
      ∃ V : Set (L ⊕ R → ℝ), IsOpen V ∧ V ⊆ U ∧ V.Nonempty ∧
        ∀ p ∈ S, ∀ ρ ∈ V, ∏ e : E, wRot ρ e ^ (p.1 e).val ≠ ∏ e : E, wRot ρ e ^ (p.2 e).val := by
    intro S hS
    induction hS using Set.Finite.induction_on with
    | empty =>
      intro _
      exact ⟨U, hU_open, Set.Subset.rfl, ⟨ρ0, hρ0_U⟩, fun _ h => absurd h (Set.notMem_empty _)⟩
    | insert p s _ _ ih =>
      intro hall
      rcases ih (fun q hq => hall q (Set.mem_insert_of_mem p hq)) with ⟨V, hVo, hVU, hVne, hVgood⟩
      have hpne : p.1 ≠ p.2 := hall p (Set.mem_insert p s)
      rcases hstep p.1 p.2 hpne V hVo hVU hVne with ⟨hVo', hVU', hVne'⟩
      refine ⟨_, hVo', hVU', hVne', ?_⟩
      intro q hq ρ hρ
      rcases Set.mem_insert_iff.mp hq with rfl | hqs
      · exact hρ.2
      · exact hVgood q hqs ρ hρ.1
  rcases hex_sub badSet hbadFin (fun _ hp => hp) with ⟨V, _, hVU, ⟨ρ, hρV⟩, hVgood⟩
  have hρU : ρ ∈ U := hVU hρV
  let b : L ⊕ R → ℂ := fun i => (ρ i : ℂ) * α i
  refine ⟨b, wRot ρ, ?_, ?_, ?_, hwRot_norm ρ, ?_, ?_, ?_⟩
  · intro i
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hρU.1 i).1)) (norm_pos_iff.mp (by rw [hα_norm]; norm_num))
  · intro i
    simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρU.1 i).1, hα_norm, mul_one]
    exact le_of_lt (hρU.1 i).2
  · intro i j hij
    have hi : ‖b i‖ = ρ i := by simp [b, norm_mul, abs_of_pos (hρU.1 i).1, hα_norm]
    have hj : ‖b j‖ = ρ j := by simp [b, norm_mul, abs_of_pos (hρU.1 j).1, hα_norm]
    rw [hi, hj] at hij; by_contra hne; exact hρU.2.1 i j hne hij
  · intro e
    set rA := ρ (.inl (l e))
    set rB := ρ (.inr (r e))
    have hαA : ‖α (.inl (l e))‖ = 1 := hα_norm _
    have hαB : ‖α (.inr (r e))‖ = 1 := hα_norm _
    have hαB_ne : α (.inr (r e)) ≠ 0 := norm_pos_iff.mp (by rw [hαB]; norm_num)
    have hprod_w : conj (α (.inl (l e))) * α (.inr (r e)) * wRot ρ e =
        Complex.exp (-(Complex.I * (γFun rA rB : ℂ))) := by
      have hαA_conj : conj (α (.inl (l e))) * α (.inl (l e)) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hαA]; norm_num
      have hw_split : wRot ρ e = (α (.inl (l e)) / α (.inr (r e))) * Complex.exp (-(Complex.I * (γFun rA rB : ℂ))) := by
        rw [← hθ_eq e, ← Complex.exp_add]; unfold wRot; congr 1; push_cast; ring
      rw [hw_split]
      calc conj (α (.inl (l e))) * α (.inr (r e)) * (α (.inl (l e)) / α (.inr (r e)) * Complex.exp (-(Complex.I * (γFun rA rB : ℂ))))
          = (conj (α (.inl (l e))) * α (.inl (l e))) * (α (.inr (r e)) / α (.inr (r e))) * Complex.exp (-(Complex.I * (γFun rA rB : ℂ))) := by ring
        _ = 1 * 1 * Complex.exp (-(Complex.I * (γFun rA rB : ℂ))) := by rw [hαA_conj, div_self hαB_ne]
        _ = Complex.exp (-(Complex.I * (γFun rA rB : ℂ))) := by ring
    have hre : (conj (b (.inl (l e))) * b (.inr (r e)) * wRot ρ e).re = (rA ^ 2 + rB ^ 2 - 1) / 2 := by
      have hscale : conj (b (.inl (l e))) * b (.inr (r e)) * wRot ρ e =
          ((rA * rB : ℝ) : ℂ) * Complex.exp (-(Complex.I * (γFun rA rB : ℂ))) := by
        rw [← hprod_w]; simp only [b, map_mul, Complex.conj_ofReal]; push_cast; ring
      rw [hscale, show -(Complex.I * (γFun rA rB : ℂ)) = ((-(γFun rA rB) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      have hc := hρU.2.2.1 e
      rw [Real.cos_arccos (le_of_lt hc.1) (le_of_lt hc.2)]
      have hrA : 0 < rA := (hρU.1 (.inl (l e))).1
      have hrB : 0 < rB := (hρU.1 (.inr (r e))).1
      unfold cFun; field_simp; ring
    have hsq : ‖b (.inl (l e)) - b (.inr (r e)) * wRot ρ e‖ ^ 2 = 1 := by
      have h1 : ‖b (.inl (l e)) - b (.inr (r e)) * wRot ρ e‖ ^ 2 =
          ‖b (.inl (l e))‖ ^ 2 + ‖b (.inr (r e))‖ ^ 2 - 2 * (conj (b (.inl (l e))) * b (.inr (r e)) * wRot ρ e).re := by
        have hw2 : (wRot ρ e).re ^ 2 + (wRot ρ e).im ^ 2 = 1 := by
          have := Complex.sq_norm (wRot ρ e); rw [hwRot_norm ρ e, one_pow, Complex.normSq_apply] at this; linarith
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        nlinarith
      have hbA : ‖b (.inl (l e))‖ = rA := by simp [b, norm_mul, abs_of_pos (hρU.1 _).1, hα_norm]
      have hbB : ‖b (.inr (r e))‖ = rB := by simp [b, norm_mul, abs_of_pos (hρU.1 _).1, hα_norm]
      rw [h1, hbA, hbB, hre]; ring
    nlinarith [norm_nonneg (b (.inl (l e)) - b (.inr (r e)) * wRot ρ e)]
  · intro i j hij
    exact hρU.2.2.2 i j hij
  · intro a1 a2 hEq; by_contra hne; exact hVgood (a1, a2) hne ρ hρV hEq


/-! ### 7. Universal `(k + 1)`-unit-distance convex polygon theorem and upstream corollaries -/

theorem exists_convexIndep_hasNUnitDistanceProperty (k : ℕ) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNUnitDistanceProperty (k + 1) A := by
  classical
  let d : ℕ := 2 * k
  let q : ℕ := 2 * k + 2
  have hq : 2 ≤ q := by omega
  rcases seed_exists_good_eps d q hq with
    ⟨ε, _, hb_ne0, hb_lt1, hb_inj0, hw0_norm, hw0_unit, hw0_im, hHh0⟩
  have hsimple : Function.Injective (fun e : MLE d => (e.1.1, e.1.2)) := by
    intro e1 e2 h; exact Subtype.ext (Prod.ext (congr_arg Prod.fst h) (congr_arg Prod.snd h))
  have hEne : Nonempty (MLE d) := Fintype.card_pos_iff.mp (card_MLE_pos d)
  have hLne : Nonempty (MLL d) := nonempty_MLL d
  have hRne : Nonempty (MLR d) := nonempty_MLR d
  rcases exists_separated_radii_gen (fun e : MLE d => e.1.1) (fun e : MLE d => e.1.2)
      hsimple hEne hLne hRne q (seedPt ε) (fun e => corrW e ε)
      hb_ne0 hb_lt1 hb_inj0 hw0_norm hw0_unit hw0_im hHh0 with
    ⟨b, w, hb_ne, hb_le, hb_inj, hw_norm, hw_unit, hHh, hW_inj⟩
  have hprod := products_of_rotations (fun e : MLE d => e.1.1) (fun e : MLE d => e.1.2)
    hsimple q hq b hb_ne hb_le hb_inj w hw_norm hw_unit hHh hW_inj
  dsimp only at hprod
  set P : Finset ℂ := Finset.univ.image (fun x : (MLL d ⊕ MLR d) × (MLE d → Fin q) =>
    b x.1 * ∏ e : MLE d, w e ^ (x.2 e).val)
  set PR : Finset ℝ² := P.image c2r
  have hPR_card : PR.card = Fintype.card (MLL d ⊕ MLR d) * q ^ Fintype.card (MLE d) := by
    rw [Finset.card_image_of_injective _ c2r_injective, hprod.1]
  have hdeg_gt : 2 * k * PR.card < ∑ p ∈ PR, (PR.filter fun p' => dist p p' = 1).card := by
    have hLpos : 0 < Fintype.card (MLL d) := card_MLL_pos d
    have hEpos : 0 < Fintype.card (MLE d) := card_MLE_pos d
    have hV : Fintype.card (MLL d ⊕ MLR d) = 2 * Fintype.card (MLL d) := by
      rw [Fintype.card_sum, card_MLL_eq_MLR d]; ring
    have hE : Fintype.card (MLE d) = (2 * k + 1) * Fintype.card (MLL d) := by
      simpa [d] using card_MLE_eq d
    have hpow : q ^ Fintype.card (MLE d) = (2 * k + 2) * q ^ (Fintype.card (MLE d) - 1) := by
      have h1 : Fintype.card (MLE d) = (Fintype.card (MLE d) - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
      dsimp [q]; ring
    have hq_pos : 0 < q := by omega
    have hpow_pos : 0 < q ^ (Fintype.card (MLE d) - 1) := pow_pos hq_pos _
    have hq_sub : q - 1 = 2 * k + 1 := by omega
    let M : ℕ := Fintype.card (MLL d) * q ^ (Fintype.card (MLE d) - 1)
    have hM_pos : 0 < M := Nat.mul_pos hLpos hpow_pos
    have h1 : 2 * k * PR.card = (8 * k ^ 2 + 8 * k) * M := by
      dsimp [M]; rw [hPR_card, hV, hpow]; ring
    have h2 : 2 * Fintype.card (MLE d) * (q - 1) * q ^ (Fintype.card (MLE d) - 1) =
        (8 * k ^ 2 + 8 * k + 2) * M := by
      dsimp [M]; rw [hE, hq_sub]; ring
    have hlt_coeff : 8 * k ^ 2 + 8 * k < 8 * k ^ 2 + 8 * k + 2 := by omega
    have h3 : 2 * k * PR.card < 2 * Fintype.card (MLE d) * (q - 1) * q ^ (Fintype.card (MLE d) - 1) := by
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_right hlt_coeff hM_pos
    exact lt_of_lt_of_le h3 hprod.2.2
  rcases exists_min_deg k PR hdeg_gt with ⟨A, hAPR, hAne, hAk1⟩
  have hPR_conv : ConvexIndep (PR : Set ℝ²) := convexIndep_of_Hh hprod.2.1
  have hA_conv : ConvexIndep (A : Set ℝ²) := convexIndep_subset (Finset.coe_subset.mpr hAPR) hPR_conv
  exact ⟨A, hAne, hA_conv, hAk1⟩

private lemma hasNEquidistantProperty_of_unit {n : ℕ} {A : Finset ℝ²}
    (h : HasNUnitDistanceProperty n A) : HasNEquidistantProperty n A :=
  fun p hp => ⟨1, by norm_num, h p hp⟩

private lemma hasNUnitDistanceProperty_mono {m n : ℕ} {A : Finset ℝ²}
    (hmn : m ≤ n) (h : HasNUnitDistanceProperty n A) : HasNUnitDistanceProperty m A :=
  fun p hp => le_trans hmn (h p hp)

end UniversalUnitDistanceProof

theorem erdos_97_negated_main :
    ¬ ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬HasNEquidistantProperty 4 A := by
  intro hall
  rcases exists_convexIndep_hasNUnitDistanceProperty 3 with ⟨A, hne, hconv, h4⟩
  exact hall A hne hconv (hasNEquidistantProperty_of_unit h4)

theorem erdos_97.variants.three_equidistant :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNEquidistantProperty 3 A := by
  rcases exists_convexIndep_hasNUnitDistanceProperty 2 with ⟨A, hne, hconv, h3⟩
  exact ⟨A, hne, hconv, hasNEquidistantProperty_of_unit h3⟩

theorem erdos_97.variants.k_equidistant_negated_main :
    ¬ ∃ k : ℕ, ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬HasNEquidistantProperty k A := by
  rintro ⟨k, hk⟩
  rcases exists_convexIndep_hasNUnitDistanceProperty k with ⟨A, hne, hconv, hk1⟩
  exact hk A hne hconv
    (hasNEquidistantProperty_of_unit (hasNUnitDistanceProperty_mono (Nat.le_succ k) hk1))

theorem erdos_97.variants.three_unit_distance :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNUnitDistanceProperty 3 A :=
  exists_convexIndep_hasNUnitDistanceProperty 2

/-! ### 8. Euclidean Rhombus Midpoint Cut Obstruction (`K_{2,2}`-freeness) and Universal `2(k(k-1)+1)` Cut Lower Bound -/

section CutLowerBounds

private lemma sq_dist_eq_one_coords {x y : ℝ²} (h : dist x y = 1) :
    (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by
  have hsq : dist x y ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two] at hsq
  simpa only [Real.dist_eq, sq_abs] using hsq

theorem isCut_no_unit_rhombus {V A B : Finset ℝ²} (hcut : IsCut V A B)
    {a1 a2 b1 b2 : ℝ²} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (hb1 : b1 ∈ B) (hb2 : b2 ∈ B)
    (ha : a1 ≠ a2) (hb : b1 ≠ b2) :
    ¬ (dist a1 b1 = 1 ∧ dist a1 b2 = 1 ∧ dist a2 b1 = 1 ∧ dist a2 b2 = 1) := by
  rintro ⟨h11, h12, h21, h22⟩
  have e11 := sq_dist_eq_one_coords h11
  have e12 := sq_dist_eq_one_coords h12
  have e21 := sq_dist_eq_one_coords h21
  have e22 := sq_dist_eq_one_coords h22
  have hu_nz : (a1 0 - a2 0) ^ 2 + (a1 1 - a2 1) ^ 2 ≠ 0 := by
    intro h0
    apply ha
    ext i; fin_cases i
    · nlinarith [sq_nonneg (a1 0 - a2 0), sq_nonneg (a1 1 - a2 1)]
    · nlinarith [sq_nonneg (a1 0 - a2 0), sq_nonneg (a1 1 - a2 1)]
  have hv_nz : (b1 0 - b2 0) ^ 2 + (b1 1 - b2 1) ^ 2 ≠ 0 := by
    intro h0
    apply hb
    ext i; fin_cases i
    · nlinarith [sq_nonneg (b1 0 - b2 0), sq_nonneg (b1 1 - b2 1)]
    · nlinarith [sq_nonneg (b1 0 - b2 0), sq_nonneg (b1 1 - b2 1)]
  set u0 : ℝ := a1 0 - a2 0
  set u1 : ℝ := a1 1 - a2 1
  set v0 : ℝ := b1 0 - b2 0
  set v1 : ℝ := b1 1 - b2 1
  set w0 : ℝ := a1 0 + a2 0 - (b1 0 + b2 0)
  set w1 : ℝ := a1 1 + a2 1 - (b1 1 + b2 1)
  have huv : u0 * v0 + u1 * v1 = 0 := by
    dsimp [u0, u1, v0, v1]; linarith
  have huw : u0 * w0 + u1 * w1 = 0 := by
    dsimp [u0, u1, w0, w1]; linarith
  have hvw : v0 * w0 + v1 * w1 = 0 := by
    dsimp [v0, v1, w0, w1]; linarith
  have hdet_sq : (u0 * v1 - u1 * v0) ^ 2 = (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by
    linear_combination -((u0 * v0 + u1 * v1) * huv)
  have hdet_nz : u0 * v1 - u1 * v0 ≠ 0 := by
    intro hd
    have hprod_nz : (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) ≠ 0 := mul_ne_zero hu_nz hv_nz
    rw [hd, zero_pow (by norm_num)] at hdet_sq
    exact hprod_nz hdet_sq.symm
  have hw0 : w0 = 0 := by
    have hc : (u0 * v1 - u1 * v0) * w0 = 0 := by
      linear_combination v1 * huw - u1 * hvw
    exact (mul_eq_zero.mp hc).resolve_left hdet_nz
  have hw1 : w1 = 0 := by
    have hc : (u0 * v1 - u1 * v0) * w1 = 0 := by
      linear_combination -v0 * huw + u0 * hvw
    exact (mul_eq_zero.mp hc).resolve_left hdet_nz
  let mA : ℝ² := (1 / 2 : ℝ) • a1 + (1 / 2 : ℝ) • a2
  let mB : ℝ² := (1 / 2 : ℝ) • b1 + (1 / 2 : ℝ) • b2
  have hm_eq : mA = mB := by
    ext i; fin_cases i
    · simp only [mA, mB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [w0] at hw0; linarith
    · simp only [mA, mB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [w1] at hw1; linarith
  have hmA : mA ∈ convexHull ℝ (A : Set ℝ²) :=
    (convex_convexHull ℝ (A : Set ℝ²)) (subset_convexHull ℝ (A : Set ℝ²) ha1)
      (subset_convexHull ℝ (A : Set ℝ²) ha2) (by norm_num) (by norm_num) (by norm_num)
  have hmB : mB ∈ convexHull ℝ (B : Set ℝ²) :=
    (convex_convexHull ℝ (B : Set ℝ²)) (subset_convexHull ℝ (B : Set ℝ²) hb1)
      (subset_convexHull ℝ (B : Set ℝ²) hb2) (by norm_num) (by norm_num) (by norm_num)
  rw [hm_eq] at hmA
  exact Set.disjoint_left.mp hcut.2.2 hmA hmB

private lemma isCut_side_card_ge {V A B : Finset ℝ²} (hcut : IsCut V A B)
    (k : ℕ) (hk : 1 ≤ k) (hA : A.Nonempty)
    (hAB : HasNUnitDistancePointsOn k B A) (hBA : HasNUnitDistancePointsOn k A B) :
    k * (k - 1) + 1 ≤ A.card := by
  classical
  rcases hA with ⟨a0, ha0⟩
  let N : Finset ℝ² := B.filter (fun b => dist a0 b = 1)
  have hN_card : k ≤ N.card := hAB a0 ha0
  let F : ℝ² → Finset ℝ² := fun b => (A.erase a0).filter (fun a => dist b a = 1)
  have hF_card : ∀ b ∈ N, k - 1 ≤ (F b).card := by
    intro b hbN
    have hbB : b ∈ B := (Finset.mem_filter.mp hbN).1
    have hdegB : k ≤ (A.filter fun a => dist b a = 1).card := hBA b hbB
    have hsub : A.filter (fun a => dist b a = 1) ⊆ insert a0 (F b) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      by_cases ha_eq : a = a0
      · subst ha_eq; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha_eq, ha.1⟩, ha.2⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le a0 (F b))
    omega
  have hdisj : (N : Set ℝ²).PairwiseDisjoint F := by
    intro b1 hb1 b2 hb2 hne
    rw [Finset.disjoint_left]
    intro a haF1 haF2
    rw [Finset.mem_coe] at hb1 hb2
    have hb1_filt := Finset.mem_filter.mp hb1
    have hb2_filt := Finset.mem_filter.mp hb2
    have ha1_filt := Finset.mem_filter.mp haF1
    have ha2_filt := Finset.mem_filter.mp haF2
    have ha_er := Finset.mem_erase.mp ha1_filt.1
    exact isCut_no_unit_rhombus hcut ha0 ha_er.2 hb1_filt.1 hb2_filt.1 ha_er.1.symm hne
      ⟨hb1_filt.2, hb2_filt.2, by rw [dist_comm]; exact ha1_filt.2, by rw [dist_comm]; exact ha2_filt.2⟩
  have hbi_sub : N.biUnion F ⊆ A.erase a0 := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨b, _, hab⟩
    exact (Finset.mem_filter.mp hab).1
  have hsum_le : N.card * (k - 1) ≤ (A.erase a0).card := by
    calc N.card * (k - 1)
        = ∑ _b ∈ N, (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ b ∈ N, (F b).card := Finset.sum_le_sum hF_card
      _ = (N.biUnion F).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (A.erase a0).card := Finset.card_le_card hbi_sub
  have hmul_le : k * (k - 1) ≤ N.card * (k - 1) := Nat.mul_le_mul_right (k - 1) hN_card
  have hA_er : (A.erase a0).card + 1 = A.card := Finset.card_erase_add_one ha0
  omega

theorem isCut_hasNUnitDistance_card_ge {V A B : Finset ℝ²} (hcut : IsCut V A B)
    (k : ℕ) (hk : 1 ≤ k) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : HasNUnitDistancePointsOn k B A) (hBA : HasNUnitDistancePointsOn k A B) :
    2 * (k * (k - 1) + 1) ≤ V.card := by
  have hcut_symm : IsCut V B A :=
    ⟨by rw [Finset.union_comm]; exact hcut.1, hcut.2.1.symm, hcut.2.2.symm⟩
  have h1 : k * (k - 1) + 1 ≤ A.card := isCut_side_card_ge hcut k hk hA hAB hBA
  have h2 : k * (k - 1) + 1 ≤ B.card := isCut_side_card_ge hcut_symm k hk hB hBA hAB
  have hV : V.card = A.card + B.card := by
    rw [← hcut.1, Finset.card_union_of_disjoint hcut.2.1]
  omega

theorem isCut_two_unit_card_ge_six {V A B : Finset ℝ²} (hcut : IsCut V A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : HasNUnitDistancePointsOn 2 B A) (hBA : HasNUnitDistancePointsOn 2 A B) :
    6 ≤ V.card := by
  simpa using isCut_hasNUnitDistance_card_ge hcut 2 (by norm_num) hA hB hAB hBA

theorem isCut_three_unit_card_ge_fourteen {V A B : Finset ℝ²} (hcut : IsCut V A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : HasNUnitDistancePointsOn 3 B A) (hBA : HasNUnitDistancePointsOn 3 A B) :
    14 ≤ V.card := by
  simpa using isCut_hasNUnitDistance_card_ge hcut 3 (by norm_num) hA hB hAB hBA

end CutLowerBounds

end Erdos97
