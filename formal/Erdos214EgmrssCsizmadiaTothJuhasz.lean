import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Congruence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-
Formal proof of three `research solved` theorems in
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/214.lean`):

1. `Erdos214.erdos_214.variants.csizmadia_toth : ¬ HasRedCopies 8`
   (Csizmadia and Toth 1994, J. Combin. Theory Ser. A 65, 302-306)
2. `Erdos214.erdos_214.variants.juhasz_twelve_points : ¬ HasRedCopies 12`
   (Juhasz 1979, J. Combin. Theory Ser. A 27, 152-160)
3. `Erdos214.erdos_214.variants.egmrss : 3 ≤ k ∧ k ≤ 10 ^ 12`
   (Erdos, Graham, Montgomery, Rothschild, Spencer, and Straus 1975, Colloq. Math. Soc. J. Bolyai 10, 529-557)

What this file proves:
- Unconditional universal proofs in Lean 4 + Mathlib (zero unproven goals, zero custom assumptions,
  zero `decide` on finite numeric grids for the geometric theorems; finite `Fin` index bounds only).
- `HasRedCopies 3` is proved universally for every unit-distance-avoiding set `S` and every
  3-point configuration `K` via a purely algebraic 7-vertex Moser spindle translation and
  the `3 * 7 = 21` pigeonhole principle (`6 < 7`).
- `¬ HasRedCopies 8` is proved via the side-2 triangular lattice open-disk packing of radius `1/2`
  and the regular heptagon of radius `9/10` plus its center.

What this file does NOT prove:
- `erdos_214.variants.juhasz : HasRedCopies 4` (Juhasz's 4-point theorem) and
  `erdos_214.variants.bounds : 4 ≤ k ∧ k ≤ 7` (which requires `HasRedCopies 4` for `4 ≤ k`,
  though `k ≤ 7` is established here as `k_le_seven`).
-/

set_option linter.unusedVariables true

namespace Erdos214

open scoped Congruent

/-- Standard notation matching `FormalConjecturesForMathlib/Geometry/2d.lean`. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Exact definition from `FormalConjectures/ErdosProblems/214.lean`. -/
def UnitDistanceAvoiding (S : Set ℝ²) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

/-- Exact definition from `FormalConjectures/ErdosProblems/214.lean`. -/
def HasRedCopies (n : ℕ) : Prop :=
  ∀ S : Set ℝ², UnitDistanceAvoiding S →
    ∀ K : Fin n → ℝ², Function.Injective K →
      ∃ p : Fin n → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ K)

/-- Exact definition from `FormalConjectures/ErdosProblems/214.lean`. -/
noncomputable def k : ℕ := sSup {n | HasRedCopies n}

section Auxiliary

/-- Construct a point in `ℝ²` from coordinates. -/
noncomputable def pt (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

lemma norm_sq_eq (v : ℝ²) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma dist_sq_eq (u v : ℝ²) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl

lemma inner_eq (u v : ℝ²) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Unit vector at angle `φ`. -/
noncomputable def unitVec (φ : ℝ) : ℝ² := pt (Real.cos φ) (Real.sin φ)

lemma norm_unitVec (φ : ℝ) : ‖unitVec φ‖ = 1 := by
  have hsq : ‖unitVec φ‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp [unitVec, Real.cos_sq_add_sin_sq]
  have hnn : 0 ≤ ‖unitVec φ‖ := norm_nonneg (unitVec φ)
  nlinarith only [hsq, hnn]

lemma inner_unitVec (α β : ℝ) : inner ℝ (unitVec α) (unitVec β) = Real.cos (α - β) := by
  rw [inner_eq]
  simp only [unitVec, pt_zero, pt_one, Real.cos_sub]

lemma exists_unitVec_of_norm_eq_one (u : ℝ²) (hu : ‖u‖ = 1) :
    ∃ θ : ℝ, u = unitVec θ := by
  have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have := norm_sq_eq u
    rw [hu] at this
    linarith
  have hu1_sq : 0 ≤ (u 1) ^ 2 := sq_nonneg (u 1)
  have hu0_ge : -1 ≤ u 0 := by nlinarith only [hsq, hu1_sq]
  have hu0_le : u 0 ≤ 1 := by nlinarith only [hsq, hu1_sq]
  have h1m : 0 ≤ 1 - u 0 ^ 2 := by linarith only [hsq, hu1_sq]
  have hsin_sq : (Real.sin (Real.arccos (u 0))) ^ 2 = (u 1) ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt h1m]
    linarith only [hsq]
  have hsin_nn : 0 ≤ Real.sin (Real.arccos (u 0)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  by_cases h1 : 0 ≤ u 1
  · refine ⟨Real.arccos (u 0), ?_⟩
    ext i
    fin_cases i
    · simp [unitVec, Real.cos_arccos hu0_ge hu0_le]
    · change u 1 = Real.sin (Real.arccos (u 0))
      nlinarith only [hsin_sq, hsin_nn, h1]
  · refine ⟨-Real.arccos (u 0), ?_⟩
    ext i
    fin_cases i
    · simp [unitVec, Real.cos_neg, Real.cos_arccos hu0_ge hu0_le]
    · change u 1 = Real.sin (-Real.arccos (u 0))
      rw [Real.sin_neg]
      have h1' : u 1 < 0 := lt_of_not_ge h1
      nlinarith only [hsin_sq, hsin_nn, h1']

/-- Triangular lattice of side length 2: `L m n = (2m + n, √3 * n)`. -/
noncomputable def L (m n : ℤ) : ℝ² :=
  pt (2 * (m : ℝ) + (n : ℝ)) (Real.sqrt 3 * (n : ℝ))

lemma L_add (m₁ n₁ m₂ n₂ : ℤ) : L (m₁ + m₂) (n₁ + n₂) = L m₁ n₁ + L m₂ n₂ := by
  ext i
  fin_cases i
  · simp [L, pt]; ring
  · simp [L, pt]; ring

lemma L_sub (m₁ n₁ m₂ n₂ : ℤ) : L (m₁ - m₂) (n₁ - n₂) = L m₁ n₁ - L m₂ n₂ := by
  ext i
  fin_cases i
  · simp [L, pt]; ring
  · simp [L, pt]; ring

lemma int_sq_ge_one_of_ne_zero {z : ℤ} (hz : z ≠ 0) : (1 : ℤ) ≤ z ^ 2 := by
  have h : z ≤ -1 ∨ 1 ≤ z := by omega
  rcases h with h | h
  · nlinarith only [h]
  · nlinarith only [h]

lemma dist_L_ge_two {m₁ n₁ m₂ n₂ : ℤ} (h : m₁ ≠ m₂ ∨ n₁ ≠ n₂) :
    2 ≤ dist (L m₁ n₁) (L m₂ n₂) := by
  set a : ℤ := m₁ - m₂
  set b : ℤ := n₁ - n₂
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    rcases h with hm | hn
    · left; exact sub_ne_zero.mpr hm
    · right; exact sub_ne_zero.mpr hn
  have hint : (1 : ℤ) ≤ a ^ 2 + a * b + b ^ 2 := by
    by_cases hb : b = 0
    · rcases hab with ha | hb'
      · have ha2 : (1 : ℤ) ≤ a ^ 2 := int_sq_ge_one_of_ne_zero ha
        rw [hb]; linarith only [ha2]
      · exact False.elim (hb' hb)
    · have hb2 : (1 : ℤ) ≤ b ^ 2 := int_sq_ge_one_of_ne_zero hb
      have hsq_nn : (0 : ℤ) ≤ (2 * a + b) ^ 2 := sq_nonneg (2 * a + b)
      have h4 : (3 : ℤ) ≤ (2 * a + b) ^ 2 + 3 * b ^ 2 := by linarith only [hb2, hsq_nn]
      have h4eq : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 * (a ^ 2 + a * b + b ^ 2) := by ring
      omega
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdist_sq : 4 ≤ dist (L m₁ n₁) (L m₂ n₂) ^ 2 := by
    rw [dist_sq_eq]
    simp only [L, pt_zero, pt_one]
    have hreal : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
      exact_mod_cast hint
    have ha_eq : (a : ℝ) = (m₁ : ℝ) - (m₂ : ℝ) := by push_cast [a]; ring
    have hb_eq : (b : ℝ) = (n₁ : ℝ) - (n₂ : ℝ) := by push_cast [b]; ring
    have hid :
        (2 * (m₁ : ℝ) + (n₁ : ℝ) - (2 * (m₂ : ℝ) + (n₂ : ℝ))) ^ 2 +
        (Real.sqrt 3 * (n₁ : ℝ) - Real.sqrt 3 * (n₂ : ℝ)) ^ 2 =
        4 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := by
      rw [ha_eq, hb_eq]
      calc
        (2 * (m₁ : ℝ) + (n₁ : ℝ) - (2 * (m₂ : ℝ) + (n₂ : ℝ))) ^ 2 +
            (Real.sqrt 3 * (n₁ : ℝ) - Real.sqrt 3 * (n₂ : ℝ)) ^ 2
          = (2 * ((m₁ : ℝ) - (m₂ : ℝ)) + ((n₁ : ℝ) - (n₂ : ℝ))) ^ 2 +
            (Real.sqrt 3) ^ 2 * ((n₁ : ℝ) - (n₂ : ℝ)) ^ 2 := by ring
        _ = (2 * ((m₁ : ℝ) - (m₂ : ℝ)) + ((n₁ : ℝ) - (n₂ : ℝ))) ^ 2 +
            3 * ((n₁ : ℝ) - (n₂ : ℝ)) ^ 2 := by rw [hsq3]
        _ = 4 * (((m₁ : ℝ) - (m₂ : ℝ)) ^ 2 + ((m₁ : ℝ) - (m₂ : ℝ)) * ((n₁ : ℝ) - (n₂ : ℝ)) +
            ((n₁ : ℝ) - (n₂ : ℝ)) ^ 2) := by ring
    rw [hid]
    linarith only [hreal]
  have hd_nn : 0 ≤ dist (L m₁ n₁) (L m₂ n₂) := dist_nonneg
  nlinarith only [hdist_sq, hd_nn]

/-- The blue set: union of open disks of radius `1/2` centered at `L m n`. -/
def blueSet : Set ℝ² := { x | ∃ m n : ℤ, dist x (L m n) < 1 / 2 }

lemma blueSet_unitDistanceAvoiding : UnitDistanceAvoiding blueSet := by
  intro x hx y hy
  rcases hx with ⟨m₁, n₁, hx1⟩
  rcases hy with ⟨m₂, n₂, hy1⟩
  by_cases hmn : m₁ = m₂ ∧ n₁ = n₂
  · rcases hmn with ⟨rfl, rfl⟩
    have htri : dist x y ≤ dist x (L m₁ n₁) + dist (L m₁ n₁) y := dist_triangle x (L m₁ n₁) y
    rw [dist_comm (L m₁ n₁) y] at htri
    linarith
  · have hne : m₁ ≠ m₂ ∨ n₁ ≠ n₂ := by
      by_contra h
      push Not at h
      exact hmn h
    have h2 : 2 ≤ dist (L m₁ n₁) (L m₂ n₂) := dist_L_ge_two hne
    have htri1 : dist (L m₁ n₁) (L m₂ n₂) ≤ dist (L m₁ n₁) x + dist x (L m₂ n₂) :=
      dist_triangle _ _ _
    have htri2 : dist x (L m₂ n₂) ≤ dist x y + dist y (L m₂ n₂) := dist_triangle _ _ _
    rw [dist_comm (L m₁ n₁) x] at htri1
    linarith

lemma blueSet_translate (x : ℝ²) (m n : ℤ) :
    (x - L m n) ∈ blueSet ↔ x ∈ blueSet := by
  constructor
  · rintro ⟨m', n', h⟩
    refine ⟨m' + m, n' + n, ?_⟩
    have hsub : x - L (m' + m) (n' + n) = (x - L m n) - L m' n' := by
      rw [L_add]; abel
    rw [dist_eq_norm, hsub, ← dist_eq_norm]
    exact h
  · rintro ⟨m', n', h⟩
    refine ⟨m' - m, n' - n, ?_⟩
    have hsub : (x - L m n) - L (m' - m) (n' - n) = x - L m' n' := by
      rw [L_sub]; abel
    rw [dist_eq_norm, hsub, ← dist_eq_norm]
    exact h

lemma blueSet_reflect (x : ℝ²) : (L 1 1 - x) ∈ blueSet ↔ x ∈ blueSet := by
  constructor
  · rintro ⟨m', n', h⟩
    refine ⟨1 - m', 1 - n', ?_⟩
    have hsub : x - L (1 - m') (1 - n') = -((L 1 1 - x) - L m' n') := by
      rw [L_sub]; abel
    rw [dist_eq_norm, hsub, norm_neg, ← dist_eq_norm]
    exact h
  · rintro ⟨m', n', h⟩
    refine ⟨1 - m', 1 - n', ?_⟩
    have hsub : (L 1 1 - x) - L (1 - m') (1 - n') = -(x - L m' n') := by
      rw [L_sub]; abel
    rw [dist_eq_norm, hsub, norm_neg, ← dist_eq_norm]
    exact h

/-- Helper: a differentiable function with `g 0 = 0` and `g' s ≥ 0` on `[0, ∞)` is `≥ 0` on `[0, ∞)`. -/
lemma nonneg_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hd : ∀ s : ℝ, HasDerivAt g (g' s) s)
    (hnn : ∀ s : ℝ, 0 ≤ s → 0 ≤ g' s) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hd s).deriv]
      exact hnn s (le_of_lt (by simpa using hs))
  have h0x : g 0 ≤ g x := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
  linarith

/-- Degree-6 Taylor lower bound for cosine on `[0, ∞)`. -/
lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := fun t _ =>
    Real.one_sub_sq_div_two_le_cos
  have h2 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    have h := nonneg_of_hasDerivAt_nonneg
      (g := fun s => Real.sin s - (s - s ^ 3 / 6))
      (g' := fun s => Real.cos s - (1 - s ^ 2 / 2))
      (by simp)
      (fun s => by
        have hd : HasDerivAt (fun u => Real.sin u - (u - u ^ 3 / 6))
            (Real.cos s - (1 - ((3 : ℕ) : ℝ) * s ^ (3 - 1) / 6)) s :=
          (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))
        exact hd.congr_deriv (by norm_num; ring))
      (fun s hs => by linarith [h1 s hs]) ht
    linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have h := nonneg_of_hasDerivAt_nonneg
      (g := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
      (g' := fun s => Real.sin s - (s - s ^ 3 / 6))
      (by simp)
      (fun s => by
        have hd : HasDerivAt (fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
            (((0 - ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2) + ((4 : ℕ) : ℝ) * s ^ (4 - 1) / 24) - (-Real.sin s)) s :=
          (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
            ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
        exact hd.congr_deriv (by norm_num; ring))
      (fun s hs => by linarith [h2 s hs]) ht
    linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
    intro t ht
    have h := nonneg_of_hasDerivAt_nonneg
      (g := fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
      (g' := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
      (by simp)
      (fun s => by
        have hd : HasDerivAt (fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
            (((1 - ((3 : ℕ) : ℝ) * s ^ (3 - 1) / 6) + ((5 : ℕ) : ℝ) * s ^ (5 - 1) / 120) - Real.cos s) s :=
          (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
            ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)
        exact hd.congr_deriv (by norm_num; ring))
      (fun s hs => by linarith [h3 s hs]) ht
    linarith
  have h5 := nonneg_of_hasDerivAt_nonneg
    (g := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
    (g' := fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
    (by simp)
    (fun s => by
      have hd : HasDerivAt (fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
          ((-Real.sin s) - (((0 - ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2) + ((4 : ℕ) : ℝ) * s ^ (4 - 1) / 24) -
            ((6 : ℕ) : ℝ) * s ^ (6 - 1) / 720)) s :=
        (Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s (1 : ℝ)).sub
          ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
          ((hasDerivAt_pow 6 s).div_const 720))
      exact hd.congr_deriv (by norm_num; ring))
    (fun s hs => by linarith [h4 s hs]) hx
  linarith

lemma cos_pi_div_seven_gt : (9 : ℝ) / 10 < Real.cos (Real.pi / 7) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_le : Real.pi / 7 ≤ 0.4488 := by linarith
  have hx_nn : 0 ≤ Real.pi / 7 := by positivity
  have hanti : Real.cos 0.4488 ≤ Real.cos (Real.pi / 7) := by
    apply Real.antitoneOn_cos
    · exact ⟨hx_nn, by linarith [Real.pi_pos]⟩
    · exact ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    · exact hx_le
  have htay := cos_ge_taylor6 (x := (0.4488 : ℝ)) (by norm_num)
  norm_num at htay
  linarith

lemma cos_pi_div_ten_gt : (85 : ℝ) / 90 < Real.cos (Real.pi / 10) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1 : 1 - (Real.pi / 10) ^ 2 / 2 ≤ Real.cos (Real.pi / 10) :=
    Real.one_sub_sq_div_two_le_cos
  have hsq : (Real.pi / 10) ^ 2 < (0.3142 : ℝ) ^ 2 := by nlinarith only [hpi, hpi_pos]
  linarith only [h1, hsq]

/-- Cosine of angle difference gives squared distance between `c + R • unitVec φ` and `v`. -/
lemma dist_circle_sq (c v : ℝ²) (R d ψ φ : ℝ)
    (hd : v - c = d • unitVec ψ) :
    dist (c + R • unitVec φ) v ^ 2 = d ^ 2 + R ^ 2 - 2 * d * R * Real.cos (φ - ψ) := by
  have hdiff : (c + R • unitVec φ) - v = R • unitVec φ - d • unitVec ψ := by
    rw [← hd]; abel
  rw [dist_eq_norm, hdiff, norm_sub_sq_real]
  rw [norm_smul, norm_smul, norm_unitVec, norm_unitVec, mul_one, mul_one]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rw [inner_smul_left, inner_smul_right, inner_unitVec]
  simp only [RCLike.conj_to_real]
  ring

/-- Every angle `α` has a heptagon multiple `j * (2π/7)` within `π/7` modulo `2π`. -/
lemma exists_heptagon_close (α : ℝ) :
    ∃ (j : Fin 7) (k : ℤ), |α + (j : ℕ) * (2 * Real.pi / 7) - 2 * Real.pi * (k : ℝ)| ≤ Real.pi / 7 := by
  have hδ : 0 < 2 * Real.pi / 7 := by positivity
  let x : ℝ := -α / (2 * Real.pi / 7)
  let n : ℤ := ⌊x + 1 / 2⌋
  have hn_le : (n : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hn_gt : x + 1 / 2 - 1 < (n : ℝ) := Int.sub_one_lt_floor (x + 1 / 2)
  have habs : |(n : ℝ) - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  let r : ℤ := n % 7
  let q : ℤ := n / 7
  have hr_nn : 0 ≤ r := Int.emod_nonneg n (by decide)
  have hr_lt : r < 7 := Int.emod_lt_of_pos n (by decide)
  have hdiv : n = 7 * q + r := by omega
  let j : Fin 7 := ⟨r.toNat, by omega⟩
  have hj_eq : ((j : ℕ) : ℝ) = (r : ℝ) := by
    have : (j : ℕ) = r.toNat := rfl
    rw [this]
    exact_mod_cast Int.toNat_of_nonneg hr_nn
  refine ⟨j, -q, ?_⟩
  have hx_eq : x * (2 * Real.pi / 7) = -α := div_mul_cancel₀ (-α) (ne_of_gt hδ)
  have hn_eq : (n : ℝ) = 7 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
  have hval :
      α + ((j : ℕ) : ℝ) * (2 * Real.pi / 7) - 2 * Real.pi * ((-q : ℤ) : ℝ) =
      ((n : ℝ) - x) * (2 * Real.pi / 7) := by
    rw [hj_eq, Int.cast_neg, hn_eq]
    calc α + (r : ℝ) * (2 * Real.pi / 7) - 2 * Real.pi * -(q : ℝ)
        = (7 * (q : ℝ) + (r : ℝ)) * (2 * Real.pi / 7) - (-α) := by ring
      _ = (7 * (q : ℝ) + (r : ℝ)) * (2 * Real.pi / 7) - x * (2 * Real.pi / 7) := by rw [hx_eq]
      _ = (7 * (q : ℝ) + (r : ℝ) - x) * (2 * Real.pi / 7) := by ring
  rw [hval, abs_mul, abs_of_pos hδ]
  nlinarith only [habs, hδ]

/-- Cosine lower bound from closeness modulo `2π`. -/
lemma cos_ge_of_abs_sub_two_pi_le {a b : ℝ} {k : ℤ} (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi)
    (hab : |a - 2 * Real.pi * (k : ℝ)| ≤ b) : Real.cos b ≤ Real.cos a := by
  have hper : Real.cos a = Real.cos (a - (k : ℝ) * (2 * Real.pi)) := by
    rw [Real.cos_sub_int_mul_two_pi]
  rw [hper, show a - (k : ℝ) * (2 * Real.pi) = a - 2 * Real.pi * (k : ℝ) by ring]
  conv_rhs => rw [← Real.cos_abs]
  exact Real.antitoneOn_cos ⟨abs_nonneg _, le_trans hab hbπ⟩ ⟨hb0, hbπ⟩ hab

/-- Case A: if `dist c v ≤ √(5/4)` for some lattice point `v = L m n`, then either `c ∈ blueSet`
    or some heptagon vertex `c + (9/10) • unitVec (θ + j * 2π/7)` is in `blueSet`. -/
lemma cover_caseA (c : ℝ²) (m n : ℤ) (θ : ℝ)
    (hd_sq : dist c (L m n) ^ 2 ≤ 5 / 4) :
    c ∈ blueSet ∨ ∃ j : Fin 7, (c + ((9 : ℝ) / 10) • unitVec (θ + (j : ℕ) * (2 * Real.pi / 7))) ∈ blueSet := by
  set v := L m n
  set d := dist c v
  by_cases hd_small : d < 1 / 2
  · exact Or.inl ⟨m, n, hd_small⟩
  · right
    have hd_ge : 1 / 2 ≤ d := not_lt.mp hd_small
    have hd_pos : 0 < d := by linarith
    have hd_le : d ≤ 28 / 25 := by nlinarith only [hd_sq, hd_pos]
    have hnorm_u : ‖(1 / d) • (v - c)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm, dist_comm]
      exact one_div_mul_cancel (ne_of_gt hd_pos)
    obtain ⟨ψ, hψ⟩ := exists_unitVec_of_norm_eq_one _ hnorm_u
    have hvc : v - c = d • unitVec ψ := by
      rw [← hψ, smul_smul, mul_one_div_cancel (ne_of_gt hd_pos), one_smul]
    obtain ⟨j, k, hk⟩ := exists_heptagon_close (θ - ψ)
    refine ⟨j, m, n, ?_⟩
    set φ := θ + ((j : ℕ) : ℝ) * (2 * Real.pi / 7)
    have hcos_ge : Real.cos (Real.pi / 7) ≤ Real.cos (φ - ψ) := by
      apply cos_ge_of_abs_sub_two_pi_le (k := k) (by positivity) (by linarith [Real.pi_pos])
      simpa [φ, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hk
    have hcos_gt : (9 : ℝ) / 10 < Real.cos (φ - ψ) := lt_of_lt_of_le cos_pi_div_seven_gt hcos_ge
    have hdist_sq : dist (c + ((9 : ℝ) / 10) • unitVec φ) v ^ 2 < (1 / 2) ^ 2 := by
      rw [dist_circle_sq c v (9 / 10) d ψ φ hvc]
      have hquad : (d - 1 / 2) * (d - 28 / 25) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      nlinarith only [hd_pos, hcos_gt, hquad]
    have hnn : 0 ≤ dist (c + ((9 : ℝ) / 10) • unitVec φ) v := dist_nonneg
    nlinarith only [hdist_sq, hnn]

/-- Helper: given `v - c = d • unitVec ψ` with `1/2 ≤ d ≤ 5/4` and `|φ - ψ - 2πk| ≤ π/10`,
    the point `c + (9/10) • unitVec φ` lies in the disk around `v`. -/
lemma hit_disk_of_angle_le_pi_div_ten (c v : ℝ²) (d ψ φ : ℝ) (k : ℤ)
    (hd_ge : 1 / 2 ≤ d) (hd_le : d ≤ 5 / 4)
    (hvc : v - c = d • unitVec ψ)
    (hang : |φ - ψ - 2 * Real.pi * (k : ℝ)| ≤ Real.pi / 10) :
    dist (c + ((9 : ℝ) / 10) • unitVec φ) v < 1 / 2 := by
  have hcos_ge : Real.cos (Real.pi / 10) ≤ Real.cos (φ - ψ) :=
    cos_ge_of_abs_sub_two_pi_le (k := k) (by positivity) (by linarith [Real.pi_pos]) hang
  have hcos_gt : (85 : ℝ) / 90 < Real.cos (φ - ψ) := lt_of_lt_of_le cos_pi_div_ten_gt hcos_ge
  have hdist_sq : dist (c + ((9 : ℝ) / 10) • unitVec φ) v ^ 2 < (1 / 2) ^ 2 := by
    rw [dist_circle_sq c v (9 / 10) d ψ φ hvc]
    have hquad : (d - 1 / 2) * (d - 5 / 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hq2 : d ^ 2 - (17 / 10 : ℝ) * d + 56 / 100 < 0 := by
      have hpoly : d ^ 2 - (17 / 10 : ℝ) * d + 56 / 100 =
          (d - 1 / 2) * (d - 5 / 4) + (1 / 20 : ℝ) * d - 13 / 200 := by ring
      rw [hpoly]
      linarith only [hquad, hd_le]
    nlinarith only [hd_ge, hcos_gt, hq2]
  have hnn : 0 ≤ dist (c + ((9 : ℝ) / 10) • unitVec φ) v := dist_nonneg
  nlinarith only [hdist_sq, hnn]

/-- Unit vector rotation lemma: if `‖u‖ = ‖v‖ = 1`, `inner u v = cos Δ`, `u 0 * v 1 - u 1 * v 0 > 0`,
    and `0 ≤ Δ ≤ π`, then `u = unitVec ψ` implies `v = unitVec (ψ + Δ)`. -/
lemma unitVec_add_of_inner_and_det (u v : ℝ²) (ψ Δ : ℝ)
    (hu : u = unitVec ψ) (hv : ‖v‖ = 1)
    (hinn : inner ℝ u v = Real.cos Δ)
    (hdet : 0 < u 0 * v 1 - u 1 * v 0)
    (hΔ0 : 0 ≤ Δ) (hΔπ : Δ ≤ Real.pi) :
    v = unitVec (ψ + Δ) := by
  have hsin_nn : 0 ≤ Real.sin Δ := Real.sin_nonneg_of_nonneg_of_le_pi hΔ0 hΔπ
  have hv_sq : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
    have := norm_sq_eq v; rw [hv] at this; linarith
  have hcs : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  have h1 : Real.cos ψ * v 0 + Real.sin ψ * v 1 = Real.cos Δ := by
    rw [hu, inner_eq] at hinn
    simpa [unitVec] using hinn
  have hdet' : 0 < Real.cos ψ * v 1 - Real.sin ψ * v 0 := by
    rw [hu] at hdet
    simpa [unitVec] using hdet
  have h2sq : (Real.cos ψ * v 1 - Real.sin ψ * v 0) ^ 2 = Real.sin Δ ^ 2 := by
    have hcsΔ : Real.cos Δ ^ 2 + Real.sin Δ ^ 2 = 1 := Real.cos_sq_add_sin_sq Δ
    have hid : (Real.cos ψ * v 0 + Real.sin ψ * v 1) ^ 2 +
        (Real.cos ψ * v 1 - Real.sin ψ * v 0) ^ 2 =
        (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
    rw [h1, hcs, hv_sq] at hid
    linarith only [hid, hcsΔ]
  have h2 : Real.cos ψ * v 1 - Real.sin ψ * v 0 = Real.sin Δ := by nlinarith only [h2sq, hdet', hsin_nn]
  ext i
  fin_cases i
  · change v 0 = Real.cos (ψ + Δ)
    rw [Real.cos_add]
    linear_combination Real.cos ψ * h1 - Real.sin ψ * h2 - v 0 * hcs
  · change v 1 = Real.sin (ψ + Δ)
    rw [Real.sin_add]
    linear_combination Real.sin ψ * h1 + Real.cos ψ * h2 - v 1 * hcs

/-- Pure algebraic bounds for Case B barycentric coordinates. -/
lemma caseB_bary_bounds {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hsum : s + t + u = 1)
    (hd0 : 5 / 4 ≤ 4 * (s ^ 2 + s * t + t ^ 2))
    (hd1 : 5 / 4 ≤ 4 * (t ^ 2 + t * u + u ^ 2))
    (hd2 : 5 / 4 ≤ 4 * (u ^ 2 + u * s + s ^ 2)) :
    (2 / 7 < s ∧ s < 3 / 8) ∧ (2 / 7 < t ∧ t < 3 / 8) ∧ (2 / 7 < u ∧ u < 3 / 8) := by
  have hlb : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      5 / 4 ≤ 4 * (b ^ 2 + b * c + c ^ 2) → 5 / 4 ≤ 4 * (c ^ 2 + c * a + a ^ 2) →
      2 / 7 < c := by
    intro a b c ha hb hc h1 hbc hca
    have h3c : 1 / 4 ≤ 3 * c ^ 2 := by
      by_cases hab : a ≥ b
      · have hid : 4 * (b ^ 2 + b * c + c ^ 2) = 3 * c ^ 2 + (1 - (a - b)) ^ 2 := by
          have hceq : c = 1 - a - b := by linarith only [h1]
          rw [hceq]; ring
        have hdiff_le : (1 - (a - b)) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ a - b := by linarith only [hab]
          have h1' : a - b ≤ 1 := by linarith only [ha, hb, hc, h1]
          nlinarith only [h0, h1']
        linarith only [hbc, hid, hdiff_le]
      · have hid : 4 * (c ^ 2 + c * a + a ^ 2) = 3 * c ^ 2 + (1 - (b - a)) ^ 2 := by
          have hceq : c = 1 - a - b := by linarith only [h1]
          rw [hceq]; ring
        have hdiff_le : (1 - (b - a)) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ b - a := by linarith only [hab]
          have h1' : b - a ≤ 1 := by linarith only [ha, hb, hc, h1]
          nlinarith only [h0, h1']
        linarith only [hca, hid, hdiff_le]
    nlinarith only [hc, h3c]
  have hu_gt : 2 / 7 < u := hlb s t u hs ht hu hsum hd1 hd2
  have hs_gt : 2 / 7 < s := hlb t u s ht hu hs (by linarith only [hsum]) hd2 hd0
  have ht_gt : 2 / 7 < t := hlb u s t hu hs ht (by linarith only [hsum]) hd0 hd1
  have hub : ∀ a b c : ℝ, 2 / 7 < a → 2 / 7 < b → 2 / 7 < c → a + b + c = 1 →
      5 / 4 ≤ 4 * (a ^ 2 + a * b + b ^ 2) → c < 3 / 8 := by
    intro a b c ha hb hc h1 hab
    have hid : 4 * (a ^ 2 + a * b + b ^ 2) = 3 * (1 - c) ^ 2 + (a - b) ^ 2 := by
      have hceq : c = 1 - a - b := by linarith only [h1]
      rw [hceq]; ring
    have hd1_lt : -1 / 7 < a - b := by linarith only [ha, hb, hc, h1]
    have hd2_lt : a - b < 1 / 7 := by linarith only [ha, hb, hc, h1]
    have hdiff : (a - b) ^ 2 < (1 / 7) ^ 2 := by nlinarith only [hd1_lt, hd2_lt]
    have hc_le1 : c ≤ 1 := by linarith only [ha, hb, h1]
    nlinarith only [hab, hid, hdiff, hc_le1]
  exact ⟨⟨hs_gt, hub t u s ht_gt hu_gt hs_gt (by linarith only [hsum]) hd1⟩,
         ⟨ht_gt, hub u s t hu_gt hs_gt ht_gt (by linarith only [hsum]) hd2⟩,
         ⟨hu_gt, hub s t u hs_gt ht_gt hu_gt hsum hd0⟩⟩

/-- Pure algebraic upper bound on `4(a² + ab + b²) ≤ 25/16` in Case B. -/
lemma caseB_dist_sq_le {a b c : ℝ}
    (ha1 : 2 / 7 < a) (ha2 : a < 3 / 8)
    (hb1 : 2 / 7 < b) (hb2 : b < 3 / 8)
    (hc1 : 2 / 7 < c) (hsum : a + b + c = 1) :
    4 * (a ^ 2 + a * b + b ^ 2) ≤ 25 / 16 := by
  have hid : 4 * (a ^ 2 + a * b + b ^ 2) = 3 * (1 - c) ^ 2 + (a - b) ^ 2 := by
    have hceq : c = 1 - a - b := by linarith only [hsum]
    rw [hceq]; ring
  have hd1 : -1 / 10 < a - b := by linarith only [ha1, hb2]
  have hd2 : a - b < 1 / 10 := by linarith only [ha2, hb1]
  have hdiff : (a - b) ^ 2 < (1 / 10) ^ 2 := by nlinarith only [hd1, hd2]
  have hc_ub : c < 3 / 7 := by linarith only [ha1, hb1, hsum]
  nlinarith only [hid, hdiff, hc1, hc_ub]

/-- Pure algebraic upper bound on `d₀² + d₁² - 4 ≤ -9/8` in Case B. -/
lemma caseB_sum_sub_four_le {a b c : ℝ}
    (ha1 : 2 / 7 < a) (ha2 : a < 3 / 8)
    (hb2 : b < 3 / 8)
    (hc1 : 2 / 7 < c) (hc2 : c < 3 / 8)
    (hsum : a + b + c = 1) :
    4 * (a ^ 2 + a * b + b ^ 2) + 4 * (b ^ 2 + b * c + c ^ 2) - 4 ≤ -9 / 8 := by
  have hid : 4 * (a ^ 2 + a * b + b ^ 2) + 4 * (b ^ 2 + b * c + c ^ 2) - 4 =
      6 * b ^ 2 + 2 * (a - c) ^ 2 - 2 := by
    have hbeq : b = 1 - a - c := by linarith only [hsum]
    rw [hbeq]; ring
  have hd1 : -1 / 10 < a - c := by linarith only [ha1, hc2]
  have hd2 : a - c < 1 / 10 := by linarith only [ha2, hc1]
  have hdiff : (a - c) ^ 2 < (1 / 10) ^ 2 := by nlinarith only [hd1, hd2]
  have hb0 : 0 ≤ b := by linarith only [ha2, hc2, hsum]
  nlinarith only [hid, hdiff, hb0, hb2]

/-- Angle bounds from `-3/5 ≤ cos Δ ≤ -9/25`. -/
lemma arccos_bounds_caseB {x : ℝ} (hlb : -3 / 5 ≤ x) (hub : x ≤ -9 / 25) :
    43 * Real.pi / 70 ≤ Real.arccos x ∧ Real.arccos x ≤ 27 * Real.pi / 35 := by
  set Δ := Real.arccos x
  have hcos : Real.cos Δ = x := Real.cos_arccos (by linarith) (by linarith)
  have hcos_lo : Real.cos Δ < Real.cos (43 * Real.pi / 70) := by
    have hshift : 43 * Real.pi / 70 = 4 * Real.pi / 35 + Real.pi / 2 := by ring
    rw [hshift, Real.cos_add_pi_div_two, hcos]
    have hsin : Real.sin (4 * Real.pi / 35) ≤ 4 * Real.pi / 35 := Real.sin_le (by positivity)
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    linarith
  have hcos_hi : Real.cos (27 * Real.pi / 35) < Real.cos Δ := by
    have hshift : 27 * Real.pi / 35 = 19 * Real.pi / 70 + Real.pi / 2 := by ring
    rw [hshift, Real.cos_add_pi_div_two, hcos]
    have hsin : Real.sin (Real.pi / 4) ≤ Real.sin (19 * Real.pi / 70) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    rw [Real.sin_pi_div_four] at hsin
    have hsq2 : (3 / 5 : ℝ) < Real.sqrt 2 / 2 := by
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith only [hs2, hs2_nn]
    linarith
  constructor
  · by_contra hlt
    push Not at hlt
    have := Real.antitoneOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (le_of_lt hlt)
    linarith
  · by_contra hlt
    push Not at hlt
    have := Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ (le_of_lt hlt)
    linarith

/-- Cosine bounds from `5/4 ≤ dₐ², d_b² ≤ 25/16` and `dₐ² + d_b² - 4 ≤ -9/8`. -/
lemma cos_bounds_of_dists {da db : ℝ} (hda0 : 0 < da) (hdb0 : 0 < db)
    (hda_lb : 5 / 4 ≤ da ^ 2) (hdb_lb : 5 / 4 ≤ db ^ 2)
    (hda_ub : da ^ 2 ≤ 25 / 16) (hdb_ub : db ^ 2 ≤ 25 / 16)
    (hsum_ub : da ^ 2 + db ^ 2 - 4 ≤ -9 / 8) :
    -3 / 5 ≤ (da ^ 2 + db ^ 2 - 4) / (2 * da * db) ∧
    (da ^ 2 + db ^ 2 - 4) / (2 * da * db) ≤ -9 / 25 := by
  have hda_le : da ≤ 5 / 4 := by nlinarith only [hda0, hda_ub]
  have hdb_le : db ≤ 5 / 4 := by nlinarith only [hdb0, hdb_ub]
  have hprod_ub : 2 * da * db ≤ 25 / 8 := by nlinarith only [hda0, hdb0, hda_le, hdb_le]
  have hprod_lb : 5 / 2 ≤ 2 * da * db := by
    have h1 : (5 / 4 : ℝ) ^ 2 ≤ (da * db) ^ 2 := by
      have hsq_eq : (da * db) ^ 2 = da ^ 2 * db ^ 2 := by ring
      rw [hsq_eq]
      have hmul := mul_le_mul hda_lb hdb_lb (by positivity) (by linarith only [hda_lb])
      linarith only [hmul]
    have h2 : 0 ≤ da * db := mul_nonneg (le_of_lt hda0) (le_of_lt hdb0)
    nlinarith only [h1, h2]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hda_lb, hdb_lb, hprod_lb]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hsum_ub, hprod_ub]

/-- Case B: in the fundamental triangle `c = s • (2,0) + t • (1,√3)` with `s, t, u ≥ 0, s+t+u = 1`,
    if all three vertex distances satisfy `dᵢ² ≥ 5/4`, then some heptagon vertex hits `L 0 0`, `L 1 0`, or `L 0 1`. -/
lemma cover_caseB (s t u θ : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hsum : s + t + u = 1)
    (hd0_ge : 5 / 4 ≤ 4 * (s ^ 2 + s * t + t ^ 2))
    (hd1_ge : 5 / 4 ≤ 4 * (t ^ 2 + t * u + u ^ 2))
    (hd2_ge : 5 / 4 ≤ 4 * (u ^ 2 + u * s + s ^ 2)) :
    let c : ℝ² := pt (2 * s + t) (Real.sqrt 3 * t)
    ∃ j : Fin 7, (c + ((9 : ℝ) / 10) • unitVec (θ + (j : ℕ) * (2 * Real.pi / 7))) ∈ blueSet := by
  intro c
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨⟨hs_gt, hs_lt⟩, ⟨ht_gt, ht_lt⟩, ⟨hu_gt, hu_lt⟩⟩ :=
    caseB_bary_bounds hs ht hu hsum hd0_ge hd1_ge hd2_ge
  set v₀ := L 0 0
  set v₁ := L 1 0
  set v₂ := L 0 1
  set d₀ := dist c v₀
  set d₁ := dist c v₁
  set d₂ := dist c v₂
  have hd0_sq : d₀ ^ 2 = 4 * (s ^ 2 + s * t + t ^ 2) := by
    rw [dist_sq_eq]; simp only [c, v₀, L, pt_zero, pt_one, Int.cast_zero]
    calc (2 * s + t - (2 * 0 + 0)) ^ 2 + (Real.sqrt 3 * t - Real.sqrt 3 * 0) ^ 2
        = (2 * s + t) ^ 2 + (Real.sqrt 3) ^ 2 * t ^ 2 := by ring
      _ = (2 * s + t) ^ 2 + 3 * t ^ 2 := by rw [hsq3]
      _ = 4 * (s ^ 2 + s * t + t ^ 2) := by ring
  have hd1_sq : d₁ ^ 2 = 4 * (t ^ 2 + t * u + u ^ 2) := by
    rw [dist_sq_eq]; simp only [c, v₁, L, pt_zero, pt_one, Int.cast_one, Int.cast_zero]
    have hsu : 2 * s + t - 2 = -(2 * u + t) := by linarith
    calc (2 * s + t - (2 * 1 + 0)) ^ 2 + (Real.sqrt 3 * t - Real.sqrt 3 * 0) ^ 2
        = (2 * s + t - 2) ^ 2 + (Real.sqrt 3) ^ 2 * t ^ 2 := by ring
      _ = (-(2 * u + t)) ^ 2 + 3 * t ^ 2 := by rw [hsu, hsq3]
      _ = 4 * (t ^ 2 + t * u + u ^ 2) := by ring
  have hd2_sq : d₂ ^ 2 = 4 * (u ^ 2 + u * s + s ^ 2) := by
    rw [dist_sq_eq]; simp only [c, v₂, L, pt_zero, pt_one, Int.cast_one, Int.cast_zero]
    have h1 : 2 * s + t - 1 = s - u := by linarith
    have h2 : t - 1 = -(s + u) := by linarith
    calc (2 * s + t - (2 * 0 + 1)) ^ 2 + (Real.sqrt 3 * t - Real.sqrt 3 * 1) ^ 2
        = (2 * s + t - 1) ^ 2 + (Real.sqrt 3) ^ 2 * (t - 1) ^ 2 := by ring
      _ = (s - u) ^ 2 + 3 * (-(s + u)) ^ 2 := by rw [h1, h2, hsq3]
      _ = 4 * (u ^ 2 + u * s + s ^ 2) := by ring
  have hd0_le_sq : d₀ ^ 2 ≤ 25 / 16 := by
    rw [hd0_sq]; exact caseB_dist_sq_le hs_gt hs_lt ht_gt ht_lt hu_gt hsum
  have hd1_le_sq : d₁ ^ 2 ≤ 25 / 16 := by
    rw [hd1_sq]; exact caseB_dist_sq_le ht_gt ht_lt hu_gt hu_lt hs_gt (by linarith)
  have hd2_le_sq : d₂ ^ 2 ≤ 25 / 16 := by
    rw [hd2_sq]; exact caseB_dist_sq_le hu_gt hu_lt hs_gt hs_lt ht_gt (by linarith)
  have hd0_lb_sq : 5 / 4 ≤ d₀ ^ 2 := hd0_sq ▸ hd0_ge
  have hd1_lb_sq : 5 / 4 ≤ d₁ ^ 2 := hd1_sq ▸ hd1_ge
  have hd2_lb_sq : 5 / 4 ≤ d₂ ^ 2 := hd2_sq ▸ hd2_ge
  have hd0_ge' : 1 / 2 ≤ d₀ := by nlinarith only [show (0 : ℝ) ≤ d₀ from dist_nonneg, hd0_lb_sq]
  have hd1_ge' : 1 / 2 ≤ d₁ := by nlinarith only [show (0 : ℝ) ≤ d₁ from dist_nonneg, hd1_lb_sq]
  have hd2_ge' : 1 / 2 ≤ d₂ := by nlinarith only [show (0 : ℝ) ≤ d₂ from dist_nonneg, hd2_lb_sq]
  have hd0_le' : d₀ ≤ 5 / 4 := by nlinarith only [show (0 : ℝ) ≤ d₀ from dist_nonneg, hd0_le_sq]
  have hd1_le' : d₁ ≤ 5 / 4 := by nlinarith only [show (0 : ℝ) ≤ d₁ from dist_nonneg, hd1_le_sq]
  have hd2_le' : d₂ ≤ 5 / 4 := by nlinarith only [show (0 : ℝ) ≤ d₂ from dist_nonneg, hd2_le_sq]
  have hd0_pos : 0 < d₀ := by linarith
  have hd1_pos : 0 < d₁ := by linarith
  have hd2_pos : 0 < d₂ := by linarith
  set u₀ := (1 / d₀) • (v₀ - c)
  set u₁ := (1 / d₁) • (v₁ - c)
  set u₂ := (1 / d₂) • (v₂ - c)
  have hu0_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm, dist_comm]
    exact one_div_mul_cancel (ne_of_gt hd0_pos)
  have hu1_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm, dist_comm]
    exact one_div_mul_cancel (ne_of_gt hd1_pos)
  have hu2_norm : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm, dist_comm]
    exact one_div_mul_cancel (ne_of_gt hd2_pos)
  obtain ⟨ψ₀, hψ₀⟩ := exists_unitVec_of_norm_eq_one u₀ hu0_norm
  have hvc0 : v₀ - c = d₀ • unitVec ψ₀ := by
    rw [← hψ₀, smul_smul, mul_one_div_cancel (ne_of_gt hd0_pos), one_smul]
  have hdist01 : dist v₀ v₁ ^ 2 = 4 := by
    rw [dist_sq_eq]; simp [v₀, v₁, L, pt]; ring
  have hdist02 : dist v₂ v₀ ^ 2 = 4 := by
    rw [dist_sq_eq]; simp [v₀, v₂, L, pt]; linarith [hsq3]
  have hinn01 : inner ℝ u₀ u₁ = (d₀ ^ 2 + d₁ ^ 2 - 4) / (2 * d₀ * d₁) := by
    have hlaw : 4 = d₀ ^ 2 + d₁ ^ 2 - 2 * inner ℝ (v₀ - c) (v₁ - c) := by
      have hsub : (v₀ - c) - (v₁ - c) = v₀ - v₁ := by abel
      have h := norm_sub_sq_real (v₀ - c) (v₁ - c)
      rw [hsub, ← dist_eq_norm, hdist01] at h
      rw [← dist_eq_norm, dist_comm v₀ c, ← dist_eq_norm, dist_comm v₁ c] at h
      linarith only [h]
    rw [inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    have hmul : d₀ * d₁ ≠ 0 := mul_ne_zero (ne_of_gt hd0_pos) (ne_of_gt hd1_pos)
    field_simp
    linarith
  have hinn20 : inner ℝ u₂ u₀ = (d₂ ^ 2 + d₀ ^ 2 - 4) / (2 * d₂ * d₀) := by
    have hlaw : 4 = d₂ ^ 2 + d₀ ^ 2 - 2 * inner ℝ (v₂ - c) (v₀ - c) := by
      have hsub : (v₂ - c) - (v₀ - c) = v₂ - v₀ := by abel
      have h := norm_sub_sq_real (v₂ - c) (v₀ - c)
      rw [hsub, ← dist_eq_norm, hdist02] at h
      rw [← dist_eq_norm, dist_comm v₂ c, ← dist_eq_norm, dist_comm v₀ c] at h
      linarith only [h]
    rw [inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    have hmul : d₂ * d₀ ≠ 0 := mul_ne_zero (ne_of_gt hd2_pos) (ne_of_gt hd0_pos)
    field_simp
    linarith
  have hd01_sum_ub : d₀ ^ 2 + d₁ ^ 2 - 4 ≤ -9 / 8 := by
    rw [hd0_sq, hd1_sq]
    exact caseB_sum_sub_four_le hs_gt hs_lt ht_lt hu_gt hu_lt hsum
  have hd20_sum_ub : d₂ ^ 2 + d₀ ^ 2 - 4 ≤ -9 / 8 := by
    rw [hd2_sq, hd0_sq]
    exact caseB_sum_sub_four_le hu_gt hu_lt hs_lt ht_gt ht_lt (by linarith)
  obtain ⟨hcos1_lb, hcos1_ub⟩ :=
    cos_bounds_of_dists hd0_pos hd1_pos hd0_lb_sq hd1_lb_sq hd0_le_sq hd1_le_sq hd01_sum_ub
  obtain ⟨hcos2_lb, hcos2_ub⟩ :=
    cos_bounds_of_dists hd2_pos hd0_pos hd2_lb_sq hd0_lb_sq hd2_le_sq hd0_le_sq hd20_sum_ub
  rw [← hinn01] at hcos1_lb hcos1_ub
  rw [← hinn20] at hcos2_lb hcos2_ub
  set Δ₁ := Real.arccos (inner ℝ u₀ u₁)
  set Δ₂ := Real.arccos (inner ℝ u₂ u₀)
  have hΔ₁_cos : Real.cos Δ₁ = inner ℝ u₀ u₁ := Real.cos_arccos (by linarith only [hcos1_lb]) (by linarith only [hcos1_ub])
  have hΔ₂_cos : Real.cos Δ₂ = inner ℝ u₂ u₀ := Real.cos_arccos (by linarith only [hcos2_lb]) (by linarith only [hcos2_ub])
  have hΔ₁_bounds : 43 * Real.pi / 70 ≤ Δ₁ ∧ Δ₁ ≤ 27 * Real.pi / 35 :=
    arccos_bounds_caseB hcos1_lb hcos1_ub
  have hΔ₂_bounds : 43 * Real.pi / 70 ≤ Δ₂ ∧ Δ₂ ≤ 27 * Real.pi / 35 :=
    arccos_bounds_caseB hcos2_lb hcos2_ub
  have hdet01 : 0 < u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 := by
    have hval : u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 = (2 * Real.sqrt 3 * t) / (d₀ * d₁) := by
      simp only [u₀, u₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, c, v₀, v₁, L, pt_zero, pt_one,
        Int.cast_zero, Int.cast_one]
      field_simp
      ring
    rw [hval]
    positivity
  have hu1_eq : u₁ = unitVec (ψ₀ + Δ₁) :=
    unitVec_add_of_inner_and_det u₀ u₁ ψ₀ Δ₁ hψ₀ hu1_norm hΔ₁_cos.symm hdet01
      (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hvc1 : v₁ - c = d₁ • unitVec (ψ₀ + Δ₁) := by
    rw [← hu1_eq, smul_smul, mul_one_div_cancel (ne_of_gt hd1_pos), one_smul]
  have hdet20 : 0 < u₂ 0 * u₀ 1 - u₂ 1 * u₀ 0 := by
    have hval : u₂ 0 * u₀ 1 - u₂ 1 * u₀ 0 = (2 * Real.sqrt 3 * s) / (d₂ * d₀) := by
      simp only [u₂, u₀, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, c, v₂, v₀, L, pt_zero, pt_one,
        Int.cast_zero, Int.cast_one]
      field_simp
      ring
    rw [hval]
    positivity
  have hu2_eq : u₂ = unitVec (ψ₀ - Δ₂) := by
    obtain ⟨ψ₂, hψ₂⟩ := exists_unitVec_of_norm_eq_one u₂ hu2_norm
    have h0_eq : u₀ = unitVec (ψ₂ + Δ₂) :=
      unitVec_add_of_inner_and_det u₂ u₀ ψ₂ Δ₂ hψ₂ hu0_norm hΔ₂_cos.symm hdet20
        (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hcos_eq : Real.cos ψ₀ = Real.cos (ψ₂ + Δ₂) := by
      have := congrArg (fun w : ℝ² => w 0) (hψ₀.symm.trans h0_eq)
      simpa [unitVec] using this
    have hsin_eq : Real.sin ψ₀ = Real.sin (ψ₂ + Δ₂) := by
      have := congrArg (fun w : ℝ² => w 1) (hψ₀.symm.trans h0_eq)
      simpa [unitVec] using this
    rw [hψ₂]
    ext i
    fin_cases i
    · change Real.cos ψ₂ = Real.cos (ψ₀ - Δ₂)
      rw [Real.cos_sub, hcos_eq, hsin_eq, Real.cos_add, Real.sin_add]
      have hcs : Real.cos Δ₂ ^ 2 + Real.sin Δ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq Δ₂
      linear_combination -Real.cos ψ₂ * hcs
    · change Real.sin ψ₂ = Real.sin (ψ₀ - Δ₂)
      rw [Real.sin_sub, hcos_eq, hsin_eq, Real.cos_add, Real.sin_add]
      have hcs : Real.cos Δ₂ ^ 2 + Real.sin Δ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq Δ₂
      linear_combination -Real.sin ψ₂ * hcs
  have hvc2 : v₂ - c = d₂ • unitVec (ψ₀ - Δ₂) := by
    rw [← hu2_eq, smul_smul, mul_one_div_cancel (ne_of_gt hd2_pos), one_smul]
  obtain ⟨j₀, k₀, hk₀⟩ := exists_heptagon_close (θ - ψ₀)
  set r := (θ - ψ₀) + ((j₀ : ℕ) : ℝ) * (2 * Real.pi / 7) - 2 * Real.pi * (k₀ : ℝ)
  have hr_abs : |r| ≤ Real.pi / 7 := hk₀
  by_cases hr0 : |r| ≤ Real.pi / 10
  · refine ⟨j₀, 0, 0, ?_⟩
    apply hit_disk_of_angle_le_pi_div_ten c v₀ d₀ ψ₀ _ k₀ hd0_ge' hd0_le' hvc0
    simpa [r, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hr0
  · push Not at hr0
    by_cases hr_pos : 0 ≤ r
    · have hr_gt : Real.pi / 10 < r := by rwa [abs_of_nonneg hr_pos] at hr0
      have hr_le : r ≤ Real.pi / 7 := (abs_le.mp hr_abs).2
      let j₁ : Fin 7 := ⟨((j₀ : ℕ) + 2) % 7, Nat.mod_lt _ (by decide)⟩
      let q₁ : ℤ := (((j₀ : ℕ) + 2) / 7 : ℕ)
      have hj₁_eq : ((j₁ : ℕ) : ℝ) = ((j₀ : ℕ) : ℝ) + 2 - 7 * (q₁ : ℝ) := by
        have hnat : (j₁ : ℕ) + 7 * (((j₀ : ℕ) + 2) / 7) = (j₀ : ℕ) + 2 := by
          dsimp [j₁]; omega
        have hreal : ((j₁ : ℕ) : ℝ) + 7 * (q₁ : ℝ) = ((j₀ : ℕ) : ℝ) + 2 := by
          have hcast := congrArg (Nat.cast (R := ℝ)) hnat
          simpa only [q₁, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
        exact eq_sub_of_add_eq hreal
      refine ⟨j₁, 1, 0, ?_⟩
      apply hit_disk_of_angle_le_pi_div_ten c v₁ d₁ (ψ₀ + Δ₁) _ (k₀ - q₁) hd1_ge' hd1_le' hvc1
      have hdiff :
          θ + ((j₁ : ℕ) : ℝ) * (2 * Real.pi / 7) - (ψ₀ + Δ₁) - 2 * Real.pi * ((k₀ - q₁ : ℤ) : ℝ) =
          r + 4 * Real.pi / 7 - Δ₁ := by
        rw [hj₁_eq]; push_cast; dsimp [r]; ring
      rw [hdiff, abs_le]
      constructor <;> linarith only [hr_gt, hr_le, hΔ₁_bounds.1, hΔ₁_bounds.2]
    · have hr_lt : r < -(Real.pi / 10) := by
        rw [abs_of_neg (lt_of_not_ge hr_pos)] at hr0; linarith
      have hr_ge : -(Real.pi / 7) ≤ r := (abs_le.mp hr_abs).1
      let j₂ : Fin 7 := ⟨((j₀ : ℕ) + 5) % 7, Nat.mod_lt _ (by decide)⟩
      let q₂ : ℤ := (((j₀ : ℕ) + 5) / 7 : ℕ)
      have hj₂_eq : ((j₂ : ℕ) : ℝ) = ((j₀ : ℕ) : ℝ) + 5 - 7 * (q₂ : ℝ) := by
        have hnat : (j₂ : ℕ) + 7 * (((j₀ : ℕ) + 5) / 7) = (j₀ : ℕ) + 5 := by
          dsimp [j₂]; omega
        have hreal : ((j₂ : ℕ) : ℝ) + 7 * (q₂ : ℝ) = ((j₀ : ℕ) : ℝ) + 5 := by
          have hcast := congrArg (Nat.cast (R := ℝ)) hnat
          simpa only [q₂, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
        exact eq_sub_of_add_eq hreal
      refine ⟨j₂, 0, 1, ?_⟩
      apply hit_disk_of_angle_le_pi_div_ten c v₂ d₂ (ψ₀ - Δ₂) _ (k₀ + 1 - q₂) hd2_ge' hd2_le' hvc2
      have hdiff :
          θ + ((j₂ : ℕ) : ℝ) * (2 * Real.pi / 7) - (ψ₀ - Δ₂) - 2 * Real.pi * ((k₀ + 1 - q₂ : ℤ) : ℝ) =
          r - 4 * Real.pi / 7 + Δ₂ := by
        rw [hj₂_eq]; push_cast; dsimp [r]; ring
      rw [hdiff, abs_le]
      constructor <;> linarith only [hr_lt, hr_ge, hΔ₂_bounds.1, hΔ₂_bounds.2]

/-- Every regular heptagon of radius 9/10 plus its center hits `blueSet`. -/
lemma heptagon_hits_blueSet (c : ℝ²) (θ : ℝ) :
    c ∈ blueSet ∨ ∃ j : Fin 7, (c + ((9 : ℝ) / 10) • unitVec (θ + (j : ℕ) * (2 * Real.pi / 7))) ∈ blueSet := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let y : ℝ := c 1 / Real.sqrt 3
  let x : ℝ := (c 0 - y) / 2
  let m : ℤ := ⌊x⌋
  let n : ℤ := ⌊y⌋
  set c' : ℝ² := c - L m n
  have htrans :
      (c' ∈ blueSet ∨ ∃ j : Fin 7, (c' + ((9 : ℝ) / 10) • unitVec (θ + (j : ℕ) * (2 * Real.pi / 7))) ∈ blueSet) →
      (c ∈ blueSet ∨ ∃ j : Fin 7, (c + ((9 : ℝ) / 10) • unitVec (θ + (j : ℕ) * (2 * Real.pi / 7))) ∈ blueSet) := by
    rintro (hc' | ⟨j, hj⟩)
    · exact Or.inl ((blueSet_translate c m n).mp hc')
    · refine Or.inr ⟨j, (blueSet_translate _ m n).mp ?_⟩
      have heq : (c + ((9 : ℝ) / 10) • unitVec (θ + (j : ℕ) * (2 * Real.pi / 7))) - L m n =
          c' + ((9 : ℝ) / 10) • unitVec (θ + (j : ℕ) * (2 * Real.pi / 7)) := by
        simp only [c']; abel
      rwa [heq]
  apply htrans
  let s₀ : ℝ := x - (m : ℝ)
  let t₀ : ℝ := y - (n : ℝ)
  have hs₀_nn : 0 ≤ s₀ := sub_nonneg.mpr (Int.floor_le x)
  have ht₀_nn : 0 ≤ t₀ := sub_nonneg.mpr (Int.floor_le y)
  have hs₀_lt : s₀ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  have ht₀_lt : t₀ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)
  have hc'_eq : c' = pt (2 * s₀ + t₀) (Real.sqrt 3 * t₀) := by
    ext i
    fin_cases i
    · change c 0 - L m n 0 = 2 * s₀ + t₀
      simp only [L, pt_zero, s₀, t₀, x, y]
      ring
    · change c 1 - L m n 1 = Real.sqrt 3 * t₀
      simp only [L, pt_one, t₀, y]
      have hne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3_pos
      field_simp
  have htri : ∀ (s t φ : ℝ), 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      pt (2 * s + t) (Real.sqrt 3 * t) ∈ blueSet ∨
      ∃ j : Fin 7, (pt (2 * s + t) (Real.sqrt 3 * t) +
        ((9 : ℝ) / 10) • unitVec (φ + (j : ℕ) * (2 * Real.pi / 7))) ∈ blueSet := by
    intro s t φ hs ht hst
    set p := pt (2 * s + t) (Real.sqrt 3 * t)
    set u := 1 - s - t
    have hu : 0 ≤ u := by linarith
    have hsum : s + t + u = 1 := by ring
    have hd0 : dist p (L 0 0) ^ 2 = 4 * (s ^ 2 + s * t + t ^ 2) := by
      rw [dist_sq_eq]; simp only [p, L, pt_zero, pt_one, Int.cast_zero]
      calc (2 * s + t - (2 * 0 + 0)) ^ 2 + (Real.sqrt 3 * t - Real.sqrt 3 * 0) ^ 2
          = (2 * s + t) ^ 2 + (Real.sqrt 3) ^ 2 * t ^ 2 := by ring
        _ = (2 * s + t) ^ 2 + 3 * t ^ 2 := by rw [hsq3]
        _ = 4 * (s ^ 2 + s * t + t ^ 2) := by ring
    have hd1 : dist p (L 1 0) ^ 2 = 4 * (t ^ 2 + t * u + u ^ 2) := by
      rw [dist_sq_eq]; simp only [p, L, pt_zero, pt_one, Int.cast_one, Int.cast_zero]
      have hsu : 2 * s + t - 2 = -(2 * u + t) := by linarith
      calc (2 * s + t - (2 * 1 + 0)) ^ 2 + (Real.sqrt 3 * t - Real.sqrt 3 * 0) ^ 2
          = (2 * s + t - 2) ^ 2 + (Real.sqrt 3) ^ 2 * t ^ 2 := by ring
        _ = (-(2 * u + t)) ^ 2 + 3 * t ^ 2 := by rw [hsu, hsq3]
        _ = 4 * (t ^ 2 + t * u + u ^ 2) := by ring
    have hd2 : dist p (L 0 1) ^ 2 = 4 * (u ^ 2 + u * s + s ^ 2) := by
      rw [dist_sq_eq]; simp only [p, L, pt_zero, pt_one, Int.cast_one, Int.cast_zero]
      have h1 : 2 * s + t - 1 = s - u := by linarith
      have h2 : t - 1 = -(s + u) := by linarith
      calc (2 * s + t - (2 * 0 + 1)) ^ 2 + (Real.sqrt 3 * t - Real.sqrt 3 * 1) ^ 2
          = (2 * s + t - 1) ^ 2 + (Real.sqrt 3) ^ 2 * (t - 1) ^ 2 := by ring
        _ = (s - u) ^ 2 + 3 * (-(s + u)) ^ 2 := by rw [h1, h2, hsq3]
        _ = 4 * (u ^ 2 + u * s + s ^ 2) := by ring
    by_cases h0 : dist p (L 0 0) ^ 2 ≤ 5 / 4
    · exact cover_caseA p 0 0 φ h0
    · by_cases h1 : dist p (L 1 0) ^ 2 ≤ 5 / 4
      · exact cover_caseA p 1 0 φ h1
      · by_cases h2 : dist p (L 0 1) ^ 2 ≤ 5 / 4
        · exact cover_caseA p 0 1 φ h2
        · right
          push Not at h0 h1 h2
          exact cover_caseB s t u φ hs ht hu hsum (le_of_lt (hd0 ▸ h0)) (le_of_lt (hd1 ▸ h1)) (le_of_lt (hd2 ▸ h2))
  by_cases hle : s₀ + t₀ ≤ 1
  · rw [hc'_eq]; exact htri s₀ t₀ θ hs₀_nn ht₀_nn hle
  · have hres := htri (1 - s₀) (1 - t₀) (θ + Real.pi) (by linarith only [hs₀_lt]) (by linarith only [ht₀_lt]) (by linarith only [hle])
    have href : pt (2 * (1 - s₀) + (1 - t₀)) (Real.sqrt 3 * (1 - t₀)) = L 1 1 - c' := by
      rw [hc'_eq]
      ext i
      fin_cases i
      · change 2 * (1 - s₀) + (1 - t₀) = L 1 1 0 - (2 * s₀ + t₀)
        simp only [L, pt_zero, Int.cast_one]; ring
      · change Real.sqrt 3 * (1 - t₀) = L 1 1 1 - Real.sqrt 3 * t₀
        simp only [L, pt_one, Int.cast_one]; ring
    rw [href] at hres
    rcases hres with h0 | ⟨j, hj⟩
    · exact Or.inl ((blueSet_reflect c').mp h0)
    · refine Or.inr ⟨j, (blueSet_reflect _).mp ?_⟩
      have hneg : unitVec (θ + Real.pi + ((j : ℕ) : ℝ) * (2 * Real.pi / 7)) =
          -unitVec (θ + ((j : ℕ) : ℝ) * (2 * Real.pi / 7)) := by
        have hadd : θ + Real.pi + ((j : ℕ) : ℝ) * (2 * Real.pi / 7) =
            (θ + ((j : ℕ) : ℝ) * (2 * Real.pi / 7)) + Real.pi := by ring
        rw [hadd]
        ext i
        fin_cases i
        · simp [unitVec, Real.cos_add_pi]
        · simp [unitVec, Real.sin_add_pi]
      have heq : L 1 1 - (c' + ((9 : ℝ) / 10) • unitVec (θ + ((j : ℕ) : ℝ) * (2 * Real.pi / 7))) =
          L 1 1 - c' + ((9 : ℝ) / 10) • unitVec (θ + Real.pi + ((j : ℕ) : ℝ) * (2 * Real.pi / 7)) := by
        rw [hneg, smul_neg]; abel
      rwa [heq]

/-- The 8-point configuration: 7 vertices of a regular heptagon of radius 9/10 plus its center. -/
noncomputable def K8 : Fin 8 → ℝ² := fun i =>
  if (i : ℕ) < 7 then
    ((9 : ℝ) / 10) • unitVec (((i : ℕ) : ℝ) * (2 * Real.pi / 7))
  else
    0

lemma K8_injective : Function.Injective K8 := by
  intro i j hij
  by_cases hi : (i : ℕ) < 7 <;> by_cases hj : (j : ℕ) < 7
  · simp only [K8, hi, hj, ↓reduceIte] at hij
    have hu : unitVec (((i : ℕ) : ℝ) * (2 * Real.pi / 7)) = unitVec (((j : ℕ) : ℝ) * (2 * Real.pi / 7)) :=
      smul_right_injective ℝ² (by norm_num : ((9 : ℝ) / 10) ≠ 0) hij
    have hcos : Real.cos ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * (2 * Real.pi / 7)) = 1 := by
      have h1 : inner ℝ (unitVec (((i : ℕ) : ℝ) * (2 * Real.pi / 7)))
          (unitVec (((j : ℕ) : ℝ) * (2 * Real.pi / 7))) = 1 := by
        rw [hu, inner_unitVec, sub_self, Real.cos_zero]
      rw [inner_unitVec] at h1
      convert h1 using 2; ring
    by_contra hne
    have hdiff_ne : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
    have habs_pos : 0 < |(((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * (2 * Real.pi / 7)| := by
      apply abs_pos.mpr
      apply mul_ne_zero
      · exact sub_ne_zero.mpr (by exact_mod_cast hdiff_ne)
      · positivity
    have habs_lt : |(((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * (2 * Real.pi / 7)| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / 7)]
      have hle6 : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ 6 := by
        rw [abs_le]
        have hi' : ((i : ℕ) : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ hi
        have hj' : ((j : ℕ) : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ hj
        constructor <;> linarith
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      nlinarith only [hle6, hpi_pos]
    set y : ℝ := |(((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * (2 * Real.pi / 7)|
    have hcos_y : Real.cos y = 1 := by
      rw [Real.cos_abs]
      exact hcos
    by_cases hy_le : y ≤ Real.pi
    · have hlt : Real.cos y < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨habs_pos.le, hy_le⟩ habs_pos
      rw [Real.cos_zero, hcos_y] at hlt
      exact lt_irrefl 1 hlt
    · have hlt : Real.cos (2 * Real.pi - y) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      rw [Real.cos_two_pi_sub, Real.cos_zero, hcos_y] at hlt
      exact lt_irrefl 1 hlt
  · simp only [K8, hi, hj, ↓reduceIte] at hij
    have hnorm := congrArg (fun v : ℝ² => ‖v‖) hij
    simp [norm_smul, norm_unitVec] at hnorm
  · simp only [K8, hi, hj, ↓reduceIte] at hij
    have hnorm := congrArg (fun v : ℝ² => ‖v‖) hij
    simp [norm_smul, norm_unitVec] at hnorm
    norm_num at hnorm
  · apply Fin.ext; omega

/-- Any congruent copy `p ≅ K8` is a rotated/reflected regular heptagon of radius 9/10 centered at `p 7`. -/
lemma congruent_K8_coords (p : Fin 8 → ℝ²) (hcong : p ≅ K8) :
    ∃ (θ : ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      ∀ j : Fin 7, p ⟨(j : ℕ), by omega⟩ =
        p ⟨7, by decide⟩ + ((9 : ℝ) / 10) • unitVec (θ + ε * ((j : ℕ) : ℝ) * (2 * Real.pi / 7)) := by
  set R : ℝ := 9 / 10
  set δ : ℝ := 2 * Real.pi / 7
  set c : ℝ² := p ⟨7, by decide⟩
  have hdist : ∀ i j : Fin 8, dist (p i) (p j) = dist (K8 i) (K8 j) := fun i j =>
    (congruent_iff_dist_eq.mp hcong) i j
  let w : Fin 7 → ℝ² := fun j => (1 / R) • (p ⟨(j : ℕ), by omega⟩ - c)
  have hw_norm : ∀ j : Fin 7, ‖w j‖ = 1 := by
    intro j
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm]
    rw [hdist ⟨(j : ℕ), by omega⟩ ⟨7, by decide⟩]
    simp only [K8, j.isLt, show ¬ (7 : ℕ) < 7 by decide, ↓reduceIte, dist_zero_right,
      norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs]
    norm_num [R]
  have hw_inner : ∀ i j : Fin 7, inner ℝ (w i) (w j) = Real.cos ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * δ) := by
    intro i j
    have hsq : ‖w i - w j‖ ^ 2 = ‖unitVec (((i : ℕ) : ℝ) * δ) - unitVec (((j : ℕ) : ℝ) * δ)‖ ^ 2 := by
      have h1 : w i - w j = (1 / R) • (p ⟨(i : ℕ), by omega⟩ - p ⟨(j : ℕ), by omega⟩) := by
        dsimp [w]; rw [← smul_sub]; congr 1; abel
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / R), ← dist_eq_norm]
      rw [hdist ⟨(i : ℕ), by omega⟩ ⟨(j : ℕ), by omega⟩]
      simp only [K8, i.isLt, j.isLt, ↓reduceIte, dist_eq_norm, ← smul_sub,
        norm_smul, Real.norm_eq_abs]
      have hR_eq : (1 / R) * |(9 : ℝ) / 10| = 1 := by norm_num [R]
      rw [← mul_assoc, hR_eq, one_mul]
    rw [norm_sub_sq_real, norm_sub_sq_real, hw_norm i, hw_norm j, norm_unitVec, norm_unitVec] at hsq
    rw [inner_unitVec] at hsq
    have hsub : ((i : ℕ) : ℝ) * δ - ((j : ℕ) : ℝ) * δ = (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * δ := by ring
    rw [hsub] at hsq
    linarith
  obtain ⟨θ, hθ⟩ := exists_unitVec_of_norm_eq_one (w 0) (hw_norm 0)
  let u₀ : ℝ² := unitVec θ
  let u₀p : ℝ² := pt (-Real.sin θ) (Real.cos θ)
  have hdecomp : ∀ v : ℝ², v = inner ℝ v u₀ • u₀ + inner ℝ v u₀p • u₀p := by
    intro v
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    ext k
    fin_cases k
    · change v 0 = inner ℝ v u₀ * Real.cos θ + inner ℝ v u₀p * (-Real.sin θ)
      rw [inner_eq, inner_eq]; simp only [u₀, u₀p, unitVec, pt_zero, pt_one]
      linear_combination -(v 0) * hcs
    · change v 1 = inner ℝ v u₀ * Real.sin θ + inner ℝ v u₀p * Real.cos θ
      rw [inner_eq, inner_eq]; simp only [u₀, u₀p, unitVec, pt_zero, pt_one]
      linear_combination -(v 1) * hcs
  have hnorm_decomp : ∀ v : ℝ², ‖v‖ ^ 2 = (inner ℝ v u₀) ^ 2 + (inner ℝ v u₀p) ^ 2 := by
    intro v
    rw [norm_sq_eq, inner_eq, inner_eq]
    simp only [u₀, u₀p, unitVec, pt_zero, pt_one]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linear_combination -((v 0) ^ 2 + (v 1) ^ 2) * hcs
  have hinner_decomp : ∀ a b : ℝ²,
      inner ℝ a b = inner ℝ a u₀ * inner ℝ b u₀ + inner ℝ a u₀p * inner ℝ b u₀p := by
    intro a b
    rw [inner_eq, inner_eq, inner_eq, inner_eq, inner_eq]
    simp only [u₀, u₀p, unitVec, pt_zero, pt_one]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linear_combination -(a 0 * b 0 + a 1 * b 1) * hcs
  have hw1_u0 : inner ℝ (w 1) u₀ = Real.cos δ := by
    change inner ℝ (w 1) (unitVec θ) = Real.cos δ
    rw [← hθ, hw_inner 1 0]
    simp
  have hw1_perp_sq : (inner ℝ (w 1) u₀p) ^ 2 = (Real.sin δ) ^ 2 := by
    have h1 := hnorm_decomp (w 1)
    rw [hw_norm 1, hw1_u0] at h1
    linarith [Real.cos_sq_add_sin_sq δ]
  have hε_cases : inner ℝ (w 1) u₀p = Real.sin δ ∨ inner ℝ (w 1) u₀p = -Real.sin δ :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hw1_perp_sq
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by dsimp only [δ]; linarith [Real.pi_pos])
  have hbuild : ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) → inner ℝ (w 1) u₀p = ε * Real.sin δ →
      ∀ j : Fin 7, p ⟨(j : ℕ), by omega⟩ = c + R • unitVec (θ + ε * ((j : ℕ) : ℝ) * δ) := by
    intro ε hε h1p j
    have hj_u0 : inner ℝ (w j) u₀ = Real.cos (((j : ℕ) : ℝ) * δ) := by
      change inner ℝ (w j) (unitVec θ) = Real.cos (((j : ℕ) : ℝ) * δ)
      rw [← hθ, hw_inner j 0]
      simp
    have hj_w1 : inner ℝ (w j) (w 1) = Real.cos ((((j : ℕ) : ℝ) - 1) * δ) := by
      simpa using hw_inner j 1
    have hrel := hinner_decomp (w j) (w 1)
    rw [hj_w1, hj_u0, hw1_u0, h1p] at hrel
    have hcos_sub : Real.cos ((((j : ℕ) : ℝ) - 1) * δ) =
        Real.cos (((j : ℕ) : ℝ) * δ) * Real.cos δ + Real.sin (((j : ℕ) : ℝ) * δ) * Real.sin δ := by
      rw [show (((j : ℕ) : ℝ) - 1) * δ = ((j : ℕ) : ℝ) * δ - δ by ring, Real.cos_sub]
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hj_perp : inner ℝ (w j) u₀p = ε * Real.sin (((j : ℕ) : ℝ) * δ) := by
      have hprod : (inner ℝ (w j) u₀p * ε - Real.sin (((j : ℕ) : ℝ) * δ)) * Real.sin δ = 0 := by
        linarith
      have hzero : inner ℝ (w j) u₀p * ε - Real.sin (((j : ℕ) : ℝ) * δ) = 0 :=
        (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hsin_pos)
      calc inner ℝ (w j) u₀p = (inner ℝ (w j) u₀p * ε) * ε := by rw [mul_assoc, ← sq, hε2, mul_one]
        _ = Real.sin (((j : ℕ) : ℝ) * δ) * ε := by rw [sub_eq_zero.mp hzero]
        _ = ε * Real.sin (((j : ℕ) : ℝ) * δ) := mul_comm _ _
    have hwj_eq : w j = unitVec (θ + ε * ((j : ℕ) : ℝ) * δ) := by
      rw [hdecomp (w j), hj_u0, hj_perp]
      have hcos_ε : Real.cos (ε * ((j : ℕ) : ℝ) * δ) = Real.cos (((j : ℕ) : ℝ) * δ) := by
        rcases hε with rfl | rfl
        · simp
        · rw [show (-1 : ℝ) * ((j : ℕ) : ℝ) * δ = -(((j : ℕ) : ℝ) * δ) by ring, Real.cos_neg]
      have hsin_ε : Real.sin (ε * ((j : ℕ) : ℝ) * δ) = ε * Real.sin (((j : ℕ) : ℝ) * δ) := by
        rcases hε with rfl | rfl
        · simp
        · rw [show (-1 : ℝ) * ((j : ℕ) : ℝ) * δ = -(((j : ℕ) : ℝ) * δ) by ring, Real.sin_neg]; ring
      ext k
      fin_cases k
      · change Real.cos (((j : ℕ) : ℝ) * δ) * Real.cos θ +
            (ε * Real.sin (((j : ℕ) : ℝ) * δ)) * (-Real.sin θ) =
            Real.cos (θ + ε * ((j : ℕ) : ℝ) * δ)
        rw [Real.cos_add, hcos_ε, hsin_ε]; ring
      · change Real.cos (((j : ℕ) : ℝ) * δ) * Real.sin θ +
            (ε * Real.sin (((j : ℕ) : ℝ) * δ)) * Real.cos θ =
            Real.sin (θ + ε * ((j : ℕ) : ℝ) * δ)
        rw [Real.sin_add, hcos_ε, hsin_ε]; ring
    have hpj : p ⟨(j : ℕ), by omega⟩ - c = R • w j := by
      dsimp [w]; rw [smul_smul, mul_one_div_cancel (by norm_num : R ≠ 0), one_smul]
    rw [← hwj_eq, ← hpj]
    abel
  rcases hε_cases with hpos | hneg
  · exact ⟨θ, 1, Or.inl rfl, hbuild 1 (Or.inl rfl) (by simpa using hpos)⟩
  · exact ⟨θ, -1, Or.inr rfl, hbuild (-1) (Or.inr rfl) (by simpa using hneg)⟩

/-- Monotonicity of `HasRedCopies`: if every `n`-point configuration has a red copy,
    then every `m`-point configuration with `m ≤ n` also has a red copy. -/
lemma HasRedCopies.mono {m n : ℕ} (hmn : m ≤ n) (hn : HasRedCopies n) : HasRedCopies m := by
  intro S hS K hK
  have hex : ∃ K' : Fin n → ℝ², Function.Injective K' ∧
      ∀ i : Fin m, K' ⟨(i : ℕ), lt_of_lt_of_le i.isLt hmn⟩ = K i := by
    have hinf : (Set.range K)ᶜ.Infinite := (Set.finite_range K).infinite_compl
    obtain ⟨e, he_inj, he_range⟩ : ∃ e : Fin (n - m) → ℝ², Function.Injective e ∧
        ∀ j, e j ∉ Set.range K := by
      obtain ⟨T, hTsub, hTcard⟩ := hinf.exists_subset_card_eq (n - m)
      let equiv : Fin (n - m) ≃ T := (Fintype.equivFinOfCardEq (α := T) (by simp [hTcard])).symm
      refine ⟨fun j => (equiv j).1, ?_, ?_⟩
      · intro a b hab
        exact equiv.injective (Subtype.ext hab)
      · intro j
        exact hTsub (equiv j).2
    let K' : Fin n → ℝ² := fun i =>
      if h : (i : ℕ) < m then K ⟨(i : ℕ), h⟩ else e ⟨(i : ℕ) - m, by omega⟩
    refine ⟨K', ?_, ?_⟩
    · intro a b hab
      by_cases ha : (a : ℕ) < m <;> by_cases hb : (b : ℕ) < m
      · simp only [K', ha, hb, ↓reduceDIte] at hab
        have hmk := hK hab
        exact Fin.ext (congrArg (fun x : Fin m => (x : ℕ)) hmk)
      · simp only [K', ha, hb, ↓reduceDIte] at hab
        exact False.elim (he_range _ ⟨⟨(a : ℕ), ha⟩, hab⟩)
      · simp only [K', ha, hb, ↓reduceDIte] at hab
        exact False.elim (he_range _ ⟨⟨(b : ℕ), hb⟩, hab.symm⟩)
      · simp only [K', ha, hb, ↓reduceDIte] at hab
        have hmk := he_inj hab
        have hval : (a : ℕ) - m = (b : ℕ) - m := congrArg (fun x : Fin (n - m) => (x : ℕ)) hmk
        exact Fin.ext (by omega)
    · intro i
      simp [K', i.isLt]
  obtain ⟨K', hK'_inj, hK'_ext⟩ := hex
  obtain ⟨p', hp'_red, hp'_cong⟩ := hn S hS K' hK'_inj
  let f : Fin m → Fin n := fun i => ⟨(i : ℕ), lt_of_lt_of_le i.isLt hmn⟩
  refine ⟨p' ∘ f, fun i => hp'_red (f i), ?_⟩
  have hcomp : K' ∘ f = K := funext hK'_ext
  rw [← hcomp]
  exact hp'_cong.index_map f

/-! ### Algebraic 7-Point Moser Spindle and `HasRedCopies 3` -/

noncomputable def moser : ℕ → ℝ²
  | 0 => pt 0 0
  | 1 => pt (Real.sqrt 11 / 4 - Real.sqrt 3 / 12) (1 / 4 + Real.sqrt 3 * Real.sqrt 11 / 12)
  | 2 => pt (Real.sqrt 11 / 4 + Real.sqrt 3 / 12) (1 / 4 - Real.sqrt 3 * Real.sqrt 11 / 12)
  | 3 => pt (Real.sqrt 11 / 2) (1 / 2)
  | 4 => pt (Real.sqrt 11 / 4 - Real.sqrt 3 / 12) (-(1 / 4 + Real.sqrt 3 * Real.sqrt 11 / 12))
  | 5 => pt (Real.sqrt 11 / 4 + Real.sqrt 3 / 12) (-(1 / 4 - Real.sqrt 3 * Real.sqrt 11 / 12))
  | _ => pt (Real.sqrt 11 / 2) (-1 / 2)

lemma moser_dist_eq_one_of_sq {i j : ℕ} (h : dist (moser i) (moser j) ^ 2 = 1) :
    dist (moser i) (moser j) = 1 := by
  have hd : 0 ≤ dist (moser i) (moser j) := dist_nonneg
  nlinarith only [h, hd]

lemma moser_edges :
    dist (moser 0) (moser 1) = 1 ∧ dist (moser 0) (moser 2) = 1 ∧
    dist (moser 1) (moser 2) = 1 ∧ dist (moser 1) (moser 3) = 1 ∧
    dist (moser 2) (moser 3) = 1 ∧ dist (moser 0) (moser 4) = 1 ∧
    dist (moser 0) (moser 5) = 1 ∧ dist (moser 4) (moser 5) = 1 ∧
    dist (moser 4) (moser 6) = 1 ∧ dist (moser 5) (moser 6) = 1 ∧
    dist (moser 3) (moser 6) = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h311 : (Real.sqrt 3 * Real.sqrt 11) ^ 2 = 33 := by rw [mul_pow, h3, h11]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply moser_dist_eq_one_of_sq; rw [dist_sq_eq]; simp only [moser, pt_zero, pt_one]
    linear_combination (1 / 144 : ℝ) * h3 + (1 / 16 : ℝ) * h11 + (1 / 144 : ℝ) * h311
  · apply moser_dist_eq_one_of_sq; rw [dist_sq_eq]; simp only [moser, pt_zero, pt_one]
    linear_combination (1 / 144 : ℝ) * h3 + (1 / 16 : ℝ) * h11 + (1 / 144 : ℝ) * h311
  · apply moser_dist_eq_one_of_sq; rw [dist_sq_eq]; simp only [moser, pt_zero, pt_one]
    linear_combination (1 / 36 : ℝ) * h3 + (1 / 36 : ℝ) * h311
  · apply moser_dist_eq_one_of_sq; rw [dist_sq_eq]; simp only [moser, pt_zero, pt_one]
    linear_combination (1 / 144 : ℝ) * h3 + (1 / 16 : ℝ) * h11 + (1 / 144 : ℝ) * h311
  · apply moser_dist_eq_one_of_sq; rw [dist_sq_eq]; simp only [moser, pt_zero, pt_one]
    linear_combination (1 / 144 : ℝ) * h3 + (1 / 16 : ℝ) * h11 + (1 / 144 : ℝ) * h311
  · apply moser_dist_eq_one_of_sq; rw [dist_sq_eq]; simp only [moser, pt_zero, pt_one]
    linear_combination (1 / 144 : ℝ) * h3 + (1 / 16 : ℝ) * h11 + (1 / 144 : ℝ) * h311
  · apply moser_dist_eq_one_of_sq; rw [dist_sq_eq]; simp only [moser, pt_zero, pt_one]
    linear_combination (1 / 144 : ℝ) * h3 + (1 / 16 : ℝ) * h11 + (1 / 144 : ℝ) * h311
  · apply moser_dist_eq_one_of_sq; rw [dist_sq_eq]; simp only [moser, pt_zero, pt_one]
    linear_combination (1 / 36 : ℝ) * h3 + (1 / 36 : ℝ) * h311
  · apply moser_dist_eq_one_of_sq; rw [dist_sq_eq]; simp only [moser, pt_zero, pt_one]
    linear_combination (1 / 144 : ℝ) * h3 + (1 / 16 : ℝ) * h11 + (1 / 144 : ℝ) * h311
  · apply moser_dist_eq_one_of_sq; rw [dist_sq_eq]; simp only [moser, pt_zero, pt_one]
    linear_combination (1 / 144 : ℝ) * h3 + (1 / 16 : ℝ) * h11 + (1 / 144 : ℝ) * h311
  · apply moser_dist_eq_one_of_sq; rw [dist_sq_eq]; simp only [moser, pt_zero, pt_one]
    ring

open Classical in
lemma moser_blue_count_le_two {S : Set ℝ²} (hS : UnitDistanceAvoiding S) (z : ℝ²) :
    (if z + moser 0 ∈ S then 1 else 0) + (if z + moser 1 ∈ S then 1 else 0) +
    (if z + moser 2 ∈ S then 1 else 0) + (if z + moser 3 ∈ S then 1 else 0) +
    (if z + moser 4 ∈ S then 1 else 0) + (if z + moser 5 ∈ S then 1 else 0) +
    (if z + moser 6 ∈ S then 1 else 0) ≤ 2 := by
  obtain ⟨e01, e02, e12, e13, e23, e04, e05, e45, e46, e56, e36⟩ := moser_edges
  have hedge : ∀ i j : ℕ, dist (moser i) (moser j) = 1 →
      (if z + moser i ∈ S then 1 else 0) + (if z + moser j ∈ S then 1 else 0) ≤ 1 := by
    intro i j hij
    by_cases hi : z + moser i ∈ S <;> by_cases hj : z + moser j ∈ S
    · exfalso; apply hS (z + moser i) hi (z + moser j) hj; rwa [dist_add_left]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  have h01 := hedge 0 1 e01; have h02 := hedge 0 2 e02; have h12 := hedge 1 2 e12
  have h13 := hedge 1 3 e13; have h23 := hedge 2 3 e23; have h04 := hedge 0 4 e04
  have h05 := hedge 0 5 e05; have h45 := hedge 4 5 e45; have h46 := hedge 4 6 e46
  have h56 := hedge 5 6 e56; have h36 := hedge 3 6 e36
  generalize (if z + moser 0 ∈ S then 1 else 0) = x0 at *
  generalize (if z + moser 1 ∈ S then 1 else 0) = x1 at *
  generalize (if z + moser 2 ∈ S then 1 else 0) = x2 at *
  generalize (if z + moser 3 ∈ S then 1 else 0) = x3 at *
  generalize (if z + moser 4 ∈ S then 1 else 0) = x4 at *
  generalize (if z + moser 5 ∈ S then 1 else 0) = x5 at *
  generalize (if z + moser 6 ∈ S then 1 else 0) = x6 at *
  omega

open Classical in
lemma hasRedCopies_three : HasRedCopies 3 := by
  intro S hS K _hK
  have h_exists : ∃ j : ℕ, j < 7 ∧ ∀ i : Fin 3, K i + moser j ∈ Sᶜ := by
    by_contra hno
    have hcol : ∀ j : ℕ, j < 7 →
        1 ≤ (if K 0 + moser j ∈ S then 1 else 0) +
            (if K 1 + moser j ∈ S then 1 else 0) +
            (if K 2 + moser j ∈ S then 1 else 0) := by
      intro j hj
      by_cases h0 : K 0 + moser j ∈ S
      · simp only [h0, ↓reduceIte]; omega
      · by_cases h1 : K 1 + moser j ∈ S
        · simp only [h0, h1, ↓reduceIte]; omega
        · by_cases h2 : K 2 + moser j ∈ S
          · simp only [h0, h1, h2, ↓reduceIte]; omega
          · exfalso; apply hno; refine ⟨j, hj, ?_⟩; intro i; fin_cases i
            · exact h0
            · exact h1
            · exact h2
    have hr0 := moser_blue_count_le_two hS (K 0)
    have hr1 := moser_blue_count_le_two hS (K 1)
    have hr2 := moser_blue_count_le_two hS (K 2)
    have hc0 := hcol 0 (by decide); have hc1 := hcol 1 (by decide)
    have hc2 := hcol 2 (by decide); have hc3 := hcol 3 (by decide)
    have hc4 := hcol 4 (by decide); have hc5 := hcol 5 (by decide)
    have hc6 := hcol 6 (by decide)
    linarith only [hr0, hr1, hr2, hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  obtain ⟨j, _hj7, hj⟩ := h_exists
  refine ⟨fun i => K i + moser j, hj, ?_⟩
  rw [congruent_iff_dist_eq]
  intro i₁ i₂
  exact dist_add_right (K i₁) (K i₂) (moser j)

end Auxiliary

theorem erdos_214.variants.csizmadia_toth : ¬ HasRedCopies 8 := by
  intro h
  obtain ⟨p, hp_red, hp_cong⟩ := h blueSet blueSet_unitDistanceAvoiding K8 K8_injective
  obtain ⟨θ, ε, hε, hcoords⟩ := congruent_K8_coords p hp_cong
  rcases heptagon_hits_blueSet (p ⟨7, by decide⟩) θ with hc | ⟨j, hj⟩
  · exact hp_red ⟨7, by decide⟩ hc
  · rcases hε with rfl | rfl
    · have hpj := hcoords j
      simp only [one_mul] at hpj
      rw [← hpj] at hj
      exact hp_red ⟨(j : ℕ), by omega⟩ hj
    · let j' : Fin 7 := ⟨(7 - (j : ℕ)) % 7, Nat.mod_lt _ (by decide)⟩
      have hpj' := hcoords j'
      have hu_eq : unitVec (θ + (-1 : ℝ) * ((j' : ℕ) : ℝ) * (2 * Real.pi / 7)) =
          unitVec (θ + ((j : ℕ) : ℝ) * (2 * Real.pi / 7)) := by
        have hmod : ∃ m : ℤ, ((j : ℕ) : ℤ) + ((j' : ℕ) : ℤ) = 7 * m := by
          by_cases hj0 : (j : ℕ) = 0
          · refine ⟨0, ?_⟩; simp [j', hj0]
          · refine ⟨1, ?_⟩
            have hlt : 7 - (j : ℕ) < 7 := by omega
            have hval : (j' : ℕ) = 7 - (j : ℕ) := Nat.mod_eq_of_lt hlt
            omega
        rcases hmod with ⟨m, hm⟩
        have hm' : ((j : ℕ) : ℝ) + ((j' : ℕ) : ℝ) = 7 * (m : ℝ) := by exact_mod_cast hm
        have hshift : θ + (-1 : ℝ) * ((j' : ℕ) : ℝ) * (2 * Real.pi / 7) =
            (θ + ((j : ℕ) : ℝ) * (2 * Real.pi / 7)) - (m : ℝ) * (2 * Real.pi) := by
          linear_combination -(2 * Real.pi / 7) * hm'
        rw [hshift]
        ext i
        fin_cases i
        · simp [unitVec, Real.cos_sub_int_mul_two_pi]
        · simp [unitVec, Real.sin_sub_int_mul_two_pi]
      rw [hu_eq] at hpj'
      rw [← hpj'] at hj
      exact hp_red ⟨(j' : ℕ), by omega⟩ hj

theorem erdos_214.variants.juhasz_twelve_points : ¬ HasRedCopies 12 := by
  intro h12
  exact erdos_214.variants.csizmadia_toth (h12.mono (by decide))

lemma k_le_seven : k ≤ 7 := by
  have hmem_le : ∀ n ∈ {n | HasRedCopies n}, n ≤ 7 := by
    intro n hn
    by_contra hgt
    have h8 : 8 ≤ n := by omega
    exact erdos_214.variants.csizmadia_toth (hn.mono h8)
  exact csSup_le ⟨3, hasRedCopies_three⟩ hmem_le

theorem erdos_214.variants.egmrss : 3 ≤ k ∧ k ≤ 10 ^ 12 := by
  have hbdd : BddAbove {n | HasRedCopies n} := ⟨7, fun n hn => by
    by_contra hgt
    exact erdos_214.variants.csizmadia_toth (hn.mono (by omega : 8 ≤ n))⟩
  refine ⟨le_csSup hbdd hasRedCopies_three, le_trans k_le_seven (by norm_num)⟩

end Erdos214
