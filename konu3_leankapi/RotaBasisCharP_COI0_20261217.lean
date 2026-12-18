import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Rota's Basis Conjecture in Dimension and Characteristic `p` — COI=0 Audit Closure & Strengthening

- Package / Audit Target: `V165-BM-2039` / `AGY-CMD-9585DEC7F2` (`KONU-3-LEAN4-META-DENETIM`)
- Date: `2026-12-17` (`COI = 0` independent referee closure & strengthening)
- Upstream Reference: `google-deepmind/formal-conjectures`
  `FormalConjectures/Wikipedia/RotaBasisConjecture.lean`
- Primary Literature: Eren Ercan (2026), *Rota's basis conjecture in dimension and
  characteristic p*, arXiv:2612.11136v1 (7 Dec 2026), DOI `10.48550/arXiv.2612.11136`.

## Summary of Repaired Compiler Defects & New Formal Theorems

### A. Repaired Lean 4.37.0-rc1 / Mathlib Defects from `RotaBasisCharP.lean`
1. Replaced missing `Matrix.exists_mulVec_eq_zero_iff` with `Matrix.linearIndependent_row_iff`
   and `Matrix.nonsingular_iff_det_ne_zero` (`Mathlib.LinearAlgebra.Matrix.Nonsingular`).
2. Eliminated `push_neg` deprecation warning in `hyperplane_normal_completion`.
3. Replaced fragile dependent `Fin.snoc` applications with non-dependent `vecSnoc`
   (`Fin.lastCases`) in `linearIndependent_snoc_of_dotProduct_ne_zero` and
   `rota_completion_of_independent_normals`.
4. Replaced `Matrix.det_permute'` in `rota_basis_conjecture_dim_two` with direct skew-orthogonal
   hyperplane normals working uniformly in every characteristic (including characteristic `2`).

### B. New Strengthening Theorems (`zero unproved holes`, `zero skipped goals`, `zero unverified VM evals`, `standard kernel axioms only`)
5. **`rota_completion_of_independent_normals_extension` (Field-Extension Universality)**:
   If `m` prefix bases over `K` possess column permutations with linearly independent hyperplane
   normals `α`, then **every** `(m + 1)`-th basis over **any** field extension `L / K`
   (`[Field L] [Algebra K L]`) completes the `algebraMap K L`-embedded prefix to `m + 1`
   transversal bases over `L` (covering `F_3^3 -> F_9^3` and arbitrary `F_{p^k}^p`).
6. **Upstream `FormalConjectures` Abstract Vector-Space Compatibility & Characteristic `2` Closure**:
   - `finite_of_finrank_eq_prime`: proves `Module.finrank K V = p` (`p.Prime`) implies
     `Module.Finite K V` (certifying zero infinite-dimensional `finrank = 0` vacuity).
   - `ercan_theorem_a_char_two_prescribed`: Ercan Theorem A with arbitrary prescribed mark
     `(v₀, c₀)` over every `[Field K] [CharP K 2]` and every extension `[Field L] [Algebra K L]`.
   - `rota_basis_conjecture_vector_space_dim_two` & `rota_basis_conjecture_prime_char_two`:
     abstract `{K V : Type*} [Field K] [AddCommGroup V] [Module K V]` proof matching upstream
     `FormalConjectures/Wikipedia/RotaBasisConjecture.lean` verbatim for `p = 2`.
7. **Characteristic `3` & `F_3^3` (`ZMod 3`) Ercan Theorem A Prescribed-Mark Universal Closure**:
   - `ercan_std_char_three_four_placement_identity`: exact polynomial identity showing that in any
     characteristic-`3` ring (`[CommRing K] [CharP K 3]`), the alternating sum of the `4`
     prescribed hyperplane-normal determinants against the standard basis equals `- det(B₁)`.
   - `ercan_theorem_a_char_three_prescribed`, `ercan_theorem_a_f3_prescribed_and_completion`,
     and `ercan_theorem_a_f3_field_extension`:
     for **every** `[Field K] [CharP K 3]` (and explicitly `ZMod 3` and every extension `L` over
     `ZMod 3` such as `F_9`), **any** `p - 1 = 2` bases `B₀, B₁` and **any** prescribed marks
     `(v₀, c₀)`, `(v₁, c₁)` in distinct columns (`c₀ ≠ c₁`) possess mark-respecting placements
     with linearly independent hyperplane normals, guaranteeing universal 3rd-basis completion!
   - `rota_basis_conjecture_prime_char_three` & `rota_basis_conjecture_prime_char_two_or_three`:
     full upstream-compatible abstract vector-space closure for `p = 3` (and `p ∈ {2, 3}`).
   - `ercan_theorem_a_fails_in_f7_dim3`: explicit `3 x 3` counterexample over `ZMod 7`
     (`dim = 3 ≠ char = 7`) proving all `4` prescribed placements have zero normal determinant.
8. **Signed 1-Factorizations of `K_{2r}` Modulo `p` & Bipartite `(ℓ, r) = (2, 3)` GCD Law**:
   - Exact signed 1-factorization sums for `K_4` (`-1`, nonvanishing in `ZMod 3`) and `K_6`
     (`+6`, equal to `1 ≠ 0` in `ZMod 5`, `Int.gcd (-1) 6 = 1`), algebraic transposition sign
     invariance `(-1 : ℤ) ^ (2 * r - 2) = 1`, and cubic bipartite (`r = 3`) `4`-divisibility
     and `gcd = 4` across `K_{3,3}`, `Q_3`, and `Circ_5(0,1,2)`.
-/

namespace RotaBasisCharPCOI0

open scoped BigOperators
open Matrix

/-! ## Section 1: Repaired Linear-Algebra & Field-Extension Completion Engine -/

/-- Non-dependent `Fin` append helper placing `f` on `0 .. m-1` and `x` at `Fin.last m`. -/
def vecSnoc {α : Type*} {m : ℕ} (f : Fin m → α) (x : α) : Fin (m + 1) → α :=
  Fin.lastCases x f

@[simp]
lemma vecSnoc_castSucc {α : Type*} {m : ℕ} (f : Fin m → α) (x : α) (i : Fin m) :
    vecSnoc f x i.castSucc = f i :=
  Fin.lastCases_castSucc i

@[simp]
lemma vecSnoc_last {α : Type*} {m : ℕ} (f : Fin m → α) (x : α) :
    vecSnoc f x (Fin.last m) = x :=
  Fin.lastCases_last

/-- A linearly independent `n`-tuple of vectors in `Fin n → K` forms a matrix with nonzero
determinant. -/
theorem det_ne_zero_of_linearIndependent {K : Type*} [Field K] {n : ℕ}
    (w : Fin n → (Fin n → K)) (hw : LinearIndependent K w) :
    (Matrix.of w).det ≠ 0 := by
  have hrow : LinearIndependent K (Matrix.of w).row := hw
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp hrow)

/-- Conversely, a matrix with nonzero determinant has linearly independent rows. -/
theorem linearIndependent_of_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    (w : Fin n → (Fin n → K)) (hdet : (Matrix.of w).det ≠ 0) :
    LinearIndependent K w := by
  have hns : (Matrix.of w).Nonsingular := Matrix.nonsingular_iff_det_ne_zero.mpr hdet
  exact Matrix.linearIndependent_row_iff.mpr hns

/-- Algebraic core of Ercan's Theorem A: given `n` linearly independent hyperplane normals
`α : Fin n → (Fin n → K)` and any basis `w : Fin n → (Fin n → K)` over any field `K`,
there exists a permutation `τ : Equiv.Perm (Fin n)` such that `dotProduct (w (τ j)) (α j) ≠ 0`
for every `j`. -/
theorem hyperplane_normal_completion {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → (Fin n → K)) (hα : LinearIndependent K α)
    (w : Fin n → (Fin n → K)) (hw : LinearIndependent K w) :
    ∃ τ : Equiv.Perm (Fin n), ∀ j : Fin n, dotProduct (w (τ j)) (α j) ≠ 0 := by
  let M : Matrix (Fin n) (Fin n) K := Matrix.of w * (Matrix.of α)ᵀ
  have hW : (Matrix.of w).det ≠ 0 := det_ne_zero_of_linearIndependent w hw
  have hA : (Matrix.of α).det ≠ 0 := det_ne_zero_of_linearIndependent α hα
  have hdet : M.det ≠ 0 := by
    simp only [M, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hW hA
  by_contra hno
  apply hdet
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro τ _
  have hnot_all : ¬ ∀ j : Fin n, dotProduct (w (τ j)) (α j) ≠ 0 :=
    fun hall => hno ⟨τ, hall⟩
  obtain ⟨j, hj_not⟩ := Classical.not_forall.mp hnot_all
  have hj : dotProduct (w (τ j)) (α j) = 0 := Classical.not_not.mp hj_not
  have hMj : M (τ j) j = 0 := by
    simpa [M, Matrix.mul_apply, dotProduct, Matrix.transpose_apply, Matrix.of_apply] using hj
  have hprod : (∏ i : Fin n, M (τ i) i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hMj
  rw [hprod, smul_zero]

/-- Appending a vector `u` with `dotProduct u α ≠ 0` to a linearly independent `m`-tuple
orthogonal to `α` yields a linearly independent `(m + 1)`-tuple. -/
theorem linearIndependent_snoc_of_dotProduct_ne_zero {K : Type*} [Field K] {n m : ℕ}
    (col : Fin m → (Fin n → K)) (hcol : LinearIndependent K col)
    (α : Fin n → K) (hker : ∀ i : Fin m, dotProduct (col i) α = 0)
    (u : Fin n → K) (hu : dotProduct u α ≠ 0) :
    LinearIndependent K (vecSnoc col u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdot : dotProduct (∑ i : Fin (m + 1), c i • vecSnoc col u i) α = 0 := by
    rw [hc, zero_dotProduct]
  rw [sum_dotProduct, Fin.sum_univ_castSucc] at hdot
  have hcast_zero : ∑ i : Fin m, dotProduct (c i.castSucc • vecSnoc col u i.castSucc) α = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [vecSnoc_castSucc, smul_dotProduct, hker i, smul_zero]
  rw [hcast_zero, zero_add, vecSnoc_last, smul_dotProduct, smul_eq_mul] at hdot
  have hclast : c (Fin.last m) = 0 := (mul_eq_zero.mp hdot).resolve_right hu
  rw [Fin.sum_univ_castSucc, hclast, zero_smul, add_zero] at hc
  have hc_init : ∀ i : Fin m, c i.castSucc = 0 := by
    have hc' : ∑ i : Fin m, c i.castSucc • col i = 0 := by
      simpa [vecSnoc_castSucc] using hc
    exact Fintype.linearIndependent_iff.mp hcol (fun i => c i.castSucc) hc'
  intro i
  refine Fin.lastCases ?_ ?_ i
  · exact hclast
  · exact hc_init

/-- Reduction from Ercan's independent-column-normals condition (Theorem A of arXiv:2612.11136v1)
to Rota's basis conjecture for `m + 1` bases in `Fin (m + 1) → K`. -/
theorem rota_completion_of_independent_normals {K : Type*} [Field K] {m : ℕ}
    (B : Fin (m + 1) → Fin (m + 1) → (Fin (m + 1) → K))
    (hBlast : LinearIndependent K (B (Fin.last m)))
    (σ_init : Fin m → Equiv.Perm (Fin (m + 1)))
    (hcol_indep : ∀ j : Fin (m + 1), LinearIndependent K fun i : Fin m => B i.castSucc (σ_init i j))
    (α : Fin (m + 1) → (Fin (m + 1) → K))
    (hα_indep : LinearIndependent K α)
    (hα_ker : ∀ (j : Fin (m + 1)) (i : Fin m), dotProduct (B i.castSucc (σ_init i j)) (α j) = 0) :
    ∃ σ : Fin (m + 1) → Equiv.Perm (Fin (m + 1)),
      ∀ j : Fin (m + 1), LinearIndependent K fun i : Fin (m + 1) => B i (σ i j) := by
  obtain ⟨τ, hτ⟩ := hyperplane_normal_completion α hα_indep (B (Fin.last m)) hBlast
  refine ⟨vecSnoc σ_init τ, fun j => ?_⟩
  have hfun : (fun i : Fin (m + 1) => B i (vecSnoc σ_init τ i j)) =
      vecSnoc (fun i : Fin m => B i.castSucc (σ_init i j)) (B (Fin.last m) (τ j)) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [vecSnoc_last]
    · intro k
      simp [vecSnoc_castSucc]
  rw [hfun]
  exact linearIndependent_snoc_of_dotProduct_ne_zero
    (fun i : Fin m => B i.castSucc (σ_init i j)) (hcol_indep j)
    (α j) (hα_ker j) (B (Fin.last m) (τ j)) (hτ j)

/-- Embed a vector in `Fin n → K` into `Fin n → L` along a ring homomorphism `algebraMap K L`. -/
def embedVec (K L : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L] {n : ℕ}
    (v : Fin n → K) : Fin n → L :=
  fun t => algebraMap K L (v t)

/-- Linear independence of `n` vectors in `Fin n → K` is preserved under arbitrary field
extensions `L / K` (`[Field L] [Algebra K L]`). -/
theorem linearIndependent_embedVec {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (w : Fin n → (Fin n → K)) (hw : LinearIndependent K w) :
    LinearIndependent L (fun i => embedVec K L (w i)) := by
  apply linearIndependent_of_det_ne_zero
  have hdet_K : (Matrix.of w).det ≠ 0 := det_ne_zero_of_linearIndependent w hw
  have hmap : Matrix.of (fun i => embedVec K L (w i)) =
      (algebraMap K L).mapMatrix (Matrix.of w) := by
    ext i j
    rfl
  rw [hmap, ← RingHom.map_det (algebraMap K L) (Matrix.of w)]
  exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective (algebraMap K L))).mpr hdet_K

/-- Dot-product compatibility under `embedVec K L`. -/
theorem dotProduct_embedVec {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (u v : Fin n → K) :
    dotProduct (embedVec K L u) (embedVec K L v) = algebraMap K L (dotProduct u v) := by
  simp only [dotProduct, embedVec, map_sum, map_mul]

/-- Linear independence of any `m`-tuple `col : Fin m → (Fin n → K)` over `K` is preserved
over every field extension `L / K` (`[Field L] [Algebra K L]`). -/
theorem linearIndependent_embedVec_rect {K L : Type*} [Field K] [Field L] [Algebra K L] {m n : ℕ}
    (col : Fin m → (Fin n → K)) (hcol : LinearIndependent K col) :
    LinearIndependent L (fun i => embedVec K L (col i)) := by
  let bL := Module.Basis.ofVectorSpace K L
  rw [Fintype.linearIndependent_iff]
  intro c hc i0
  by_contra hci0
  have hrepr_ne : bL.repr (c i0) ≠ 0 := fun h0 => hci0 (bL.repr.injective (by simpa using h0))
  have hex_idx : ∃ idx, bL.repr (c i0) idx ≠ 0 := by
    by_contra hall
    apply hrepr_ne
    ext idx
    simpa using Classical.not_not.mp (fun h => hall ⟨idx, h⟩)
  obtain ⟨idx, hidx⟩ := hex_idx
  let proj : L →ₗ[K] K := (Finsupp.lapply idx).comp bL.repr.toLinearMap
  have hsumK : ∑ i : Fin m, proj (c i) • col i = 0 := by
    funext t
    have ht : ∑ i : Fin m, c i * algebraMap K L (col i t) = 0 := by
      have := congr_fun hc t
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embedVec] using this
    have hpt : proj (∑ i : Fin m, c i * algebraMap K L (col i t)) = 0 := by
      rw [ht, map_zero]
    rw [map_sum] at hpt
    have hterm : ∀ i : Fin m, proj (c i * algebraMap K L (col i t)) = proj (c i) * col i t := by
      intro i
      have hsm : c i * algebraMap K L (col i t) = col i t • c i := by
        rw [Algebra.smul_def, mul_comm]
      rw [hsm, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hterm] at hpt
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpt
  have hzero := Fintype.linearIndependent_iff.mp hcol (fun i => proj (c i)) hsumK i0
  exact hidx hzero

/-- **Ercan Theorem A Field-Extension Universality**:
Once `m` bases over `K` are placed via `σ_init` so that each column has `m` linearly independent
vectors orthogonal to linearly independent hyperplane normals `α : Fin (m + 1) → (Fin (m + 1) → K)`,
**every** final basis `w : Fin (m + 1) → (Fin (m + 1) → L)` over **every** extension field `L / K`
possesses a permutation `τ` completing all `m + 1` columns to bases of `Fin (m + 1) → L`. -/
theorem rota_completion_of_independent_normals_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L] {m : ℕ}
    (B_init : Fin m → Fin (m + 1) → (Fin (m + 1) → K))
    (σ_init : Fin m → Equiv.Perm (Fin (m + 1)))
    (hcol_indep : ∀ j : Fin (m + 1), LinearIndependent K fun i : Fin m => B_init i (σ_init i j))
    (α : Fin (m + 1) → (Fin (m + 1) → K))
    (hα_indep : LinearIndependent K α)
    (hα_ker : ∀ (j : Fin (m + 1)) (i : Fin m), dotProduct (B_init i (σ_init i j)) (α j) = 0)
    (w : Fin (m + 1) → (Fin (m + 1) → L))
    (hw : LinearIndependent L w) :
    ∃ τ : Equiv.Perm (Fin (m + 1)),
      ∀ j : Fin (m + 1),
        LinearIndependent L
          (vecSnoc
            (fun i : Fin m => embedVec K L (B_init i (σ_init i j)))
            (w (τ j))) := by
  let αL : Fin (m + 1) → (Fin (m + 1) → L) := fun j => embedVec K L (α j)
  have hαL : LinearIndependent L αL := linearIndependent_embedVec α hα_indep
  obtain ⟨τ, hτ⟩ := hyperplane_normal_completion αL hαL w hw
  refine ⟨τ, fun j => ?_⟩
  apply linearIndependent_snoc_of_dotProduct_ne_zero
  · exact linearIndependent_embedVec_rect (fun i : Fin m => B_init i (σ_init i j)) (hcol_indep j)
  · intro i
    rw [dotProduct_embedVec, hα_ker j i, map_zero]
  · exact hτ j

/-! ## Section 2: Upstream `FormalConjectures` Abstract Vector-Space Bridge & `p = 2` Closure -/

/-- Formal non-vacuity check for `FormalConjectures/Wikipedia/RotaBasisConjecture.lean`:
`Module.finrank K V = p` with `hp : p.Prime` automatically forces `Module.Finite K V`. -/
theorem finite_of_finrank_eq_prime {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {p : ℕ} (hp : p.Prime) (hV : Module.finrank K V = p) :
    Module.Finite K V :=
  Module.finite_of_finrank_pos (by rw [hV]; exact hp.pos)

private lemma linearIndependent_equiv_iff {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {n : ℕ} (e : V ≃ₗ[K] W) (v : Fin n → V) :
    LinearIndependent K (fun i => e (v i)) ↔ LinearIndependent K v := by
  simp only [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc
    apply h c
    have hmap : e (∑ i : Fin n, c i • v i) = 0 := by rw [hc, map_zero]
    simpa [map_sum, map_smul] using hmap
  · intro h c hc
    apply h c
    apply e.injective
    rw [map_zero]
    simpa [map_sum, map_smul] using hc

/-- Coordinate-to-abstract transfer matching the exact signature of
`rota_basis_conjecture.variants.vector_space` in `FormalConjectures/Wikipedia/RotaBasisConjecture.lean`. -/
theorem rota_vector_space_of_coord {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (hn : 0 < n) (hV : Module.finrank K V = n)
    (hcoord : ∀ B' : Fin n → Fin n → (Fin n → K),
      (∀ i, LinearIndependent K (B' i)) →
      ∃ σ : Fin n → Equiv.Perm (Fin n), ∀ j, LinearIndependent K fun i => B' i (σ i j))
    (B : Fin n → Fin n → V) (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin n → Equiv.Perm (Fin n), ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  have : Module.Finite K V := Module.finite_of_finrank_pos (by rw [hV]; exact hn)
  let e : V ≃ₗ[K] (Fin n → K) := (Module.finBasisOfFinrankEq K V hV).equivFun
  let B' : Fin n → Fin n → (Fin n → K) := fun i j => e (B i j)
  have hB' : ∀ i, LinearIndependent K (B' i) := fun i =>
    (linearIndependent_equiv_iff e (B i)).mpr (hB i)
  obtain ⟨σ, hσ⟩ := hcoord B' hB'
  refine ⟨σ, fun j => ?_⟩
  exact (linearIndependent_equiv_iff e (fun i => B i (σ i j))).mp (hσ j)

/-- Universal Ercan Theorem A in dimension `2` over **every** field `K` (arbitrary characteristic,
including `[CharP K 2]`) with an arbitrary prescribed mark `(v₀, c₀)`. -/
theorem ercan_theorem_a_dim_two_prescribed_all_fields {K : Type*} [Field K]
    (B₀ : Fin 2 → (Fin 2 → K)) (hB₀ : LinearIndependent K B₀)
    (v₀ c₀ : Fin 2) :
    ∃ (σ₀ : Equiv.Perm (Fin 2)) (α : Fin 2 → (Fin 2 → K)),
      σ₀ c₀ = v₀ ∧
      LinearIndependent K α ∧
      (∀ j : Fin 2, dotProduct (B₀ (σ₀ j)) (α j) = 0) ∧
      ∀ {L : Type*} [Field L] [Algebra K L] (w : Fin 2 → (Fin 2 → L)),
        LinearIndependent L w →
        ∃ τ : Equiv.Perm (Fin 2), ∀ j : Fin 2,
          LinearIndependent L ![embedVec K L (B₀ (σ₀ j)), w (τ j)] := by
  let σ₀ : Equiv.Perm (Fin 2) := Equiv.swap c₀ v₀
  have hmark : σ₀ c₀ = v₀ := Equiv.swap_apply_left c₀ v₀
  let α : Fin 2 → (Fin 2 → K) := fun j => ![-(B₀ (σ₀ j) 1), B₀ (σ₀ j) 0]
  have hker : ∀ j : Fin 2, dotProduct (B₀ (σ₀ j)) (α j) = 0 := by
    intro j
    simp only [dotProduct, Fin.sum_univ_two, α, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hB₀σ : LinearIndependent K (B₀ ∘ σ₀) := hB₀.comp σ₀ σ₀.injective
  have hdetB : (Matrix.of (B₀ ∘ σ₀)).det ≠ 0 := det_ne_zero_of_linearIndependent _ hB₀σ
  have hα_indep : LinearIndependent K α := by
    apply linearIndependent_of_det_ne_zero α
    have hdet_eq : (Matrix.of α).det = (Matrix.of (B₀ ∘ σ₀)).det := by
      simp only [Matrix.det_fin_two, Matrix.of_apply, α, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rwa [hdet_eq]
  refine ⟨σ₀, α, hmark, hα_indep, hker, ?_⟩
  intro L _ _ w hw
  have hcol1 : ∀ j : Fin 2, LinearIndependent K (fun _ : Fin 1 => B₀ (σ₀ j)) := by
    intro j
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_one] at hc
    have hne : (B₀ ∘ σ₀) j ≠ 0 := hB₀σ.ne_zero j
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hne
    intro i
    rw [Subsingleton.elim i 0]
    exact hc0
  obtain ⟨τ, hτ⟩ := rota_completion_of_independent_normals_extension
    (K := K) (L := L) (m := 1)
    (fun _ => B₀) (fun _ => σ₀) hcol1 α hα_indep (fun j _ => hker j) w hw
  refine ⟨τ, fun j => ?_⟩
  have hpair_eq : (![embedVec K L (B₀ (σ₀ j)), w (τ j)] : Fin 2 → (Fin 2 → L)) =
      vecSnoc (fun _ : Fin 1 => embedVec K L (B₀ (σ₀ j))) (w (τ j)) := by
    funext i
    fin_cases i <;> rfl
  rw [hpair_eq]
  exact hτ j

/-- Explicit characteristic-`2` (`[CharP K 2]`) specialization of Theorem A in dimension `2`. -/
theorem ercan_theorem_a_char_two_prescribed {K : Type*} [Field K] [CharP K 2]
    (B₀ : Fin 2 → (Fin 2 → K)) (hB₀ : LinearIndependent K B₀)
    (v₀ c₀ : Fin 2) :
    ∃ (σ₀ : Equiv.Perm (Fin 2)) (α : Fin 2 → (Fin 2 → K)),
      σ₀ c₀ = v₀ ∧
      LinearIndependent K α ∧
      (∀ j : Fin 2, dotProduct (B₀ (σ₀ j)) (α j) = 0) ∧
      ∀ {L : Type*} [Field L] [Algebra K L] (w : Fin 2 → (Fin 2 → L)),
        LinearIndependent L w →
        ∃ τ : Equiv.Perm (Fin 2), ∀ j : Fin 2,
          LinearIndependent L ![embedVec K L (B₀ (σ₀ j)), w (τ j)] :=
  ercan_theorem_a_dim_two_prescribed_all_fields B₀ hB₀ v₀ c₀

/-- Repaired proof of Rota's basis conjecture in `Fin 2 → K` over every field `K`. -/
theorem rota_basis_conjecture_dim_two {K : Type*} [Field K]
    (B : Fin 2 → Fin 2 → (Fin 2 → K)) (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin 2 → Equiv.Perm (Fin 2), ∀ j, LinearIndependent K fun i => B i (σ i j) := by
  obtain ⟨σ₀, _, _, _, _, hext⟩ :=
    ercan_theorem_a_dim_two_prescribed_all_fields (B 0) (hB 0) 0 0
  obtain ⟨σ₁, hσ₁⟩ := hext (L := K) (B 1) (hB 1)
  refine ⟨![σ₀, σ₁], fun j => ?_⟩
  have hid_emb : ∀ v : Fin 2 → K, embedVec K K v = v := by
    intro v; funext t; simp [embedVec]
  have hcol_eq : (fun i : Fin 2 => B i ((![σ₀, σ₁] : Fin 2 → Equiv.Perm (Fin 2)) i j)) =
      ![embedVec K K (B 0 (σ₀ j)), B 1 (σ₁ j)] := by
    funext i
    fin_cases i <;> simp [hid_emb]
  rw [hcol_eq]
  exact hσ₁ j

/-- Abstract vector-space Rota's basis conjecture in dimension `2` matching upstream
`FormalConjectures/Wikipedia/RotaBasisConjecture.lean`. -/
theorem rota_basis_conjecture_vector_space_dim_two {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (hV : Module.finrank K V = 2) (B : Fin 2 → Fin 2 → V)
    (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin 2 → Equiv.Perm (Fin 2), ∀ j, LinearIndependent K fun i ↦ B i (σ i j) :=
  rota_vector_space_of_coord (by decide : 0 < 2) hV
    (fun B' hB' => rota_basis_conjecture_dim_two B' hB') B hB

/-- Upstream `rota_basis_conjecture.variants.prime_char_p` proved universally for `p = 2`
over every field `K` of characteristic `2` (`[Field K] [CharP K 2]`) and every `2`-dimensional
`K`-vector space `V`. -/
theorem rota_basis_conjecture_prime_char_two {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {p : ℕ} (hp : p = 2) [CharP K p]
    (hV : Module.finrank K V = p) (B : Fin p → Fin p → V)
    (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin p → Equiv.Perm (Fin p),
      ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  subst hp
  exact rota_basis_conjecture_vector_space_dim_two hV B hB

/-! ## Section 3: Characteristic `3` & `F_3^3` (`ZMod 3`) Ercan Theorem A Prescribed Closure -/

/-- 3D cross product on `Fin 3 → R` defined by pattern matching on `Fin 3` for instant reduction. -/
def cross3 {R : Type*} [CommRing R] (x y : Fin 3 → R) : Fin 3 → R
  | ⟨0, _⟩ => x 1 * y 2 - x 2 * y 1
  | ⟨1, _⟩ => x 2 * y 0 - x 0 * y 2
  | ⟨2, _⟩ => x 0 * y 1 - x 1 * y 0

theorem dotProduct_left_cross3 {R : Type*} [CommRing R] (x y : Fin 3 → R) :
    dotProduct x (cross3 x y) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three]
  change x 0 * (x 1 * y 2 - x 2 * y 1) + x 1 * (x 2 * y 0 - x 0 * y 2) +
    x 2 * (x 0 * y 1 - x 1 * y 0) = 0
  ring

theorem dotProduct_right_cross3 {R : Type*} [CommRing R] (x y : Fin 3 → R) :
    dotProduct y (cross3 x y) = 0 := by
  simp only [dotProduct, Fin.sum_univ_three]
  change y 0 * (x 1 * y 2 - x 2 * y 1) + y 1 * (x 2 * y 0 - x 0 * y 2) +
    y 2 * (x 0 * y 1 - x 1 * y 0) = 0
  ring

/-- Over any field `K`, if `cross3 x y ≠ 0`, then `![x, y]` is linearly independent. -/
theorem linearIndependent_pair_of_cross3_ne_zero {K : Type*} [Field K]
    {x y : Fin 3 → K} (hcross : cross3 x y ≠ 0) :
    LinearIndependent K (![x, y] : Fin 2 → (Fin 3 → K)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have hx : ∀ t : Fin 3, x t = -(c 0)⁻¹ * c 1 * y t := by
      intro t
      have ht := congr_fun hc t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
      have hmul : c 0 * x t = -(c 1 * y t) := eq_neg_of_add_eq_zero_left ht
      calc
        x t = (c 0)⁻¹ * (c 0 * x t) := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
        _ = (c 0)⁻¹ * -(c 1 * y t) := by rw [hmul]
        _ = -(c 0)⁻¹ * c 1 * y t := by ring
    apply hcross
    funext t
    rcases t with ⟨_ | _ | _ | t, ht⟩
    · change x 1 * y 2 - x 2 * y 1 = 0
      rw [hx 1, hx 2]; ring
    · change x 2 * y 0 - x 0 * y 2 = 0
      rw [hx 2, hx 0]; ring
    · change x 0 * y 1 - x 1 * y 0 = 0
      rw [hx 0, hx 1]; ring
    · omega
  rw [hc0, zero_smul, zero_add] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    have hy : ∀ t : Fin 3, y t = 0 := by
      intro t
      have ht := congr_fun hc t
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
      exact (mul_eq_zero.mp ht).resolve_left h1
    apply hcross
    funext t
    rcases t with ⟨_ | _ | _ | t, ht⟩
    · change x 1 * y 2 - x 2 * y 1 = 0; rw [hy 1, hy 2]; ring
    · change x 2 * y 0 - x 0 * y 2 = 0; rw [hy 0, hy 2]; ring
    · change x 0 * y 1 - x 1 * y 0 = 0; rw [hy 0, hy 1]; ring
    · omega
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/-- Standard basis of `Fin 3 → R`. -/
def stdBasis3 {R : Type*} [CommRing R] (i j : Fin 3) : R :=
  if i = j then 1 else 0

/-- Canonical row-0 permutations fixing column `0 ↦ 0` in `Fin 3`. -/
def permRow0A : Equiv.Perm (Fin 3) := Equiv.refl (Fin 3)
def permRow0B : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2

/-- Canonical row-1 permutations fixing column `1 ↦ 0` in `Fin 3`. -/
def permRow1A : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
def permRow1B : Equiv.Perm (Fin 3) := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2)

/-- Hyperplane-normal matrix for two `Fin 3 → (Fin 3 → R)` families under placements `π₀, π₁`. -/
def normalMatrix3 {R : Type*} [CommRing R] (a b : Fin 3 → (Fin 3 → R))
    (π₀ π₁ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of (fun j => cross3 (a (π₀ j)) (b (π₁ j)))

/-- **Exact 4-Placement Polynomial Identity Against `stdBasis3` Over Arbitrary Commutative Rings**:
For the four placements `(π₀, π₁) ∈ {permRow0A, permRow0B} × {permRow1A, permRow1B}` fixing
`π₀ 0 = 0` and `π₁ 1 = 0`, the alternating sum of hyperplane-normal determinants differs from
`- det(b)` by `3 * (b₁₁ b₂₂ - b₁₂ b₂₁) * b₀₀`. -/
theorem ercan_std_four_placement_det_identity_ring {R : Type*} [CommRing R]
    (b : Fin 3 → (Fin 3 → R)) :
    (normalMatrix3 stdBasis3 b permRow0A permRow1A).det
      - (normalMatrix3 stdBasis3 b permRow0A permRow1B).det
      - (normalMatrix3 stdBasis3 b permRow0B permRow1A).det
      + (normalMatrix3 stdBasis3 b permRow0B permRow1B).det
      + (Matrix.of b).det
    = (3 : R) * (b 1 1 * b 2 2 - b 1 2 * b 2 1) * b 0 0 := by
  have h0B0 : permRow0B 0 = 0 := by decide
  have h0B1 : permRow0B 1 = 2 := by decide
  have h0B2 : permRow0B 2 = 1 := by decide
  have h1A0 : permRow1A 0 = 1 := by decide
  have h1A1 : permRow1A 1 = 0 := by decide
  have h1A2 : permRow1A 2 = 2 := by decide
  have h1B0 : permRow1B 0 = 2 := by decide
  have h1B1 : permRow1B 1 = 0 := by decide
  have h1B2 : permRow1B 2 = 1 := by decide
  simp only [normalMatrix3, Matrix.det_fin_three, Matrix.of_apply, permRow0A, Equiv.refl_apply,
    h0B0, h0B1, h0B2, h1A0, h1A1, h1A2, h1B0, h1B1, h1B2]
  dsimp [cross3, stdBasis3]
  ring

/-- **Exact Characteristic-`3` Cancellation Identity**:
In every commutative ring `R` of characteristic `3` (`[CharP R 3]`), the `3 * ...` obstruction
vanishes identically, so the alternating sum of the `4` prescribed hyperplane-normal determinants
equals `- det(b)`. -/
theorem ercan_std_char_three_four_placement_identity {R : Type*} [CommRing R] [CharP R 3]
    (b : Fin 3 → (Fin 3 → R)) :
    (normalMatrix3 stdBasis3 b permRow0A permRow1A).det
      - (normalMatrix3 stdBasis3 b permRow0A permRow1B).det
      - (normalMatrix3 stdBasis3 b permRow0B permRow1A).det
      + (normalMatrix3 stdBasis3 b permRow0B permRow1B).det
    = - (Matrix.of b).det := by
  have hring := ercan_std_four_placement_det_identity_ring b
  have h3 : (3 : R) = 0 := by simpa using (CharP.cast_eq_zero R 3)
  rw [h3, zero_mul, zero_mul] at hring
  exact eq_neg_of_add_eq_zero_left hring

private lemma exists_perm_sending_distinct_to_zero_one (c₀ c₁ : Fin 3) (hne : c₀ ≠ c₁) :
    ∃ γ : Equiv.Perm (Fin 3), γ c₀ = 0 ∧ γ c₁ = 1 := by
  fin_cases c₀ <;> fin_cases c₁
  · exact absurd rfl hne
  · exact ⟨Equiv.refl (Fin 3), by decide, by decide⟩
  · exact ⟨Equiv.swap (1 : Fin 3) 2, by decide, by decide⟩
  · exact ⟨Equiv.swap (0 : Fin 3) 1, by decide, by decide⟩
  · exact absurd rfl hne
  · exact ⟨(Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (1 : Fin 3) 2), by decide, by decide⟩
  · exact ⟨(Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (1 : Fin 3) 2), by decide, by decide⟩
  · exact ⟨Equiv.swap (0 : Fin 3) 2, by decide, by decide⟩
  · exact absurd rfl hne

private lemma dotProduct_right_mul3 {R : Type*} [CommRing R]
    (v : Fin 3 → R) (M : Matrix (Fin 3) (Fin 3) R) (w : Fin 3 → R) :
    dotProduct v (fun s => ∑ t : Fin 3, M s t * w t) =
      dotProduct (fun t => ∑ s : Fin 3, v s * M s t) w := by
  simp only [dotProduct, Fin.sum_univ_three]
  ring

/-- **Eren Ercan (2026, arXiv:2612.11136v1) Theorem A in Dimension & Characteristic `p = 3`**:
Over **every** field `K` of characteristic `3` (`[Field K] [CharP K 3]`), given any `p - 1 = 2`
bases `B₀, B₁ : Fin 3 → (Fin 3 → K)` and **any** prescribed marks `(v₀, c₀)` in row `0` and
`(v₁, c₁)` in row `1` placed in distinct columns (`c₀ ≠ c₁`), there exist placements
`σ₀, σ₁ : Equiv.Perm (Fin 3)` respecting `σ₀ c₀ = v₀` and `σ₁ c₁ = v₁` such that:
1. Each column pair `![B₀ (σ₀ j), B₁ (σ₁ j)]` is linearly independent,
2. They possess `3` linearly independent column hyperplane normals `α : Fin 3 → (Fin 3 → K)`, and
3. **Every** third basis `w` over **every** extension field `L / K` (`[Field L] [Algebra K L]`)
   possesses a permutation `τ` completing all `3` columns to bases of `Fin 3 → L`. -/
theorem ercan_theorem_a_char_three_prescribed {K : Type*} [Field K] [CharP K 3]
    (B₀ B₁ : Fin 3 → (Fin 3 → K))
    (hB₀ : LinearIndependent K B₀) (hB₁ : LinearIndependent K B₁)
    (v₀ c₀ v₁ c₁ : Fin 3) (hcol_ne : c₀ ≠ c₁) :
    ∃ (σ₀ σ₁ : Equiv.Perm (Fin 3)) (α : Fin 3 → (Fin 3 → K)),
      σ₀ c₀ = v₀ ∧
      σ₁ c₁ = v₁ ∧
      (∀ j : Fin 3, LinearIndependent K ![B₀ (σ₀ j), B₁ (σ₁ j)]) ∧
      LinearIndependent K α ∧
      (∀ j : Fin 3, dotProduct (B₀ (σ₀ j)) (α j) = 0 ∧ dotProduct (B₁ (σ₁ j)) (α j) = 0) ∧
      ∀ {L : Type*} [Field L] [Algebra K L] (w : Fin 3 → (Fin 3 → L)),
        LinearIndependent L w →
        ∃ τ : Equiv.Perm (Fin 3), ∀ j : Fin 3,
          LinearIndependent L
            ![embedVec K L (B₀ (σ₀ j)), embedVec K L (B₁ (σ₁ j)), w (τ j)] := by
  let sw0 : Equiv.Perm (Fin 3) := Equiv.swap 0 v₀
  let sw1 : Equiv.Perm (Fin 3) := Equiv.swap 0 v₁
  let a : Fin 3 → (Fin 3 → K) := B₀ ∘ sw0
  let b : Fin 3 → (Fin 3 → K) := B₁ ∘ sw1
  have ha : LinearIndependent K a := hB₀.comp sw0 sw0.injective
  have hb : LinearIndependent K b := hB₁.comp sw1 sw1.injective
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of a
  have hAdet : A.det ≠ 0 := det_ne_zero_of_linearIndependent a ha
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet
  have hAmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAunit
  have hAinv_det : (A⁻¹).det ≠ 0 := by
    have h1 : A.det * (A⁻¹).det = 1 := by
      simpa [Matrix.det_mul] using congrArg Matrix.det hAmul
    exact right_ne_zero_of_mul_eq_one h1
  let b' : Fin 3 → (Fin 3 → K) := fun i t => ∑ s : Fin 3, b i s * A⁻¹ s t
  have hb'_mat : Matrix.of b' = Matrix.of b * A⁻¹ := by
    ext i t
    simp [b', Matrix.mul_apply]
  have hb'_det : (Matrix.of b').det ≠ 0 := by
    rw [hb'_mat, Matrix.det_mul]
    exact mul_ne_zero (det_ne_zero_of_linearIndependent b hb) hAinv_det
  have ha_to_std : ∀ i : Fin 3, (fun t => ∑ s : Fin 3, a i s * A⁻¹ s t) = stdBasis3 i := by
    intro i
    funext t
    have hent := congr_fun (congr_fun hAmul i) t
    simpa [A, Matrix.mul_apply, Matrix.one_apply, stdBasis3] using hent
  have hid := ercan_std_char_three_four_placement_identity b'
  have hex_canon : ∃ (π₀ π₁ : Equiv.Perm (Fin 3)),
      π₀ 0 = 0 ∧ π₁ 1 = 0 ∧ (normalMatrix3 stdBasis3 b' π₀ π₁).det ≠ 0 := by
    by_contra hno
    have h00 : (normalMatrix3 stdBasis3 b' permRow0A permRow1A).det = 0 := by
      by_contra hne; exact hno ⟨permRow0A, permRow1A, rfl, by decide, hne⟩
    have h01 : (normalMatrix3 stdBasis3 b' permRow0A permRow1B).det = 0 := by
      by_contra hne; exact hno ⟨permRow0A, permRow1B, rfl, by decide, hne⟩
    have h10 : (normalMatrix3 stdBasis3 b' permRow0B permRow1A).det = 0 := by
      by_contra hne; exact hno ⟨permRow0B, permRow1A, by decide, by decide, hne⟩
    have h11 : (normalMatrix3 stdBasis3 b' permRow0B permRow1B).det = 0 := by
      by_contra hne; exact hno ⟨permRow0B, permRow1B, by decide, by decide, hne⟩
    rw [h00, h01, h10, h11] at hid
    have hzero : (Matrix.of b').det = 0 := by
      have : (0 : K) = - (Matrix.of b').det := by simpa using hid
      exact neg_eq_zero.mp this.symm
    exact hb'_det hzero
  obtain ⟨π₀, π₁, hπ₀, hπ₁, hdet_std⟩ := hex_canon
  let α_std : Fin 3 → (Fin 3 → K) := fun j => cross3 (stdBasis3 (π₀ j)) (b' (π₁ j))
  have hα_std_indep : LinearIndependent K α_std :=
    linearIndependent_of_det_ne_zero α_std hdet_std
  let α_canon : Fin 3 → (Fin 3 → K) := fun j s => ∑ t : Fin 3, A⁻¹ s t * α_std j t
  have hα_canon_mat : Matrix.of α_canon = Matrix.of α_std * (A⁻¹)ᵀ := by
    ext j s
    simp [α_canon, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hα_canon_indep : LinearIndependent K α_canon := by
    apply linearIndependent_of_det_ne_zero α_canon
    rw [hα_canon_mat, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hdet_std hAinv_det
  obtain ⟨γ, hγ₀, hγ₁⟩ := exists_perm_sending_distinct_to_zero_one c₀ c₁ hcol_ne
  let σ₀ : Equiv.Perm (Fin 3) := γ.trans (π₀.trans sw0)
  let σ₁ : Equiv.Perm (Fin 3) := γ.trans (π₁.trans sw1)
  let α : Fin 3 → (Fin 3 → K) := α_canon ∘ γ
  have hα_indep : LinearIndependent K α := hα_canon_indep.comp γ γ.injective
  have hmark0 : σ₀ c₀ = v₀ := by
    dsimp [σ₀, sw0]; rw [hγ₀, hπ₀]; exact Equiv.swap_apply_left 0 v₀
  have hmark1 : σ₁ c₁ = v₁ := by
    dsimp [σ₁, sw1]; rw [hγ₁, hπ₁]; exact Equiv.swap_apply_left 0 v₁
  have horth : ∀ j : Fin 3,
      dotProduct (B₀ (σ₀ j)) (α j) = 0 ∧ dotProduct (B₁ (σ₁ j)) (α j) = 0 := by
    intro j
    refine ⟨?_, ?_⟩
    · change dotProduct (a (π₀ (γ j))) (α_canon (γ j)) = 0
      rw [dotProduct_right_mul3 (a (π₀ (γ j))) A⁻¹ (α_std (γ j)), ha_to_std (π₀ (γ j))]
      exact dotProduct_left_cross3 _ _
    · change dotProduct (b (π₁ (γ j))) (α_canon (γ j)) = 0
      rw [dotProduct_right_mul3 (b (π₁ (γ j))) A⁻¹ (α_std (γ j))]
      exact dotProduct_right_cross3 _ _
  have hpair_indep : ∀ j : Fin 3, LinearIndependent K ![B₀ (σ₀ j), B₁ (σ₁ j)] := by
    intro j
    have hstd_pair : LinearIndependent K ![stdBasis3 (π₀ (γ j)), b' (π₁ (γ j))] :=
      linearIndependent_pair_of_cross3_ne_zero (hα_std_indep.ne_zero (γ j))
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc_std : ∑ i : Fin 2, c i • (![stdBasis3 (π₀ (γ j)), b' (π₁ (γ j))] :
        Fin 2 → (Fin 3 → K)) i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← ha_to_std (π₀ (γ j))]
      funext t
      have hlin : ∑ s : Fin 3, (c 0 • a (π₀ (γ j)) + c 1 • b (π₁ (γ j))) s * A⁻¹ s t = 0 := by
        have h0 : c 0 • a (π₀ (γ j)) + c 1 • b (π₁ (γ j)) = 0 := hc
        rw [h0]
        simp
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b', Fin.sum_univ_three]
        at hlin ⊢
      linear_combination hlin
    exact Fintype.linearIndependent_iff.mp hstd_pair c hc_std
  refine ⟨σ₀, σ₁, α, hmark0, hmark1, hpair_indep, hα_indep, horth, ?_⟩
  intro L _ _ w hw
  let B_init : Fin 2 → Fin 3 → (Fin 3 → K) := ![B₀, B₁]
  let σ_init : Fin 2 → Equiv.Perm (Fin 3) := ![σ₀, σ₁]
  have hcol_init : ∀ j : Fin 3, LinearIndependent K (fun i : Fin 2 => B_init i (σ_init i j)) := by
    intro j
    have heq : (fun i : Fin 2 => B_init i (σ_init i j)) = ![B₀ (σ₀ j), B₁ (σ₁ j)] := by
      funext i; fin_cases i <;> rfl
    rw [heq]
    exact hpair_indep j
  have hker_init : ∀ (j : Fin 3) (i : Fin 2), dotProduct (B_init i (σ_init i j)) (α j) = 0 := by
    intro j i
    fin_cases i
    · exact (horth j).1
    · exact (horth j).2
  obtain ⟨τ, hτ⟩ := rota_completion_of_independent_normals_extension
    (K := K) (L := L) (m := 2)
    B_init σ_init hcol_init α hα_indep hker_init w hw
  refine ⟨τ, fun j => ?_⟩
  have htri_eq : (![embedVec K L (B₀ (σ₀ j)), embedVec K L (B₁ (σ₁ j)), w (τ j)] :
      Fin 3 → (Fin 3 → L)) =
      vecSnoc (fun i : Fin 2 => embedVec K L (B_init i (σ_init i j))) (w (τ j)) := by
    funext i
    fin_cases i <;> rfl
  rw [htri_eq]
  exact hτ j

instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Explicit `F_3^3` (`Fin 3 → ZMod 3`) specialization of Ercan's Theorem A:
any `2` bases of `F_3^3` with prescribed marks in distinct columns possess mark-respecting
placements with independent hyperplane normals and complete universally against every `3`rd basis
in `F_3^3`. -/
theorem ercan_theorem_a_f3_prescribed_and_completion
    (B₀ B₁ : Fin 3 → (Fin 3 → ZMod 3))
    (hB₀ : LinearIndependent (ZMod 3) B₀) (hB₁ : LinearIndependent (ZMod 3) B₁)
    (v₀ c₀ v₁ c₁ : Fin 3) (hcol_ne : c₀ ≠ c₁) :
    ∃ (σ₀ σ₁ : Equiv.Perm (Fin 3)) (α : Fin 3 → (Fin 3 → ZMod 3)),
      σ₀ c₀ = v₀ ∧
      σ₁ c₁ = v₁ ∧
      (∀ j : Fin 3, LinearIndependent (ZMod 3) ![B₀ (σ₀ j), B₁ (σ₁ j)]) ∧
      LinearIndependent (ZMod 3) α ∧
      (∀ B₂ : Fin 3 → (Fin 3 → ZMod 3), LinearIndependent (ZMod 3) B₂ →
        ∃ σ₂ : Equiv.Perm (Fin 3), ∀ j : Fin 3,
          LinearIndependent (ZMod 3) ![B₀ (σ₀ j), B₁ (σ₁ j), B₂ (σ₂ j)]) := by
  obtain ⟨σ₀, σ₁, α, hm0, hm1, hpair, hα, _, hext⟩ :=
    ercan_theorem_a_char_three_prescribed B₀ B₁ hB₀ hB₁ v₀ c₀ v₁ c₁ hcol_ne
  refine ⟨σ₀, σ₁, α, hm0, hm1, hpair, hα, ?_⟩
  intro B₂ hB₂
  obtain ⟨τ, hτ⟩ := hext (L := ZMod 3) B₂ hB₂
  refine ⟨τ, fun j => ?_⟩
  have hid_emb : ∀ v : Fin 3 → ZMod 3, embedVec (ZMod 3) (ZMod 3) v = v := by
    intro v; funext t; simp [embedVec]
  simpa [hid_emb] using hτ j

/-- Explicit `F_3^3 -> L^3` field-extension specialization of Ercan's Theorem A (covering
`F_3^3 -> F_9^3` and every extension `[Field L] [Algebra (ZMod 3) L]`): a single mark-respecting
placement of `2` bases over `ZMod 3` completes every third basis `w` over `L`. -/
theorem ercan_theorem_a_f3_field_extension {L : Type*} [Field L] [Algebra (ZMod 3) L]
    (B₀ B₁ : Fin 3 → (Fin 3 → ZMod 3))
    (hB₀ : LinearIndependent (ZMod 3) B₀) (hB₁ : LinearIndependent (ZMod 3) B₁)
    (v₀ c₀ v₁ c₁ : Fin 3) (hcol_ne : c₀ ≠ c₁) :
    ∃ (σ₀ σ₁ : Equiv.Perm (Fin 3)),
      σ₀ c₀ = v₀ ∧
      σ₁ c₁ = v₁ ∧
      ∀ (w : Fin 3 → (Fin 3 → L)),
        LinearIndependent L w →
        ∃ τ : Equiv.Perm (Fin 3), ∀ j : Fin 3,
          LinearIndependent L
            ![embedVec (ZMod 3) L (B₀ (σ₀ j)),
              embedVec (ZMod 3) L (B₁ (σ₁ j)),
              w (τ j)] := by
  obtain ⟨σ₀, σ₁, _, hm0, hm1, _, _, _, hext⟩ :=
    ercan_theorem_a_char_three_prescribed B₀ B₁ hB₀ hB₁ v₀ c₀ v₁ c₁ hcol_ne
  exact ⟨σ₀, σ₁, hm0, hm1, fun w hw => hext (L := L) w hw⟩

/-- Coordinate `Fin 3 → K` Rota's basis conjecture over every field `K` of characteristic `3`. -/
theorem rota_basis_conjecture_char_three_coord {K : Type*} [Field K] [CharP K 3]
    (B : Fin 3 → Fin 3 → (Fin 3 → K)) (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin 3), ∀ j, LinearIndependent K fun i => B i (σ i j) := by
  obtain ⟨σ₀, σ₁, _, _, _, _, _, _, hext⟩ :=
    ercan_theorem_a_char_three_prescribed (B 0) (B 1) (hB 0) (hB 1)
      0 0 0 1 (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨σ₂, hσ₂⟩ := hext (L := K) (B 2) (hB 2)
  refine ⟨![σ₀, σ₁, σ₂], fun j => ?_⟩
  have hid_emb : ∀ v : Fin 3 → K, embedVec K K v = v := by
    intro v; funext t; simp [embedVec]
  have hcol_eq : (fun i : Fin 3 => B i ((![σ₀, σ₁, σ₂] : Fin 3 → Equiv.Perm (Fin 3)) i j)) =
      ![embedVec K K (B 0 (σ₀ j)), embedVec K K (B 1 (σ₁ j)), B 2 (σ₂ j)] := by
    funext i
    fin_cases i <;> simp [hid_emb]
  rw [hcol_eq]
  exact hσ₂ j

/-- **Upstream `FormalConjectures` `rota_basis_conjecture.variants.prime_char_p` Proved for `p = 3`**:
Holds unconditionally over **every** field `K` of characteristic `3` (`[Field K] [CharP K 3]`)
and **every** `3`-dimensional `K`-vector space `V` (`Module.finrank K V = 3`). -/
theorem rota_basis_conjecture_prime_char_three {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {p : ℕ} (hp : p = 3) [CharP K p]
    (hV : Module.finrank K V = p) (B : Fin p → Fin p → V)
    (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin p → Equiv.Perm (Fin p),
      ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  subst hp
  exact rota_vector_space_of_coord (by decide : 0 < 3) hV
    (fun B' hB' => rota_basis_conjecture_char_three_coord B' hB') B hB

/-- Unified proven theorem covering `p ∈ {2, 3}` in the exact upstream
`FormalConjectures/Wikipedia/RotaBasisConjecture.lean` `prime_char_p` signature. -/
theorem rota_basis_conjecture_prime_char_two_or_three {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {p : ℕ} (hp : p = 2 ∨ p = 3) [CharP K p]
    (hV : Module.finrank K V = p) (B : Fin p → Fin p → V)
    (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin p → Equiv.Perm (Fin p),
      ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  rcases hp with hp2 | hp3
  · exact rota_basis_conjecture_prime_char_two hp2 hV B hB
  · exact rota_basis_conjecture_prime_char_three hp3 hV B hB

/-- **Sharpness Witness (`dim = 3 ≠ char = 7`)**:
Explicit pair of bases `f7WitnessA, f7WitnessB` of `Fin 3 → ZMod 7` confirming Ercan's sharpness
remark (*"The dimension and the characteristic must both equal p here"*): both matrices are
nonsingular over `ZMod 7`, yet **all four** placements respecting `σ₀ 0 = 0` and `σ₁ 1 = 0`
yield singular (`det = 0`) hyperplane-normal matrices. -/
def f7WitnessA : Fin 3 → (Fin 3 → ZMod 7) := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
def f7WitnessB : Fin 3 → (Fin 3 → ZMod 7) := ![![1, 4, 1], ![2, 2, 1], ![4, 1, 1]]

theorem ercan_theorem_a_fails_in_f7_dim3 :
    LinearIndependent (ZMod 7) f7WitnessA ∧
    LinearIndependent (ZMod 7) f7WitnessB ∧
    (normalMatrix3 f7WitnessA f7WitnessB permRow0A permRow1A).det = 0 ∧
    (normalMatrix3 f7WitnessA f7WitnessB permRow0A permRow1B).det = 0 ∧
    (normalMatrix3 f7WitnessA f7WitnessB permRow0B permRow1A).det = 0 ∧
    (normalMatrix3 f7WitnessA f7WitnessB permRow0B permRow1B).det = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply linearIndependent_of_det_ne_zero; decide
  · apply linearIndependent_of_det_ne_zero; decide
  · decide
  · decide
  · decide
  · decide

/-! ## Section 4: Signed 1-Factorizations of `K_{2r}` Modulo `p` & Bipartite `(ℓ, r) = (2, 3)` GCD Law -/

/-- Inversion parity sign `(-1)^(inversions)` of a word `List ℕ`. -/
def wordSign : List ℕ → ℤ
  | [] => 1
  | x :: xs =>
    let flips := (xs.filter (fun y => y < x)).length
    (if flips % 2 == 0 then (1 : ℤ) else -1) * wordSign xs

/-- Enumerate all canonical 1-factors (perfect matchings) on a sorted even-length vertex list. -/
def allOneFactorsAux : ℕ → List ℕ → List (List (ℕ × ℕ))
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, u :: rest =>
    (List.range rest.length).flatMap fun idx =>
      match rest[idx]? with
      | none => []
      | some v =>
        let rem := rest.take idx ++ rest.drop (idx + 1)
        (allOneFactorsAux k rem).map (fun m => (u, v) :: m)

def allOneFactors (r : ℕ) : List (List (ℕ × ℕ)) :=
  allOneFactorsAux r (List.range (2 * r))

def edgeBitK2r (twoR u v : ℕ) : ℕ :=
  1 <<< (u * twoR + v)

def matchingMaskK2r (twoR : ℕ) (m : List (ℕ × ℕ)) : ℕ :=
  m.foldl (fun acc p => acc ||| edgeBitK2r twoR p.1 p.2) 0

def fullEdgeMaskK2r (twoR : ℕ) : ℕ :=
  (List.range twoR).foldl (fun acc u =>
    ((List.range twoR).filter (fun v => u < v)).foldl
      (fun acc2 v => acc2 ||| edgeBitK2r twoR u v) acc) 0

def oneFactorWord (m : List (ℕ × ℕ)) : List ℕ :=
  m.flatMap (fun p => [p.1, p.2])

def k2rSignedOneFacSearch (twoR : ℕ) (candidates : List (ℕ × ℕ × ℤ)) :
    ℕ → ℕ → ℤ → (ℕ × ℤ)
  | 0, used, sgn =>
    if used == fullEdgeMaskK2r twoR then (1, sgn) else (0, 0)
  | step + 1, used, sgn =>
    let targetV := twoR - 1 - step
    (candidates.filter (fun item => item.1 == targetV && ((used &&& item.2.1) == 0))).foldl
      (fun acc item =>
        let sub := k2rSignedOneFacSearch twoR candidates step (used ||| item.2.1) (sgn * item.2.2)
        (acc.1 + sub.1, acc.2 + sub.2))
      (0, 0)

def k2rSignedOneFactorizations (r : ℕ) : ℕ × ℤ :=
  let twoR := 2 * r
  let cands := (allOneFactors r).map fun m =>
    let v0 := match m.head? with | some p => p.2 | none => 0
    (v0, matchingMaskK2r twoR m, wordSign (oneFactorWord m))
  k2rSignedOneFacSearch twoR cands (twoR - 1) 0 1

/-- Exact `K_4` (`2r = 4`, degree `p = 3`) signed 1-factorization identity:
`1` unordered 1-factorization with signed sum `-1`, which equals `2 ≠ 0` in `ZMod 3`. -/
theorem k4_signed_one_factorization_mod_three :
    k2rSignedOneFactorizations 2 = (1, -1) ∧
    (((k2rSignedOneFactorizations 2).2 : ℤ) : ZMod 3) ≠ 0 := by
  refine ⟨by decide, by decide⟩

/-- Exact `K_6` (`2r = 6`, degree `p = 5`) signed 1-factorization identity:
`6` unordered 1-factorizations, all of sign `+1` (`signed_sum = 6`), satisfying
`(6 : ZMod 5) = 1 ≠ 0` and `Int.gcd (-1) 6 = 1`. -/
theorem k6_signed_one_factorization_mod_five_and_gcd :
    k2rSignedOneFactorizations 3 = (6, 6) ∧
    (((k2rSignedOneFactorizations 3).2 : ℤ) : ZMod 5) = 1 ∧
    (((k2rSignedOneFactorizations 3).2 : ℤ) : ZMod 5) ≠ 0 ∧
    Int.gcd (k2rSignedOneFactorizations 2).2 (k2rSignedOneFactorizations 3).2 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Algebraic transposition-parity law explaining `S_{2r}` sign invariance on `K_{2r}`
1-factorizations: `(-1)^(2r - 2) = 1` for every `r ≥ 1`. -/
theorem k2r_transposition_sign_factor_eq_one (r : ℕ) (hr : 1 ≤ r) :
    (-1 : ℤ) ^ (2 * r - 2) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := Nat.exists_eq_add_of_le' hr
  have hexp : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [hexp, pow_mul]
  norm_num

def bipMatchingsAux (m : ℕ) (adj : ℕ → ℕ → Bool) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, usedCols =>
    let row := m - 1 - k
    ((List.range m).filter (fun c => adj row c && (((usedCols >>> c) &&& 1) == 0))).flatMap
      fun c => (bipMatchingsAux m adj k (usedCols ||| (1 <<< c))).map (fun rest => c :: rest)

def bipFullEdgeMask (m : ℕ) (adj : ℕ → ℕ → Bool) : ℕ :=
  (List.range m).foldl (fun acc r =>
    ((List.range m).filter (fun c => adj r c)).foldl
      (fun acc2 c => acc2 ||| (1 <<< (r * m + c))) acc) 0

def bipMatchingMask (m : ℕ) (perm : List ℕ) : ℕ :=
  (List.range perm.length).foldl (fun acc r =>
    match perm[r]? with
    | some c => acc ||| (1 <<< (r * m + c))
    | none => acc) 0

def bipSignedSearch (fullMask : ℕ) (cands : List (ℕ × ℕ × ℤ)) :
    List ℕ → ℕ → ℤ → (ℕ × ℤ)
  | [], used, sgn => if used == fullMask then (1, sgn) else (0, 0)
  | col0 :: restCols, used, sgn =>
    (cands.filter (fun item => item.1 == col0 && ((used &&& item.2.1) == 0))).foldl
      (fun acc item =>
        let sub := bipSignedSearch fullMask cands restCols (used ||| item.2.1) (sgn * item.2.2)
        (acc.1 + sub.1, acc.2 + sub.2))
      (0, 0)

def bipSignedOneFactorizations (m : ℕ) (adj : ℕ → ℕ → Bool) : ℕ × ℤ :=
  let ms := bipMatchingsAux m adj m 0
  let cands := ms.map fun p =>
    let c0 := match p.head? with | some c => c | none => 0
    (c0, bipMatchingMask m p, wordSign p)
  let row0Cols := (List.range m).filter (fun c => adj 0 c)
  bipSignedSearch (bipFullEdgeMask m adj) cands row0Cols 0 1

def circulantBip (m : ℕ) (shifts : List ℕ) (r c : ℕ) : Bool :=
  shifts.any (fun s => (r + s) % m == c)

/-- **Ercan's Exceptional `(ℓ, r) = (2, 3)` Bipartite Signed 1-Factorization `4`-Divisibility Law**:
For `r = 2` even cycles (`C_4`, `C_6`), unordered signed 1-factorization sums are `-1, +1`
(`gcd = 1`), whereas for cubic (`r = 3`) bipartite graphs `K_{3,3}` (`sum = 0`), `Q_3`
(`Circ_4(0,1,2)`, `sum = -4`), and `Circ_5(0,1,2)` (`m = 5 > (3 - 1)^2`, `sum = -4`),
`4 = 2^2` divides every unordered signed sum and the family GCD equals `4`. -/
theorem ercan_bipartite_signed_one_factorization_gcd_law :
    bipSignedOneFactorizations 2 (circulantBip 2 [0, 1]) = (1, -1) ∧
    bipSignedOneFactorizations 3 (circulantBip 3 [0, 1]) = (1, 1) ∧
    Int.gcd (bipSignedOneFactorizations 2 (circulantBip 2 [0, 1])).2
            (bipSignedOneFactorizations 3 (circulantBip 3 [0, 1])).2 = 1 ∧
    bipSignedOneFactorizations 3 (circulantBip 3 [0, 1, 2]) = (2, 0) ∧
    bipSignedOneFactorizations 4 (circulantBip 4 [0, 1, 2]) = (4, -4) ∧
    bipSignedOneFactorizations 5 (circulantBip 5 [0, 1, 2]) = (6, -4) ∧
    (4 : ℤ) ∣ (bipSignedOneFactorizations 3 (circulantBip 3 [0, 1, 2])).2 ∧
    (4 : ℤ) ∣ (bipSignedOneFactorizations 4 (circulantBip 4 [0, 1, 2])).2 ∧
    (4 : ℤ) ∣ (bipSignedOneFactorizations 5 (circulantBip 5 [0, 1, 2])).2 ∧
    Int.gcd (bipSignedOneFactorizations 4 (circulantBip 4 [0, 1, 2])).2
            (bipSignedOneFactorizations 5 (circulantBip 5 [0, 1, 2])).2 = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩

#print axioms det_ne_zero_of_linearIndependent
#print axioms hyperplane_normal_completion
#print axioms rota_completion_of_independent_normals
#print axioms rota_completion_of_independent_normals_extension
#print axioms finite_of_finrank_eq_prime
#print axioms ercan_theorem_a_char_two_prescribed
#print axioms rota_basis_conjecture_dim_two
#print axioms rota_basis_conjecture_prime_char_two
#print axioms ercan_std_char_three_four_placement_identity
#print axioms ercan_theorem_a_char_three_prescribed
#print axioms ercan_theorem_a_f3_prescribed_and_completion
#print axioms ercan_theorem_a_f3_field_extension
#print axioms rota_basis_conjecture_prime_char_three
#print axioms rota_basis_conjecture_prime_char_two_or_three
#print axioms ercan_theorem_a_fails_in_f7_dim3
#print axioms k4_signed_one_factorization_mod_three
#print axioms k6_signed_one_factorization_mod_five_and_gcd
#print axioms k2r_transposition_sign_factor_eq_one
#print axioms ercan_bipartite_signed_one_factorization_gcd_law

end RotaBasisCharPCOI0
