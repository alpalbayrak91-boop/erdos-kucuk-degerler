import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-!
# Erdős Problem 105 (`erdos_105.variants.hickerson`)

Standalone Lean 4 + Mathlib proof of `Erdos105.erdos_105.variants.hickerson` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/105.lean`).

Constructs an explicit 6-point non-collinear set `A` and disjoint 4-point set `B` (`|A| = |B| + 2`)
with integer coordinates obtained by projectively mapping the triangle vertices + side midpoints
(`A`) together with the centroid and three parallel-direction intersections (`B`), and proves that
every line through two distinct points of `A` contains a point of `B`.
Does NOT prove `erdos_105.variants.beck_szemeredi_trotter`.
Zero `sorry`, zero `admit`, zero `decide`, zero `native_decide`.
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open EuclideanGeometry
open scoped Affine

namespace Erdos105

private noncomputable def pt (x y : ℝ) : ℝ² :=
  WithLp.toLp 2 ![x, y]

private lemma pt_ne {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂ ∨ y₁ ≠ y₂) : pt x₁ y₁ ≠ pt x₂ y₂ := by
  intro heq
  have h0 : (pt x₁ y₁) 0 = (pt x₂ y₂) 0 := congrArg (fun p : ℝ² => p 0) heq
  have h1 : (pt x₁ y₁) 1 = (pt x₂ y₂) 1 := congrArg (fun p : ℝ² => p 1) heq
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rcases h with hx | hy
  · exact hx h0
  · exact hy h1

private lemma mem_line_of_lineMap {p q b : ℝ²} (t : ℝ)
    (h0 : b 0 = (1 - t) * p 0 + t * q 0)
    (h1 : b 1 = (1 - t) * p 1 + t * q 1) :
    b ∈ line[ℝ, p, q] := by
  have hlm : AffineMap.lineMap p q t = b := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · simp only [Fin.mk_one, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  rw [← hlm]
  exact AffineMap.lineMap_mem_affineSpan_pair t p q

private lemma mem_line_pt {x₁ y₁ x₂ y₂ xb yb : ℝ} (t : ℝ)
    (h0 : xb = (1 - t) * x₁ + t * x₂)
    (h1 : yb = (1 - t) * y₁ + t * y₂) :
    pt xb yb ∈ line[ℝ, pt x₁ y₁, pt x₂ y₂] := by
  refine mem_line_of_lineMap t ?_ ?_
  · simp only [pt, Matrix.cons_val_zero]; exact h0
  · simp only [pt, Matrix.cons_val_one]; exact h1

/--
A construction of Hickerson shows that this fails with `n - 2`.
-/
theorem erdos_105.variants.hickerson : ¬ ∀ A B : Finset ℝ², Disjoint A B →
    A.card = B.card + 2 → ¬ Collinear ℝ (A : Set ℝ²) →
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  intro hAll
  let P1 : ℝ² := pt 0 0
  let P2 : ℝ² := pt (-24) 0
  let P3 : ℝ² := pt 0 40
  let M1 : ℝ² := pt (-60) (-60)
  let M2 : ℝ² := pt 0 30
  let M3 : ℝ² := pt (-30) 0
  let G  : ℝ² := pt (-120) (-120)
  let Q3 : ℝ² := pt (-20) 0
  let Q2 : ℝ² := pt 0 60
  let Q1 : ℝ² := pt (-15) 15
  let A : Finset ℝ² := {P1, P2, P3, M1, M2, M3}
  let B : Finset ℝ² := {G, Q3, Q2, Q1}
  have hDisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hxA hxB
    rcases hxA with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hxB with h | h | h | h <;>
      exact pt_ne (by norm_num) h
  have hCardA : A.card = 6 := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      repeat (refine ⟨pt_ne (by norm_num), ?_⟩)
      exact pt_ne (by norm_num)
  have hCardB : B.card = 4 := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      repeat (refine ⟨pt_ne (by norm_num), ?_⟩)
      exact pt_ne (by norm_num)
  have hCard : A.card = B.card + 2 := by omega
  have hNotCol : ¬ Collinear ℝ (A : Set ℝ²) := by
    intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    rcases hcol with ⟨p₀, v, hv⟩
    obtain ⟨t₁, ht₁⟩ := hv P1 (by simp [A])
    obtain ⟨t₂, ht₂⟩ := hv P2 (by simp [A])
    obtain ⟨t₃, ht₃⟩ := hv P3 (by simp [A])
    have h10 : (P1 0 : ℝ) = t₁ * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 0) ht₁
    have h11 : (P1 1 : ℝ) = t₁ * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 1) ht₁
    have h20 : (P2 0 : ℝ) = t₂ * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 0) ht₂
    have h21 : (P2 1 : ℝ) = t₂ * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 1) ht₂
    have h30 : (P3 0 : ℝ) = t₃ * v 0 + p₀ 0 := by simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 0) ht₃
    have h31 : (P3 1 : ℝ) = t₃ * v 1 + p₀ 1 := by simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 1) ht₃
    simp only [P1, P2, P3, pt, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11 h20 h21 h30 h31
    have hx : (t₂ - t₁) * v 0 = -24 := by linarith
    have hy : (t₂ - t₁) * v 1 = 0 := by linarith
    have hx' : (t₃ - t₁) * v 0 = 0 := by linarith
    have hy' : (t₃ - t₁) * v 1 = 40 := by linarith
    nlinarith
  obtain ⟨p, hpA, q, hqA, hpq, hmiss⟩ := hAll A B hDisj hCard hNotCol
  have hit : ∀ {p q : ℝ²}, p ∈ A → q ∈ A → p ≠ q → ∃ b ∈ B, b ∈ line[ℝ, p, q] := by
    intro p q hp hq hne
    -- Helper for symmetric line membership
    have sym : ∀ {u v b : ℝ²}, b ∈ line[ℝ, u, v] → b ∈ line[ℝ, v, u] := by
      intro u v b hb
      rwa [Set.pair_comm]
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨Q3, by simp [B], mem_line_pt (5 / 6) (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], mem_line_pt (3 / 2) (by norm_num) (by norm_num)⟩
    · exact ⟨G,  by simp [B], mem_line_pt 2 (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], mem_line_pt 2 (by norm_num) (by norm_num)⟩
    · exact ⟨Q3, by simp [B], mem_line_pt (2 / 3) (by norm_num) (by norm_num)⟩
    · exact ⟨Q3, by simp [B], sym (mem_line_pt (5 / 6) (by norm_num) (by norm_num))⟩
    · exact (hne rfl).elim
    · exact ⟨Q1, by simp [B], mem_line_pt (3 / 8) (by norm_num) (by norm_num)⟩
    · exact ⟨Q1, by simp [B], mem_line_pt (-1 / 4) (by norm_num) (by norm_num)⟩
    · exact ⟨G,  by simp [B], mem_line_pt (-4) (by norm_num) (by norm_num)⟩
    · exact ⟨Q3, by simp [B], mem_line_pt (-2 / 3) (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], sym (mem_line_pt (3 / 2) (by norm_num) (by norm_num))⟩
    · exact ⟨Q1, by simp [B], sym (mem_line_pt (3 / 8) (by norm_num) (by norm_num))⟩
    · exact (hne rfl).elim
    · exact ⟨Q1, by simp [B], mem_line_pt (1 / 4) (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], mem_line_pt (-2) (by norm_num) (by norm_num)⟩
    · exact ⟨G,  by simp [B], mem_line_pt 4 (by norm_num) (by norm_num)⟩
    · exact ⟨G,  by simp [B], sym (mem_line_pt 2 (by norm_num) (by norm_num))⟩
    · exact ⟨Q1, by simp [B], sym (mem_line_pt (-1 / 4) (by norm_num) (by norm_num))⟩
    · exact ⟨Q1, by simp [B], sym (mem_line_pt (1 / 4) (by norm_num) (by norm_num))⟩
    · exact (hne rfl).elim
    · exact ⟨Q3, by simp [B], mem_line_pt (2 / 3) (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], mem_line_pt 2 (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], sym (mem_line_pt 2 (by norm_num) (by norm_num))⟩
    · exact ⟨G,  by simp [B], sym (mem_line_pt (-4) (by norm_num) (by norm_num))⟩
    · exact ⟨Q2, by simp [B], sym (mem_line_pt (-2) (by norm_num) (by norm_num))⟩
    · exact ⟨Q3, by simp [B], sym (mem_line_pt (2 / 3) (by norm_num) (by norm_num))⟩
    · exact (hne rfl).elim
    · exact ⟨Q1, by simp [B], mem_line_pt (1 / 2) (by norm_num) (by norm_num)⟩
    · exact ⟨Q3, by simp [B], sym (mem_line_pt (2 / 3) (by norm_num) (by norm_num))⟩
    · exact ⟨Q3, by simp [B], sym (mem_line_pt (-2 / 3) (by norm_num) (by norm_num))⟩
    · exact ⟨G,  by simp [B], sym (mem_line_pt 4 (by norm_num) (by norm_num))⟩
    · exact ⟨Q2, by simp [B], sym (mem_line_pt 2 (by norm_num) (by norm_num))⟩
    · exact ⟨Q1, by simp [B], sym (mem_line_pt (1 / 2) (by norm_num) (by norm_num))⟩
    · exact (hne rfl).elim
  obtain ⟨b, hbB, hbL⟩ := hit hpA hqA hpq
  exact hmiss b hbB hbL

end Erdos105
