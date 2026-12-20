-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice

set_option autoImplicit false

/-!
# pnv-092: Statement-Faithfulness Closure (Lattice Join & Set Union of Two Subspaces Iff Containment)

Natural-language statement:
  Prove that the union of two subspaces of `V` is a subspace of `V` if and only if
  one of the subspaces is contained in the other.

Root causes fixed:
  1. One-way implication `→` replaced by biconditional `↔`.
  2. Mutual containment `(W₁ ≤ W₂) ∧ (W₂ ≤ W₁)` replaced by one-sided containment `W₁ ≤ W₂ ∨ W₂ ≤ W₁`.
  3. Lattice join (`W₁ ⊔ W₂`) and set-theoretic union (`(W₁ : Set V) ∪ (W₂ : Set V)`) alignment:
     In Mathlib, `Submodule K V` carries lattice join `⊔` (`Sup.sup`, the smallest subspace
     containing both `W₁` and `W₂`) rather than raw `∪`. Below we prove both the lattice-join
     biconditional forms (`pnv_092_join_eq_or_iff` and `pnv_092_join_carrier_iff`) and the
     set-union subspace characterization (`pnv_092_faithful`), plus their direct equivalence
     (`pnv_092_union_subspace_iff_join_eq_or`) and the refutation of keeping `∧`.
  4. Hardcoded `Module ℤ V` generalized to vector spaces `[Field K] [AddCommGroup V] [Module K V]`
     (and arbitrary modules `[Ring R] [AddCommGroup M] [Module R M]`).

Toolchain / Mathlib pin:
  `leanprover/lean4:v4.37.0-rc1`, Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`.
  Zero `decide` tactics used; all proofs are purely structural.
-/

namespace LeanSadakatPnv092

/-- General module form over any ring `R`: set union of two submodules is a submodule iff one contains the other. -/
theorem pnv_092_ring_generalization {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (W₁ W₂ : Submodule R M) :
    (∃ W : Submodule R M, (W : Set M) = (W₁ : Set M) ∪ (W₂ : Set M)) ↔
      (W₁ ≤ W₂ ∨ W₂ ≤ W₁) := by
  constructor
  · rintro ⟨W, hW⟩
    by_contra h
    push Not at h
    obtain ⟨h12, h21⟩ := h
    obtain ⟨x, hx1, hx2⟩ := not_le_iff_exists_mem_notMem.mp h12
    obtain ⟨y, hy2, hy1⟩ := not_le_iff_exists_mem_notMem.mp h21
    have hxW : x ∈ W := by
      change x ∈ (W : Set M)
      rw [hW]
      exact Or.inl hx1
    have hyW : y ∈ W := by
      change y ∈ (W : Set M)
      rw [hW]
      exact Or.inr hy2
    have hxy : x + y ∈ (W₁ : Set M) ∪ (W₂ : Set M) := by
      rw [← hW]
      exact W.add_mem hxW hyW
    rcases hxy with hxy1 | hxy2
    · exact hy1 (by simpa [add_sub_cancel_left] using W₁.sub_mem hxy1 hx1)
    · exact hx2 (by simpa [add_sub_cancel_right] using W₂.sub_mem hxy2 hy2)
  · rintro (h12 | h21)
    · refine ⟨W₂, ?_⟩
      exact (Set.union_eq_right.mpr (SetLike.coe_subset_coe.mpr h12)).symm
    · refine ⟨W₁, ?_⟩
      exact (Set.union_eq_left.mpr (SetLike.coe_subset_coe.mpr h21)).symm

/-- Primary faithful vector-space statement for `pnv-092`. -/
theorem pnv_092_faithful {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W₁ W₂ : Submodule K V) :
    (∃ W : Submodule K V, (W : Set V) = (W₁ : Set V) ∪ (W₂ : Set V)) ↔
      (W₁ ≤ W₂ ∨ W₂ ≤ W₁) :=
  pnv_092_ring_generalization W₁ W₂

/-- Lattice-join (`⊔`) absorption biconditional `(W₁ ⊔ W₂ = W₁ ∨ W₁ ⊔ W₂ = W₂) ↔ (W₁ ≤ W₂ ∨ W₂ ≤ W₁)`. -/
theorem pnv_092_join_eq_or_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W₁ W₂ : Submodule K V) :
    (W₁ ⊔ W₂ = W₁ ∨ W₁ ⊔ W₂ = W₂) ↔ (W₁ ≤ W₂ ∨ W₂ ≤ W₁) := by
  rw [sup_eq_left, sup_eq_right, or_comm]

/-- Join-carrier equivalence: the carrier of the submodule join `W₁ ⊔ W₂` equals `(W₁ : Set V) ∪ (W₂ : Set V)`
    if and only if one subspace is contained in the other. -/
theorem pnv_092_join_carrier_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W₁ W₂ : Submodule K V) :
    (((W₁ ⊔ W₂ : Submodule K V) : Set V) = (W₁ : Set V) ∪ (W₂ : Set V)) ↔
      (W₁ ≤ W₂ ∨ W₂ ≤ W₁) := by
  constructor
  · intro hsup
    exact (pnv_092_faithful W₁ W₂).mp ⟨W₁ ⊔ W₂, hsup⟩
  · rintro (h12 | h21)
    · rw [sup_eq_right.mpr h12]
      exact (Set.union_eq_right.mpr (SetLike.coe_subset_coe.mpr h12)).symm
    · rw [sup_eq_left.mpr h21]
      exact (Set.union_eq_left.mpr (SetLike.coe_subset_coe.mpr h21)).symm

/-- Direct equivalence bridging the set-union subspace property and the lattice-join (`⊔`) absorption property. -/
theorem pnv_092_union_subspace_iff_join_eq_or {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W₁ W₂ : Submodule K V) :
    (∃ W : Submodule K V, (W : Set V) = (W₁ : Set V) ∪ (W₂ : Set V)) ↔
      (W₁ ⊔ W₂ = W₁ ∨ W₁ ⊔ W₂ = W₂) :=
  (pnv_092_faithful W₁ W₂).trans (pnv_092_join_eq_or_iff W₁ W₂).symm

/-- Counterexample to keeping mutual containment `(W₁ ≤ W₂ ∧ W₂ ≤ W₁)` under `↔`: when `V` is
    nontrivial, `(⊥ : Submodule K V)` and `(⊤ : Submodule K V)` satisfy `⊥ ⊔ ⊤ = ⊤`, yet mutual
    containment `(⊥ ≤ ⊤ ∧ ⊤ ≤ ⊥)` is false. -/
theorem pnv_092_unfaithful_mutual_containment_refuted
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V] :
    ((⊥ : Submodule K V) ⊔ ⊤ = ⊥ ∨ (⊥ : Submodule K V) ⊔ ⊤ = ⊤) ∧
      ¬ ((⊥ : Submodule K V) ≤ ⊤ ∧ (⊤ : Submodule K V) ≤ ⊥) := by
  refine ⟨Or.inr (bot_sup_eq ⊤), ?_⟩
  rintro ⟨_, htop⟩
  exact bot_ne_top (le_bot_iff.mp htop).symm

#print axioms pnv_092_faithful
#print axioms pnv_092_join_carrier_iff
#print axioms pnv_092_join_eq_or_iff
#print axioms pnv_092_union_subspace_iff_join_eq_or
#print axioms pnv_092_unfaithful_mutual_containment_refuted

end LeanSadakatPnv092
