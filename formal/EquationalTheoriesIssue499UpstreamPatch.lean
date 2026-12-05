/-!
# Upstream-Compatible Choice-Free Completeness & evalHom Patch for `teorth/equational_theories#499`

Target upstream file:
  https://github.com/teorth/equational_theories/blob/main/equational_theories/Completeness.lean
  (blob SHA: 06908b723c0b2ec23033aeed051296dacaf752ba)
Target upstream issue:
  https://github.com/teorth/equational_theories/issues/499

## What this file proves (and what it does NOT prove)
PROVES (Pure-Init Lean 4.36.0, no `import Mathlib`, no `sorry`, no `decide`, ZERO `Classical.choice`):
1. `liftOnList_of_decidableEq`: For ANY `[DecidableEq α]`, ANY `β : Type v`, ANY `Γ : Ctx α`,
   ANY `φ : α → FreeMagmaWithLaws β Γ`, ANY witness `t₀ : FreeMagma β`, and ANY finite list `L : List α`,
   there exists a syntactic substitution `σ : α → FreeMagma β` agreeing with `φ` on `L`.
   Uses only `Quotient.exists_rep` (`Quot.ind`), ZERO `Classical.choice`.
2. `FreeMagmaWithLaws.isModel_of_decidableEq`: Generalizes `isModel_Nat` from `Nat` to ANY
   `[DecidableEq α]` and ANY `β : Type v` (even uncountable `β`), with ZERO `Classical.choice`.
3. `Completeness'_of_decidableEq` and `Completeness_of_decidableEq`: Birkhoff completeness for ANY
   `[DecidableEq α]` with ZERO `Classical.choice` (only `[propext, Quot.sound]`).
4. `FreeMagmaWithLaws.evalHom_map_op_choiceFree`: Replaces the `-- hmpf choice again.` proof in
   upstream `Completeness.lean` (`FreeMagmaWithLaws.evalHom.map_op'`) using `Quotient.inductionOn₂`,
   using ZERO `Classical.choice` (only `[Quot.sound]` / `[]`).
5. `Quot_liftEq_choiceFree`: Replaces `Quot.liftEq` in upstream `Completeness.lean` using
   `Quotient.inductionOn` with ZERO `Classical.choice` (only `[Quot.sound]`).

DOES NOT PROVE:
- Does NOT remove `Classical.choice` from `PhiAsSubst_aux` for arbitrary `α` without `[DecidableEq α]`,
  because `BLG-88CAE573` (`EquationalTheoriesIssue499ExactAxiomBoundary.lean`) already proved that
  removing `[DecidableEq α]` from even 2-point lifting constructively implies full `LEM`.
- Does NOT import `equational_theories.*` directly (standalone Pure-Init verification mirror of the
  exact upstream definitions in `Completeness.lean`).
-/

universe u v w

namespace ETP499UpstreamPatch

class Magma (α : Type u) where
  op : α → α → α

infixl:65 " ◇ " => Magma.op

inductive FreeMagma (α : Type u) : Type u
  | Leaf : α → FreeMagma α
  | Fork : FreeMagma α → FreeMagma α → FreeMagma α

infixl:65 " ⋆ " => FreeMagma.Fork
notation "Lf" => FreeMagma.Leaf

instance (α : Type u) : Magma (FreeMagma α) where
  op := FreeMagma.Fork

def evalInMagma {α : Type u} {G : Type v} [Magma G] (f : α → G) : FreeMagma α → G
  | FreeMagma.Leaf a => f a
  | FreeMagma.Fork l r => evalInMagma f l ◇ evalInMagma f r

notation:63 t:63 " ⬝ " σ:64 => evalInMagma σ t

theorem evalInMagma_leaf {α : Type u} (m : FreeMagma α) : m ⬝ Lf = m := by
  induction m with
  | Leaf a => rfl
  | Fork l r ihl ihr =>
    change (l ⬝ Lf) ⋆ (r ⬝ Lf) = l ⋆ r
    rw [ihl, ihr]

def FreeMagma.first {α : Type u} : FreeMagma α → α
  | FreeMagma.Leaf a => a
  | FreeMagma.Fork l _ => l.first

def FreeMagma.toList {α : Type u} : FreeMagma α → List α
  | FreeMagma.Leaf a => [a]
  | FreeMagma.Fork l r => l.toList ++ r.toList

theorem evalInMagma_congr_on_list {α : Type u} {G : Type v} [Magma G]
    (t : FreeMagma α) (f g : α → G) (h : ∀ x, x ∈ t.toList → f x = g x) :
    t ⬝ f = t ⬝ g := by
  induction t with
  | Leaf a => exact h a (List.mem_singleton_self a)
  | Fork l r ihl ihr =>
    change (l ⬝ f) ◇ (r ⬝ f) = (l ⬝ g) ◇ (r ⬝ g)
    rw [ihl (fun x hx => h x (List.mem_append_left _ hx)),
        ihr (fun x hx => h x (List.mem_append_right _ hx))]

structure MagmaLaw (α : Type u) where
  lhs : FreeMagma α
  rhs : FreeMagma α

infix:60 " ≃ " => MagmaLaw.mk

def MagmaLaw.toList {α : Type u} (E : MagmaLaw α) : List α :=
  E.lhs.toList ++ E.rhs.toList

abbrev Ctx (α : Type u) := MagmaLaw α → Prop

inductive derive {α : Type u} (Γ : Ctx α) : MagmaLaw α → Type u where
  | Ax {E} (h : Γ E) : derive Γ E
  | Ref {t} : derive Γ (t ≃ t)
  | Sym {t u} : derive Γ (t ≃ u) → derive Γ (u ≃ t)
  | Trans {t u v} : derive Γ (t ≃ u) → derive Γ (u ≃ v) → derive Γ (t ≃ v)
  | Subst {t u} (σ : α → FreeMagma α) : derive Γ (t ≃ u) → derive Γ (t ⬝ σ ≃ u ⬝ σ)
  | Cong {t₁ t₂ u₁ u₂} : derive Γ (t₁ ≃ t₂) → derive Γ (u₁ ≃ u₂) → derive Γ (t₁ ⋆ u₁ ≃ t₂ ⋆ u₂)

inductive derive' {α : Type u} {β : Type v} (Γ : Ctx α) : MagmaLaw β → Type (max u v) where
  | SubstAx {E} (h : Γ E) (σ : α → FreeMagma β) : derive' Γ (E.lhs ⬝ σ ≃ E.rhs ⬝ σ)
  | Ref {t} : derive' Γ (t ≃ t)
  | Sym {t u} : derive' Γ (t ≃ u) → derive' Γ (u ≃ t)
  | Trans {t u v} : derive' Γ (t ≃ u) → derive' Γ (u ≃ v) → derive' Γ (t ≃ v)
  | Cong {t₁ t₂ u₁ u₂} : derive' Γ (t₁ ≃ t₂) → derive' Γ (u₁ ≃ u₂) → derive' Γ (t₁ ⋆ u₁ ≃ t₂ ⋆ u₂)

def derive_of_derive' {α : Type u} {Γ : Ctx α} {E : MagmaLaw α} : derive' Γ E → derive Γ E
  | .SubstAx h σ => derive.Subst σ (derive.Ax h)
  | .Ref => derive.Ref
  | .Sym h => derive.Sym (derive_of_derive' h)
  | .Trans h1 h2 => derive.Trans (derive_of_derive' h1) (derive_of_derive' h2)
  | .Cong h1 h2 => derive.Cong (derive_of_derive' h1) (derive_of_derive' h2)

def satisfiesPhi {α : Type u} {G : Type v} [Magma G] (φ : α → G) (E : MagmaLaw α) : Prop :=
  E.lhs ⬝ φ = E.rhs ⬝ φ

def satisfies {α : Type u} (G : Type v) [Magma G] (E : MagmaLaw α) : Prop :=
  ∀ φ : α → G, satisfiesPhi φ E

def satisfiesSet {α : Type u} (G : Type v) [Magma G] (Γ : Ctx α) : Prop :=
  ∀ E, Γ E → satisfies G E

theorem evalInMagma_comp {α : Type u} {β : Type v} {G : Type w} [Magma G]
    (t : FreeMagma α) (σ : α → FreeMagma β) (φ : β → G) :
    (t ⬝ σ) ⬝ φ = t ⬝ (fun x => (σ x) ⬝ φ) := by
  induction t with
  | Leaf a => rfl
  | Fork l r ihl ihr =>
    change ((l ⬝ σ) ⬝ φ) ◇ ((r ⬝ σ) ⬝ φ) = (l ⬝ (fun x => (σ x) ⬝ φ)) ◇ (r ⬝ (fun x => (σ x) ⬝ φ))
    rw [ihl, ihr]

theorem Soundness'_u {α : Type u} {β : Type v} {G : Type w} [Magma G]
    {Γ : Ctx α} {E : MagmaLaw β} (h : derive' Γ E) :
    satisfiesSet G Γ → satisfies G E := by
  induction h with
  | @SubstAx E₀ hmem σ =>
    intro hG φ
    change (E₀.lhs ⬝ σ) ⬝ φ = (E₀.rhs ⬝ σ) ⬝ φ
    rw [evalInMagma_comp, evalInMagma_comp]
    exact hG E₀ hmem (fun x => (σ x) ⬝ φ)
  | Ref => intro _ _; rfl
  | Sym _ ih => intro hG φ; exact (ih hG φ).symm
  | Trans _ _ ih1 ih2 => intro hG φ; exact (ih1 hG φ).trans (ih2 hG φ)
  | Cong _ _ ih1 ih2 =>
    intro hG φ
    change (_ ⬝ φ) ◇ (_ ⬝ φ) = (_ ⬝ φ) ◇ (_ ⬝ φ)
    rw [ih1 hG φ, ih2 hG φ]

def models {α : Type u} {β : Type v} (Γ : Ctx α) (E : MagmaLaw β) : Prop :=
  ∀ (G : Type v) [Magma G], satisfiesSet G Γ → satisfies G E

def RelOfLaws {α : Type u} (β : Type v) (Γ : Ctx α) : FreeMagma β → FreeMagma β → Prop :=
  fun t u => Nonempty (derive' Γ (t ≃ u))

theorem RelOfLaws.isEquivalence {α : Type u} (β : Type v) (Γ : Ctx α) :
    Equivalence (RelOfLaws β Γ) where
  refl _ := ⟨derive'.Ref⟩
  symm := fun ⟨h⟩ => ⟨derive'.Sym h⟩
  trans := fun ⟨h₁⟩ ⟨h₂⟩ => ⟨derive'.Trans h₁ h₂⟩

def SetoidOfLaws {α : Type u} (β : Type v) (Γ : Ctx α) : Setoid (FreeMagma β) :=
  ⟨RelOfLaws β Γ, RelOfLaws.isEquivalence β Γ⟩

def FreeMagmaWithLaws {α : Type u} (β : Type v) (Γ : Ctx α) : Type v :=
  Quotient (SetoidOfLaws β Γ)

def embed {α : Type u} {β : Type v} (Γ : Ctx α) (x : FreeMagma β) : FreeMagmaWithLaws β Γ :=
  Quotient.mk (SetoidOfLaws β Γ) x

def ForkWithLaws {α : Type u} {β : Type v} {Γ : Ctx α} :
    FreeMagmaWithLaws β Γ → FreeMagmaWithLaws β Γ → FreeMagmaWithLaws β Γ :=
  Quotient.lift₂ (fun x y => embed Γ (x ⋆ y)) (by
    intro x₁ y₁ x₂ y₂ ⟨d₁⟩ ⟨d₂⟩
    exact Quotient.sound ⟨derive'.Cong d₁ d₂⟩)

instance FreeMagmaWithLaws.Magma {α : Type u} (β : Type v) (Γ : Ctx α) :
    Magma (FreeMagmaWithLaws β Γ) where
  op := ForkWithLaws

theorem FreeMagmaWithLaws.evalInMagmaIsQuot {α : Type u} {β : Type v} {γ : Type w}
    (Γ : Ctx α) (t : FreeMagma β) (σ : β → FreeMagma γ) :
    t ⬝ (embed Γ ∘ σ) = embed Γ (t ⬝ σ) := by
  induction t with
  | Leaf a => rfl
  | Fork l r ihl ihr =>
    change ForkWithLaws (l ⬝ (embed Γ ∘ σ)) (r ⬝ (embed Γ ∘ σ)) = embed Γ ((l ⬝ σ) ⋆ (r ⬝ σ))
    rw [ihl, ihr]
    rfl

theorem FreeMagmaWithLaws.isDerives {α : Type u} {β : Type v} {Γ : Ctx α} {E : MagmaLaw β} :
    satisfies (FreeMagmaWithLaws β Γ) E → Nonempty (derive' Γ E) := by
  intro eq
  have h : E.lhs ⬝ (embed Γ ∘ Lf) = E.rhs ⬝ (embed Γ ∘ Lf) := eq (embed Γ ∘ Lf)
  rw [FreeMagmaWithLaws.evalInMagmaIsQuot, FreeMagmaWithLaws.evalInMagmaIsQuot] at h
  have h' : RelOfLaws β Γ (E.lhs ⬝ Lf) (E.rhs ⬝ Lf) := Quotient.exact h
  rw [evalInMagma_leaf, evalInMagma_leaf] at h'
  exact h'

/-! ### Core Patch 1: Choice-free finite-support lifting for ANY `[DecidableEq α]` -/

theorem liftOnList_of_decidableEq {α : Type u} {β : Type v} [DecidableEq α]
    (Γ : Ctx α) (φ : α → FreeMagmaWithLaws β Γ) (t₀ : FreeMagma β) :
    ∀ (L : List α), ∃ σ : α → FreeMagma β, ∀ x, x ∈ L → φ x = embed Γ (σ x)
  | [] => ⟨fun _ => t₀, fun _ h => nomatch h⟩
  | a :: rest => by
    have ⟨σ', hσ'⟩ := liftOnList_of_decidableEq Γ φ t₀ rest
    have ⟨ta, hta⟩ := Quotient.exists_rep (φ a)
    refine ⟨fun x => if x = a then ta else σ' x, fun x hx => ?_⟩
    by_cases hxa : x = a
    · subst hxa; simp; exact hta.symm
    · simp [hxa]
      cases hx with
      | head => exact absurd rfl hxa
      | tail _ hmem => exact hσ' x hmem

theorem FreeMagmaWithLaws.isModel_of_decidableEq {α : Type u} [DecidableEq α]
    (β : Type v) (Γ : Ctx α) :
    satisfiesSet (FreeMagmaWithLaws β Γ) Γ := by
  intro E mem φ
  change E.lhs ⬝ φ = E.rhs ⬝ φ
  have ⟨t₀, _⟩ := Quotient.exists_rep (φ E.lhs.first)
  have ⟨σ, hσ⟩ := liftOnList_of_decidableEq Γ φ t₀ E.toList
  have hlhs : E.lhs ⬝ φ = E.lhs ⬝ (embed Γ ∘ σ) :=
    evalInMagma_congr_on_list E.lhs φ (embed Γ ∘ σ)
      (fun x hx => hσ x (List.mem_append_left _ hx))
  have hrhs : E.rhs ⬝ φ = E.rhs ⬝ (embed Γ ∘ σ) :=
    evalInMagma_congr_on_list E.rhs φ (embed Γ ∘ σ)
      (fun x hx => hσ x (List.mem_append_right _ hx))
  rw [hlhs, hrhs, FreeMagmaWithLaws.evalInMagmaIsQuot, FreeMagmaWithLaws.evalInMagmaIsQuot]
  exact Quotient.sound ⟨derive'.SubstAx mem σ⟩

theorem Completeness'_of_decidableEq {α : Type u} {β : Type v} [DecidableEq α]
    {Γ : Ctx α} {E : MagmaLaw β} (h : models Γ E) : Nonempty (derive' Γ E) :=
  FreeMagmaWithLaws.isDerives (h (FreeMagmaWithLaws β Γ) (FreeMagmaWithLaws.isModel_of_decidableEq β Γ))

theorem Completeness_of_decidableEq {α : Type u} [DecidableEq α]
    {Γ : Ctx α} {E : MagmaLaw α} (h : models Γ E) : Nonempty (derive Γ E) :=
  match Completeness'_of_decidableEq h with
  | .intro d => .intro (derive_of_derive' d)

/-! ### Core Patch 2: Choice-free `FreeMagmaWithLaws.evalHom.map_op'` and `Quot.liftEq` -/

def FreeMagmaWithLaws.eval {α : Type u} {β : Type v} {G : Type w} {Γ : Ctx α}
    (φ : β → G) [ETP499UpstreamPatch.Magma G] (modelsG : satisfiesSet G Γ) :
    FreeMagmaWithLaws β Γ → G :=
  Quotient.lift (evalInMagma φ) (by
    intro a b ⟨h⟩
    exact Soundness'_u h modelsG φ)

theorem FreeMagmaWithLaws.evalHom_map_op_choiceFree {α : Type u} {β : Type v} {G : Type w}
    {Γ : Ctx α} (φ : β → G) [ETP499UpstreamPatch.Magma G] (modelsG : satisfiesSet G Γ)
    (x y : FreeMagmaWithLaws β Γ) :
    FreeMagmaWithLaws.eval φ modelsG (x ◇ y) =
    FreeMagmaWithLaws.eval φ modelsG x ◇ FreeMagmaWithLaws.eval φ modelsG y :=
  Quotient.inductionOn₂ x y (fun _ _ => rfl)

theorem Quot_liftEq_choiceFree {α : Type u} {β : Type v} [s : Setoid α]
    (f g : Quotient s → β) (h : f ∘ Quotient.mk s = g ∘ Quotient.mk s) : f = g :=
  funext fun q => Quotient.inductionOn q (fun a => congrFun h a)

end ETP499UpstreamPatch

#print axioms ETP499UpstreamPatch.liftOnList_of_decidableEq
#print axioms ETP499UpstreamPatch.FreeMagmaWithLaws.isModel_of_decidableEq
#print axioms ETP499UpstreamPatch.Completeness'_of_decidableEq
#print axioms ETP499UpstreamPatch.Completeness_of_decidableEq
#print axioms ETP499UpstreamPatch.FreeMagmaWithLaws.evalHom_map_op_choiceFree
#print axioms ETP499UpstreamPatch.Quot_liftEq_choiceFree
