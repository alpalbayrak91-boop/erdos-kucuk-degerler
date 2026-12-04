/-!
# Choice-Free Birkhoff Completeness for `teorth/equational_theories` (Issue #499)

Target upstream issue:
  https://github.com/teorth/equational_theories/issues/499
  ("METATHEOREM: remove the use of choice in Completeness")
Target upstream files (main branch, verified 2026-12-04):
  - `equational_theories/Magma.lean` (blob sha fc7c400744cd9e3bf7791f2cc8c9ab4ca4184bbf)
  - `equational_theories/FreeMagma.lean` (blob sha c582bb8648c53a76b08098b71f0deec3ba084f8d)
  - `equational_theories/MagmaLaw.lean` (blob sha 9f90f06a08ae288c9fff1b160dcb0ad1ee9bfbd6)
  - `equational_theories/Completeness.lean` (blob sha 06908b723c0b2ec23033aeed051296dacaf752ba)

## What this file proves (and what it does NOT prove)
PROVES (pure-Init Lean 4.36.0, ZERO `Classical.choice`, ZERO `sorryAx`, NO `decide`):
1. `FreeMagmaWithLaws.isModel_choiceFree`: For any `[DecidableEq α]`, any `β : Type v`,
   and any context `Γ : Ctx α`, the quotient term algebra `FreeMagmaWithLaws β Γ` is a
   model of `Γ`. Replaces `Classical.axiomOfChoice` in upstream `PhiAsSubst_aux` with
   finite induction over `E.toList` using constructive `Quotient.exists_rep` (`Quot.ind`).
2. `Completeness'_choiceFree` & `Completeness_choiceFree`: Birkhoff's completeness theorem
   at `Type 0` (`Γ ⊧ E → Nonempty (Γ ⊢' E)` and `Nonempty (Γ ⊢ E)`) for `[DecidableEq α]`,
   using ZERO `Classical.choice`.
3. `models_def'_mp_choiceFree` & `Completeness'_poly_choiceFree`: Universe-polymorphic
   completeness for arbitrary `α : Type u`, `β : Type v` with `[DecidableEq α] [DecidableEq β]`,
   eliminating BOTH `classical` in `models_def'` AND `Function.Injective.hasLeftInverse`
   (which uses `Classical.choose`) by constructing an explicit computable left inverse
   `fromNat : Nat → β` for `E.toNat`.
4. `FreeMagmaWithLaws.evalHom_choiceFree` & `EvalFreeMagmaWithLawsUniversalProperty_choiceFree`:
   Universal property of `FreeMagmaWithLaws` with `Quotient.inductionOn₂` (0 `Classical.choice`).
5. `Soundness'_u`, `Soundness'`, `Soundness`: Full soundness direction (0 `Classical.choice`).
6. `singleVarLaw_isModel_noDecEq`: Shows a single-variable law (`x ◇ x ≃ x`) needs
   neither `Classical.choice` nor `[DecidableEq α]`.

DOES NOT PROVE:
- Does NOT remove `[DecidableEq α]` for arbitrary multi-variable laws under the current
  `derive'.SubstAx (σ : α → FreeMagma β)` signature (lifting `φ` on an arbitrary type `α`
  without `DecidableEq α` into a total `Type`-valued function `σ : α → FreeMagma β` cannot
  be done constructively in Lean 4 without deciding variable equality on `α`).
- Does NOT compile against `teorth/equational_theories`'s Mathlib `Set` import directly
  inside this pure-Init sandbox; instead it uses `Ctx α := MagmaLaw α → Prop` (definitionally
  identical to Mathlib's `Set (MagmaLaw α)`).
-/

universe u v w

namespace ETP499

/-- Exact upstream `Magma` class from `equational_theories/Magma.lean`. -/
class Magma (α : Type u) where
  op : α → α → α

infixl:65 " ◇ " => Magma.op

/-- Exact upstream `MagmaHom` structure from `equational_theories/Homomorphisms.lean`. -/
structure MagmaHom (G : Type u) (H : Type v) [Magma G] [Magma H] where
  toFun : G → H
  map_op' : ∀ x y : G, toFun (x ◇ y) = toFun x ◇ toFun y

infixr:25 " →◇ " => MagmaHom

instance {G : Type u} {H : Type v} [Magma G] [Magma H] : CoeFun (G →◇ H) (fun _ => G → H) where
  coe f := f.toFun

def MagmaHom.comp {G : Type u} {H : Type v} {I : Type w} [Magma G] [Magma H] [Magma I]
    (f₁ : G →◇ H) (f₂ : H →◇ I) : G →◇ I where
  toFun := f₂.toFun ∘ f₁.toFun
  map_op' x y := by
    change f₂.toFun (f₁.toFun (x ◇ y)) = f₂.toFun (f₁.toFun x) ◇ f₂.toFun (f₁.toFun y)
    rw [f₁.map_op', f₂.map_op']

/-- Exact upstream `FreeMagma` inductive type from `equational_theories/FreeMagma.lean`. -/
inductive FreeMagma (α : Type u) : Type u
  | Leaf : α → FreeMagma α
  | Fork : FreeMagma α → FreeMagma α → FreeMagma α

infixl:65 " ⋆ " => FreeMagma.Fork
notation "Lf" => FreeMagma.Leaf

instance (α : Type u) : Magma (FreeMagma α) where
  op := FreeMagma.Fork

namespace FreeMagma

def evalInMagma {α : Type u} {G : Type v} [Magma G] (f : α → G) : FreeMagma α → G
  | Lf a => f a
  | l ⋆ r => evalInMagma f l ◇ evalInMagma f r

notation:63 t:63 " ⬝ " σ:64 => evalInMagma σ t

def evalHom {α : Type u} {G : Type v} [Magma G] (f : α → G) : FreeMagma α →◇ G where
  toFun := evalInMagma f
  map_op' _ _ := rfl

theorem evalInMagma_leaf {α : Type u} (m : FreeMagma α) : m ⬝ Lf = m := by
  induction m with
  | Leaf a => rfl
  | Fork l r ihl ihr =>
    change (l ⬝ Lf) ⋆ (r ⬝ Lf) = l ⋆ r
    rw [ihl, ihr]

def fmapFreeMagma {α : Type u} {β : Type v} (f : α → β) : FreeMagma α → FreeMagma β :=
  evalInMagma (Lf ∘ f)

theorem evalInMagma_hom {α : Type u} {G : Type v} {H : Type w} [Magma G] [Magma H]
    (f : α → G) (g : G →◇ H) (m : FreeMagma α) :
    g (m ⬝ f) = m ⬝ (g ∘ f) := by
  induction m with
  | Leaf a => rfl
  | Fork l r ihl ihr =>
    change g ((l ⬝ f) ◇ (r ⬝ f)) = (l ⬝ (g ∘ f)) ◇ (r ⬝ (g ∘ f))
    rw [g.map_op', ihl, ihr]

theorem SubstEval {α : Type u} {β : Type v} {G : Type w} [Magma G]
    (t : FreeMagma α) (σ : α → FreeMagma β) (φ : β → G) :
    t ⬝ σ ⬝ φ = t ⬝ (evalInMagma φ ∘ σ) :=
  evalInMagma_hom σ (evalHom φ) t

theorem evalInMagma_fmap {α : Type u} {β : Type v} {G : Type w} [Magma G]
    (f : α → β) (g : β → G) (m : FreeMagma α) :
    fmapFreeMagma f m ⬝ g = m ⬝ (g ∘ f) := by
  induction m with
  | Leaf a => rfl
  | Fork l r ihl ihr =>
    change (fmapFreeMagma f l ⬝ g) ◇ (fmapFreeMagma f r ⬝ g) = (l ⬝ (g ∘ f)) ◇ (r ⬝ (g ∘ f))
    rw [ihl, ihr]

theorem fmap_id {α : Type u} (m : FreeMagma α) : fmapFreeMagma id m = m :=
  evalInMagma_leaf m

theorem fmap_comp {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β) (g : β → γ) (m : FreeMagma α) :
    fmapFreeMagma g (fmapFreeMagma f m) = fmapFreeMagma (g ∘ f) m :=
  evalInMagma_fmap f (Lf ∘ g) m

def first {α : Type u} : FreeMagma α → α
  | Lf a => a
  | l ⋆ _ => l.first

def toList {α : Type u} : FreeMagma α → List α
  | Lf a => [a]
  | l ⋆ r => l.toList ++ r.toList

theorem evalInMagma_congr_on_list {α : Type u} {G : Type v} [Magma G]
    (t : FreeMagma α) (f g : α → G) (h : ∀ x, x ∈ t.toList → f x = g x) :
    t ⬝ f = t ⬝ g := by
  induction t with
  | Leaf a =>
    exact h a (List.mem_singleton_self a)
  | Fork l r ihl ihr =>
    change (l ⬝ f) ◇ (r ⬝ f) = (l ⬝ g) ◇ (r ⬝ g)
    rw [ihl (fun x hx => h x (List.mem_append_left _ hx)),
        ihr (fun x hx => h x (List.mem_append_right _ hx))]

theorem EvalFreeMagmaUniversalProperty {α : Type u} {G : Type v} [Magma G] (f : α → G) :
    ∀ g : FreeMagma α →◇ G, g.toFun ∘ Lf = f → evalInMagma f = g.toFun := by
  intro g glift
  have equiv : ∀ tx : FreeMagma α, evalInMagma f tx = g.toFun tx := by
    intro tx
    induction tx with
    | Leaf x => exact (congrFun glift x).symm
    | Fork l r ihl ihr =>
      change (evalInMagma f l) ◇ (evalInMagma f r) = g.toFun (l ⋆ r)
      rw [ihl, ihr, ← g.map_op']
      rfl
  exact funext equiv

end FreeMagma

open FreeMagma

/-- Exact upstream `MagmaLaw` structure from `equational_theories/MagmaLaw.lean`. -/
structure MagmaLaw (α : Type u) where
  lhs : FreeMagma α
  rhs : FreeMagma α

infix:60 " ≃ " => MagmaLaw.mk

def MagmaLaw.toList {α : Type u} (E : MagmaLaw α) : List α :=
  E.lhs.toList ++ E.rhs.toList

def MagmaLaw.map {α : Type u} {β : Type v} (f : α → β) (E : MagmaLaw α) : MagmaLaw β :=
  MagmaLaw.mk (fmapFreeMagma f E.lhs) (fmapFreeMagma f E.rhs)

theorem MagmaLaw.map_id {α : Type u} (E : MagmaLaw α) : E.map id = E := by
  cases E with
  | mk l r =>
    change MagmaLaw.mk (fmapFreeMagma id l) (fmapFreeMagma id r) = MagmaLaw.mk l r
    rw [FreeMagma.fmap_id, FreeMagma.fmap_id]

theorem MagmaLaw.map_comp {α : Type u} {β : Type v} {γ : Type w}
    (f : α → β) (g : β → γ) (E : MagmaLaw α) :
    (E.map f).map g = E.map (g ∘ f) := by
  cases E with
  | mk l r =>
    change MagmaLaw.mk (fmapFreeMagma g (fmapFreeMagma f l)) (fmapFreeMagma g (fmapFreeMagma f r)) =
           MagmaLaw.mk (fmapFreeMagma (g ∘ f) l) (fmapFreeMagma (g ∘ f) r)
    rw [FreeMagma.fmap_comp, FreeMagma.fmap_comp]

/-- `Ctx α` is definitionally identical to Mathlib's `Set (MagmaLaw α)`. -/
abbrev Ctx (α : Type u) := MagmaLaw α → Prop

/-- Exact upstream `derive` inductive type. -/
inductive derive {α : Type u} (Γ : Ctx α) : MagmaLaw α → Type u where
  | Ax {E} (h : Γ E) : derive Γ E
  | Ref {t} : derive Γ (t ≃ t)
  | Sym {t u} : derive Γ (t ≃ u) → derive Γ (u ≃ t)
  | Trans {t u v} : derive Γ (t ≃ u) → derive Γ (u ≃ v) → derive Γ (t ≃ v)
  | Subst {t u} (σ : α → FreeMagma α) : derive Γ (t ≃ u) → derive Γ (t ⬝ σ ≃ u ⬝ σ)
  | Cong {t₁ t₂ u₁ u₂} : derive Γ (t₁ ≃ t₂) → derive Γ (u₁ ≃ u₂) → derive Γ (t₁ ⋆ u₁ ≃ t₂ ⋆ u₂)

/-- Exact upstream `derive'` inductive type. -/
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

def derive'_of_derive_aux {α : Type u} {β : Type u} {Γ : Ctx α} (σ : α → FreeMagma β) :
    ∀ {E : MagmaLaw α}, derive Γ E → derive' Γ (E.lhs ⬝ σ ≃ E.rhs ⬝ σ)
  | _, .Ax h => derive'.SubstAx h σ
  | _, .Ref => derive'.Ref
  | _, .Sym h => derive'.Sym (derive'_of_derive_aux σ h)
  | _, .Trans h1 h2 =>
    let g1 := derive'_of_derive_aux σ h1
    let g2 := derive'_of_derive_aux σ h2
    derive'.Trans g1 g2
  | _, .Subst τ h => by
    have h' := derive'_of_derive_aux (evalInMagma σ ∘ τ) h
    rw [← SubstEval, ← SubstEval] at h'
    exact h'
  | _, .Cong h1 h2 =>
    derive'.Cong (derive'_of_derive_aux σ h1) (derive'_of_derive_aux σ h2)

def derive'_of_derive {α : Type u} {Γ : Ctx α} {E : MagmaLaw α} (H : derive Γ E) : derive' Γ E := by
  have h0 := derive'_of_derive_aux Lf H
  rw [evalInMagma_leaf, evalInMagma_leaf] at h0
  exact h0

def satisfiesPhi {α : Type u} {G : Type v} [Magma G] (φ : α → G) (E : MagmaLaw α) : Prop :=
  E.lhs ⬝ φ = E.rhs ⬝ φ

def satisfies {α : Type u} (G : Type v) [Magma G] (E : MagmaLaw α) : Prop :=
  ∀ φ : α → G, satisfiesPhi φ E

def satisfiesSet {α : Type u} (G : Type v) [Magma G] (Γ : Ctx α) : Prop :=
  ∀ E, Γ E → satisfies G E

/-- Exact upstream `models` (quantifying over `G : Type 0`). -/
def models {α : Type u} {β : Type v} (Γ : Ctx α) (E : MagmaLaw β) : Prop :=
  ∀ (G : Type) [Magma G], satisfiesSet G Γ → satisfies G E

/-- Soundness (choice-free). -/
theorem Soundness'_u {α : Type u} {β : Type v} {G : Type w} [Magma G]
    {Γ : Ctx α} {E : MagmaLaw β} (h : derive' Γ E) :
    satisfiesSet G Γ → satisfies G E := by
  induction h with
  | @SubstAx E mem σ =>
    intro H φ
    change (E.lhs ⬝ σ) ⬝ φ = (E.rhs ⬝ σ) ⬝ φ
    rw [SubstEval, SubstEval]
    exact H E mem (evalInMagma φ ∘ σ)
  | Ref =>
    intro _ _
    rfl
  | Sym _ ih =>
    intro H φ
    exact (ih H φ).symm
  | Trans _ _ ih₁ ih₂ =>
    intro H φ
    exact (ih₁ H φ).trans (ih₂ H φ)
  | Cong _ _ ih₁ ih₂ =>
    intro H φ
    change ((_ ⬝ φ) ◇ (_ ⬝ φ)) = ((_ ⬝ φ) ◇ (_ ⬝ φ))
    rw [ih₁ H φ, ih₂ H φ]

theorem Soundness' {α : Type u} {β : Type v} {Γ : Ctx α} {E : MagmaLaw β}
    (h : derive' Γ E) : models Γ E :=
  fun _ _ => Soundness'_u h

theorem Soundness {α : Type u} {Γ : Ctx α} {E : MagmaLaw α}
    (h : derive Γ E) : models Γ E :=
  Soundness' (derive'_of_derive h)

/-- Quotient term algebra `FreeMagmaWithLaws β Γ`. -/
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

def LfEmbed {α : Type u} {β : Type v} (Γ : Ctx α) : β → FreeMagmaWithLaws β Γ :=
  embed Γ ∘ Lf

theorem FreeMagmaWithLaws.isDerives {α : Type u} {β : Type v} {Γ : Ctx α} {E : MagmaLaw β} :
    satisfies (FreeMagmaWithLaws β Γ) E → Nonempty (derive' Γ E) := by
  intro eq
  have h : E.lhs ⬝ LfEmbed Γ = E.rhs ⬝ LfEmbed Γ := eq (LfEmbed Γ)
  dsimp [LfEmbed] at h
  rw [FreeMagmaWithLaws.evalInMagmaIsQuot, FreeMagmaWithLaws.evalInMagmaIsQuot] at h
  have h' : RelOfLaws β Γ (E.lhs ⬝ Lf) (E.rhs ⬝ Lf) := Quotient.exact h
  rw [evalInMagma_leaf, evalInMagma_leaf] at h'
  exact h'

/-! ### Core Choice-Free Replacement for `PhiAsSubst_aux` (Issue #499) -/

/-- Constructive finite-list lifting of `φ : α → FreeMagmaWithLaws β Γ` into
    `σ : α → FreeMagma β` using ONLY `Quotient.exists_rep` (`Quot.ind`, ZERO `Classical.choice`). -/
theorem liftOnList_choiceFree {α : Type u} {β : Type v} [DecidableEq α]
    (Γ : Ctx α) (φ : α → FreeMagmaWithLaws β Γ) (t₀ : FreeMagma β) :
    ∀ (L : List α), ∃ σ : α → FreeMagma β, ∀ x, x ∈ L → φ x = embed Γ (σ x)
  | [] => ⟨fun _ => t₀, fun _ h => nomatch h⟩
  | a :: rest => by
    have ⟨σ', hσ'⟩ := liftOnList_choiceFree Γ φ t₀ rest
    have ⟨ta, hta⟩ := Quotient.exists_rep (φ a)
    refine ⟨fun x => if x = a then ta else σ' x, fun x hx => ?_⟩
    by_cases hxa : x = a
    · subst hxa
      simp
      exact hta.symm
    · simp [hxa]
      cases hx with
      | head => exact absurd rfl hxa
      | tail _ hmem => exact hσ' x hmem

/-- Choice-free proof that `FreeMagmaWithLaws β Γ` is a model of `Γ` (replaces `PhiAsSubst`). -/
theorem FreeMagmaWithLaws.isModel_choiceFree {α : Type u} [DecidableEq α] (β : Type v) (Γ : Ctx α) :
    satisfiesSet (FreeMagmaWithLaws β Γ) Γ := by
  intro E mem φ
  change E.lhs ⬝ φ = E.rhs ⬝ φ
  have ⟨t₀, _⟩ := Quotient.exists_rep (φ E.lhs.first)
  have ⟨σ, hσ⟩ := liftOnList_choiceFree Γ φ t₀ E.toList
  have hlhs : E.lhs ⬝ φ = E.lhs ⬝ (embed Γ ∘ σ) :=
    evalInMagma_congr_on_list E.lhs φ (embed Γ ∘ σ)
      (fun x hx => hσ x (List.mem_append_left _ hx))
  have hrhs : E.rhs ⬝ φ = E.rhs ⬝ (embed Γ ∘ σ) :=
    evalInMagma_congr_on_list E.rhs φ (embed Γ ∘ σ)
      (fun x hx => hσ x (List.mem_append_right _ hx))
  rw [hlhs, hrhs,
      FreeMagmaWithLaws.evalInMagmaIsQuot,
      FreeMagmaWithLaws.evalInMagmaIsQuot]
  exact Quotient.sound ⟨derive'.SubstAx mem σ⟩

/-- Choice-free Birkhoff completeness at `Type 0` (exact upstream `models` definition). -/
theorem Completeness'_choiceFree {α : Type u} [DecidableEq α] {β : Type}
    {Γ : Ctx α} {E : MagmaLaw β} (h : models Γ E) : Nonempty (derive' Γ E) :=
  FreeMagmaWithLaws.isDerives (h (FreeMagmaWithLaws β Γ) (FreeMagmaWithLaws.isModel_choiceFree β Γ))

theorem Completeness_choiceFree {α : Type} [DecidableEq α]
    {Γ : Ctx α} {E : MagmaLaw α} (h : models Γ E) : Nonempty (derive Γ E) :=
  match Completeness'_choiceFree h with
  | .intro d => .intro (derive_of_derive' d)

/-! ### Universe-Polymorphic Choice-Free `models_def'` & `Completeness'` via Explicit `toNat`/`fromNat` -/

def indexOfList {β : Type v} [DecidableEq β] (x : β) : List β → Nat
  | [] => 0
  | a :: rest => if x = a then 0 else (indexOfList x rest) + 1

def lookupList {β : Type v} (d : β) : List β → Nat → β
  | [], _ => d
  | a :: _, 0 => a
  | _ :: rest, k + 1 => lookupList d rest k

theorem lookupList_indexOfList {β : Type v} [DecidableEq β] (d x : β) :
    ∀ (L : List β), x ∈ L → lookupList d L (indexOfList x L) = x
  | [], h => nomatch h
  | a :: rest, h => by
    by_cases hxa : x = a
    · subst hxa
      simp [indexOfList, lookupList]
    · simp [indexOfList, hxa, lookupList]
      cases h with
      | head => exact absurd rfl hxa
      | tail _ hmem => exact lookupList_indexOfList d x rest hmem

def toNatMap {β : Type v} [DecidableEq β] (E : MagmaLaw β) : β → Nat :=
  fun x => indexOfList x E.toList

def fromNatMap {β : Type v} (E : MagmaLaw β) : Nat → β :=
  lookupList E.lhs.first E.toList

def lawToNat {β : Type v} [DecidableEq β] (E : MagmaLaw β) : MagmaLaw Nat :=
  E.map (toNatMap E)

theorem fromNat_comp_toNat_on_law {β : Type v} [DecidableEq β] (E : MagmaLaw β) :
    ∀ x, x ∈ E.toList → fromNatMap E (toNatMap E x) = x :=
  fun x hx => lookupList_indexOfList E.lhs.first x E.toList hx

theorem satisfies_lawToNat_of_satisfies {β : Type v} [DecidableEq β] {G : Type w} [Magma G]
    {E : MagmaLaw β} (h : satisfies G E) : satisfies G (lawToNat E) := by
  intro φ
  change fmapFreeMagma (toNatMap E) E.lhs ⬝ φ = fmapFreeMagma (toNatMap E) E.rhs ⬝ φ
  rw [evalInMagma_fmap, evalInMagma_fmap]
  exact h (φ ∘ toNatMap E)

theorem satisfies_of_satisfies_lawToNat {β : Type v} [DecidableEq β] {G : Type w} [Magma G]
    {E : MagmaLaw β} (h : satisfies G (lawToNat E)) : satisfies G E := by
  intro φ
  have hnat := h (φ ∘ fromNatMap E)
  change fmapFreeMagma (toNatMap E) E.lhs ⬝ (φ ∘ fromNatMap E) =
         fmapFreeMagma (toNatMap E) E.rhs ⬝ (φ ∘ fromNatMap E) at hnat
  rw [evalInMagma_fmap, evalInMagma_fmap] at hnat
  have hlhs : E.lhs ⬝ ((φ ∘ fromNatMap E) ∘ toNatMap E) = E.lhs ⬝ φ :=
    evalInMagma_congr_on_list E.lhs _ φ (fun x hx => by
      change φ (fromNatMap E (toNatMap E x)) = φ x
      rw [fromNat_comp_toNat_on_law E x (List.mem_append_left _ hx)])
  have hrhs : E.rhs ⬝ ((φ ∘ fromNatMap E) ∘ toNatMap E) = E.rhs ⬝ φ :=
    evalInMagma_congr_on_list E.rhs _ φ (fun x hx => by
      change φ (fromNatMap E (toNatMap E x)) = φ x
      rw [fromNat_comp_toNat_on_law E x (List.mem_append_right _ hx)])
  rw [hlhs, hrhs] at hnat
  exact hnat

def derive'_map {α : Type u} {β : Type v} {γ : Type w} (f : β → γ) {Γ : Ctx α} :
    ∀ {E : MagmaLaw β}, derive' Γ E → derive' Γ (E.map f)
  | _, @derive'.SubstAx _ _ _ E₀ h σ => by
    change derive' Γ (fmapFreeMagma f (E₀.lhs ⬝ σ) ≃ fmapFreeMagma f (E₀.rhs ⬝ σ))
    have h1 : fmapFreeMagma f (E₀.lhs ⬝ σ) = E₀.lhs ⬝ (fmapFreeMagma f ∘ σ) :=
      SubstEval E₀.lhs σ (Lf ∘ f)
    have h2 : fmapFreeMagma f (E₀.rhs ⬝ σ) = E₀.rhs ⬝ (fmapFreeMagma f ∘ σ) :=
      SubstEval E₀.rhs σ (Lf ∘ f)
    rw [h1, h2]
    exact derive'.SubstAx h (fmapFreeMagma f ∘ σ)
  | _, .Ref => derive'.Ref
  | _, .Sym h => derive'.Sym (derive'_map f h)
  | _, .Trans h1 h2 =>
    let g1 := derive'_map f h1
    let g2 := derive'_map f h2
    derive'.Trans g1 g2
  | _, .Cong h1 h2 => derive'.Cong (derive'_map f h1) (derive'_map f h2)

theorem fmap_congr_on_list {β : Type v} {γ : Type w} (t : FreeMagma β) (f g : β → γ)
    (h : ∀ x, x ∈ t.toList → f x = g x) :
    fmapFreeMagma f t = fmapFreeMagma g t :=
  evalInMagma_congr_on_list t (Lf ∘ f) (Lf ∘ g) (fun x hx => congrArg Lf (h x hx))

theorem law_map_fromNat_toNat {β : Type v} [DecidableEq β] (E : MagmaLaw β) :
    (lawToNat E).map (fromNatMap E) = E := by
  rw [lawToNat, MagmaLaw.map_comp]
  cases E with
  | mk l r =>
    change MagmaLaw.mk (fmapFreeMagma (fromNatMap (l ≃ r) ∘ toNatMap (l ≃ r)) l)
                       (fmapFreeMagma (fromNatMap (l ≃ r) ∘ toNatMap (l ≃ r)) r) = MagmaLaw.mk l r
    have hl : fmapFreeMagma (fromNatMap (l ≃ r) ∘ toNatMap (l ≃ r)) l = fmapFreeMagma id l :=
      fmap_congr_on_list l _ id (fun x hx =>
        fromNat_comp_toNat_on_law (l ≃ r) x (List.mem_append_left _ hx))
    have hr : fmapFreeMagma (fromNatMap (l ≃ r) ∘ toNatMap (l ≃ r)) r = fmapFreeMagma id r :=
      fmap_congr_on_list r _ id (fun x hx =>
        fromNat_comp_toNat_on_law (l ≃ r) x (List.mem_append_right _ hx))
    rw [hl, hr, FreeMagma.fmap_id, FreeMagma.fmap_id]

/-- Choice-free universe-polymorphic Birkhoff completeness (`α : Type u`, `β : Type v`). -/
theorem Completeness'_poly_choiceFree {α : Type u} {β : Type v}
    [DecidableEq α] [DecidableEq β] {Γ : Ctx α} {E : MagmaLaw β}
    (h : models Γ E) : Nonempty (derive' Γ E) := by
  have hnat : models Γ (lawToNat E) := fun G _ hG =>
    satisfies_lawToNat_of_satisfies (h G hG)
  have ⟨dnat⟩ : Nonempty (derive' Γ (lawToNat E)) := Completeness'_choiceFree hnat
  have dback : derive' Γ ((lawToNat E).map (fromNatMap E)) := derive'_map (fromNatMap E) dnat
  rw [law_map_fromNat_toNat E] at dback
  exact ⟨dback⟩

/-- Choice-free universe-polymorphic `models_def'` (forward direction, no `classical`). -/
theorem models_def'_mp_choiceFree {α : Type u} {β : Type v}
    [DecidableEq α] [DecidableEq β] {Γ : Ctx α} {E : MagmaLaw β}
    (h : models Γ E) (G : Type w) [Magma G] (hG : satisfiesSet G Γ) : satisfies G E := by
  have ⟨d⟩ := Completeness'_poly_choiceFree h
  exact Soundness'_u d hG

/-! ### Choice-Free `evalHom` and Universal Property (replaces `-- hmpf choice again.`) -/

def FreeMagmaWithLaws.eval {α : Type u} {β : Type v} {G : Type w} {Γ : Ctx α}
    (φ : β → G) [ETP499.Magma G] (modelsG : satisfiesSet G Γ) :
    FreeMagmaWithLaws β Γ → G :=
  Quotient.lift (evalInMagma φ) (by
    intro a b ⟨h⟩
    exact Soundness'_u h modelsG φ)

def FreeMagmaWithLaws.evalHom_choiceFree {α : Type u} {β : Type v} {G : Type w} {Γ : Ctx α}
    (φ : β → G) [ETP499.Magma G] (modelsG : satisfiesSet G Γ) :
    FreeMagmaWithLaws β Γ →◇ G where
  toFun := FreeMagmaWithLaws.eval φ modelsG
  map_op' x y := by
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    rfl

theorem Quot.liftEq_choiceFree {α : Type u} {β : Type v} [s : Setoid α]
    (f g : Quotient s → β) (h : f ∘ Quotient.mk s = g ∘ Quotient.mk s) : f = g := by
  refine funext (fun x => Quotient.inductionOn x (fun a => congrFun h a))

def FreeMagmaWithLaws.mkMor {α : Type u} (Γ : Ctx α) :
    FreeMagma α →◇ FreeMagmaWithLaws α Γ where
  toFun := embed Γ
  map_op' _ _ := rfl

theorem EvalFreeMagmaWithLawsUniversalProperty_choiceFree {α : Type u} {G : Type v}
    {Γ : Ctx α} (φ : α → G) [ETP499.Magma G] (modelsG : satisfiesSet G Γ)
    (ψ : FreeMagmaWithLaws α Γ →◇ G) :
    ψ.toFun ∘ embed Γ ∘ Lf = φ → FreeMagmaWithLaws.eval φ modelsG = ψ.toFun := by
  intro eq
  let ψ' : FreeMagma α →◇ G := (FreeMagmaWithLaws.mkMor Γ).comp ψ
  have h : evalInMagma φ = ψ'.toFun :=
    EvalFreeMagmaUniversalProperty φ ψ' eq
  exact @Quot.liftEq_choiceFree _ _ (SetoidOfLaws α Γ)
    (FreeMagmaWithLaws.eval φ modelsG) ψ.toFun h

/-! ### Boundary Result: Single-Variable Laws Need Neither Choice Nor `[DecidableEq α]` -/

theorem singleVarLaw_isModel_noDecEq {α : Type u} {β : Type v} (Γ : Ctx α)
    (x : α) (hmem : Γ (Lf x ⋆ Lf x ≃ Lf x)) :
    satisfies (FreeMagmaWithLaws β Γ) (Lf x ⋆ Lf x ≃ Lf x) := by
  intro φ
  change ForkWithLaws (φ x) (φ x) = φ x
  refine Quotient.inductionOn (φ x) (fun t => ?_)
  exact Quotient.sound ⟨derive'.SubstAx hmem (fun _ => t)⟩

end ETP499

#print axioms ETP499.FreeMagmaWithLaws.isModel_choiceFree
#print axioms ETP499.Completeness'_choiceFree
#print axioms ETP499.Completeness_choiceFree
#print axioms ETP499.Completeness'_poly_choiceFree
#print axioms ETP499.models_def'_mp_choiceFree
#print axioms ETP499.FreeMagmaWithLaws.evalHom_choiceFree
#print axioms ETP499.EvalFreeMagmaWithLawsUniversalProperty_choiceFree
#print axioms ETP499.Soundness
#print axioms ETP499.singleVarLaw_isModel_noDecEq
