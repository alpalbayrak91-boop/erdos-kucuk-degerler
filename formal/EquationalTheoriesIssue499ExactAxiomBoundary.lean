/-!
# Exact Axiom Boundary for Choice-Free Birkhoff Completeness (`teorth/equational_theories` Issue #499)

Target upstream issue:
  https://github.com/teorth/equational_theories/issues/499
  ("METATHEOREM: remove the use of choice in Completeness")

## What this file proves (and what it does NOT prove)
PROVES (Pure-Init Lean 4.36.0, no `import Mathlib`, no `sorry`, no `decide`):
1. `derive'_ctxOfProp_eq_or`: For any proposition `P : Prop` and `Γ_P := fun E => P ∧ E = (Lf true ≃ Lf false)`,
   every derivation `derive' Γ_P E` satisfies `E.lhs = E.rhs ∨ P` (0 axioms).
2. `embed_true_eq_false_iff`: In `FreeMagmaWithLaws Bool Γ_P`,
   `embed Γ_P (Lf true) = embed Γ_P (Lf false) ↔ P` (only `propext`, `Quot.sound`).
3. `liftTwo_implies_LEM`: The 2-element lifting principle without `[DecidableEq α]`
   (`∀ α β Γ φ a b, ∃ σ, φ a = embed Γ (σ a) ∧ φ b = embed Γ (σ b)`)
   constructively implies full Law of Excluded Middle (`∀ P : Prop, P ∨ ¬ P`).
4. `phiAsSubst_implies_LEM` & `phiAsSubst_implies_quotientSection`:
   Upstream `PhiAsSubst_aux` without `[DecidableEq α]` constructively implies both
   a global quotient section on `FreeMagmaWithLaws` and full `LEM`.
5. `quotientSection_implies_LEM`: Even a global section of `Quotient.mk` on `FreeMagmaWithLaws`
   constructively implies full `LEM`.
6. `liftTwo_of_decidableEq`: Conversely, for any `[DecidableEq α]`, the 2-element
   lifting principle holds constructively using only `Quotient.exists_rep`
   (no `Classical.choice`, no `LEM`).
7. `Completeness'_Nat_choiceFree` & `Completeness_Nat_choiceFree`:
   For `α = Nat` (the canonical variable type of all 4,694 magma laws in `teorth/equational_theories`),
   Birkhoff completeness holds with NO `[DecidableEq]` hypothesis and ZERO `Classical.choice`.

DOES NOT PROVE:
- Does NOT claim `Classical.choice` can be removed from `PhiAsSubst` for arbitrary `α` without
  `[DecidableEq α]` (on the contrary, proves it strictly requires at least `LEM`).
- Does NOT import Mathlib's `Set` directly; uses `Ctx α := MagmaLaw α → Prop`, which is
  definitionally identical to `Set (MagmaLaw α)`.
-/

universe u v w

namespace ETP499Boundary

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

def models {α : Type u} {β : Type v} (Γ : Ctx α) (E : MagmaLaw β) : Prop :=
  ∀ (G : Type) [Magma G], satisfiesSet G Γ → satisfies G E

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

/-! ### Part 1: Explicit Computable `DecidableEq (FreeMagma Bool)` (0 axioms) -/

def decEqBool : (a b : Bool) → Decidable (a = b)
  | false, false => isTrue rfl
  | false, true => isFalse (fun h => nomatch h)
  | true, false => isFalse (fun h => nomatch h)
  | true, true => isTrue rfl

def decEqFreeMagmaBool : (t u : FreeMagma Bool) → Decidable (t = u)
  | FreeMagma.Leaf a, FreeMagma.Leaf b =>
    match decEqBool a b with
    | isTrue h => isTrue (congrArg FreeMagma.Leaf h)
    | isFalse h => isFalse (fun heq => h (FreeMagma.Leaf.inj heq))
  | FreeMagma.Leaf _, FreeMagma.Fork _ _ => isFalse (fun h => nomatch h)
  | FreeMagma.Fork _ _, FreeMagma.Leaf _ => isFalse (fun h => nomatch h)
  | FreeMagma.Fork l₁ r₁, FreeMagma.Fork l₂ r₂ =>
    match decEqFreeMagmaBool l₁ l₂, decEqFreeMagmaBool r₁ r₂ with
    | isTrue hl, isTrue hr => isTrue (hl ▸ hr ▸ rfl)
    | isFalse hl, _ => isFalse (fun h => FreeMagma.Fork.injEq l₁ r₁ l₂ r₂ ▸ h |> fun p => hl p.1)
    | _, isFalse hr => isFalse (fun h => FreeMagma.Fork.injEq l₁ r₁ l₂ r₂ ▸ h |> fun p => hr p.2)

/-! ### Part 2: Exact Axiom Boundary — Lifting Without `[DecidableEq α]` Implies Full `LEM` -/

def trueFalseLaw : MagmaLaw Bool := Lf true ≃ Lf false

def ctxOfProp (P : Prop) : Ctx Bool := fun E => P ∧ E = trueFalseLaw

/-- Pure structural induction (0 axioms): any derivation under `ctxOfProp P` either equates
    syntactically identical terms or witnesses `P`. -/
theorem derive'_ctxOfProp_eq_or (P : Prop) {E : MagmaLaw Bool}
    (d : derive' (ctxOfProp P) E) : E.lhs = E.rhs ∨ P := by
  induction d with
  | SubstAx h _ => exact Or.inr h.1
  | Ref => exact Or.inl rfl
  | Sym _ ih =>
    cases ih with
    | inl h => exact Or.inl h.symm
    | inr hp => exact Or.inr hp
  | Trans _ _ ih₁ ih₂ =>
    cases ih₁ with
    | inl h1 =>
      cases ih₂ with
      | inl h2 => exact Or.inl (h1.trans h2)
      | inr hp => exact Or.inr hp
    | inr hp => exact Or.inr hp
  | Cong _ _ ih₁ ih₂ =>
    cases ih₁ with
    | inl h1 =>
      cases ih₂ with
      | inl h2 =>
        dsimp at h1 h2 ⊢
        cases h1; cases h2; exact Or.inl rfl
      | inr hp => exact Or.inr hp
    | inr hp => exact Or.inr hp

/-- In `FreeMagmaWithLaws Bool (ctxOfProp P)`, `[Lf true] = [Lf false]` iff `P`. -/
theorem embed_true_eq_false_iff (P : Prop) :
    embed (ctxOfProp P) (Lf true) = embed (ctxOfProp P) (Lf false) ↔ P := by
  constructor
  · intro heq
    have ⟨d⟩ : Nonempty (derive' (ctxOfProp P) (Lf true ≃ Lf false)) := Quotient.exact heq
    cases derive'_ctxOfProp_eq_or P d with
    | inl h => exact Bool.noConfusion (FreeMagma.Leaf.inj h)
    | inr hp => exact hp
  · intro hp
    have hmem : ctxOfProp P trueFalseLaw := ⟨hp, rfl⟩
    have hrel : RelOfLaws Bool (ctxOfProp P) (Lf true) (Lf false) :=
      Nonempty.intro (derive'.SubstAx hmem Lf)
    exact Quotient.sound hrel

/-- The 2-point lifting principle without `[DecidableEq α]`. -/
def LiftTwoPrinciple : Prop :=
  ∀ (α : Type) (β : Type) (Γ : Ctx β) (φ : α → FreeMagmaWithLaws β Γ) (a b : α),
    ∃ σ : α → FreeMagma β, φ a = embed Γ (σ a) ∧ φ b = embed Γ (σ b)

/-- Upstream `PhiAsSubst_aux` principle without `[DecidableEq α]`. -/
def PhiAsSubstPrinciple : Prop :=
  ∀ (α : Type) (β : Type) (Γ : Ctx β) (φ : α → FreeMagmaWithLaws β Γ),
    ∃ σ : α → FreeMagma β, ∀ x : α, φ x = embed Γ (σ x)

/-- Global quotient-section principle for every `FreeMagmaWithLaws β Γ`. -/
def QuotientSectionPrinciple : Prop :=
  ∀ (β : Type) (Γ : Ctx β),
    ∃ s : FreeMagmaWithLaws β Γ → FreeMagma β, ∀ q, embed Γ (s q) = q

/-- Exact Boundary Theorem 1: Even 2-variable lifting without `[DecidableEq α]`
    constructively implies full Law of Excluded Middle (`∀ P : Prop, P ∨ ¬ P`). -/
theorem liftTwo_implies_LEM (hLift : LiftTwoPrinciple) : ∀ P : Prop, P ∨ ¬ P := by
  intro P
  let Γ := ctxOfProp P
  let a : FreeMagmaWithLaws Bool Γ := embed Γ (Lf true)
  let b : FreeMagmaWithLaws Bool Γ := embed Γ (Lf false)
  have ⟨σ, ha, hb⟩ := hLift (FreeMagmaWithLaws Bool Γ) Bool Γ id a b
  cases decEqFreeMagmaBool (σ a) (σ b) with
  | isTrue hEq =>
    apply Or.inl
    have hab : a = b := Eq.trans ha (Eq.trans (congrArg (embed Γ) hEq) hb.symm)
    exact (embed_true_eq_false_iff P).mp hab
  | isFalse hNe =>
    apply Or.inr
    intro hp
    have hab : a = b := (embed_true_eq_false_iff P).mpr hp
    exact hNe (congrArg σ hab)

theorem phiAsSubst_implies_liftTwo (hPhi : PhiAsSubstPrinciple) : LiftTwoPrinciple := by
  intro α β Γ φ a b
  have ⟨σ, hσ⟩ := hPhi α β Γ φ
  exact ⟨σ, hσ a, hσ b⟩

/-- Exact Boundary Theorem 2: Upstream `PhiAsSubst_aux` without `[DecidableEq α]`
    constructively implies full Law of Excluded Middle. -/
theorem phiAsSubst_implies_LEM (hPhi : PhiAsSubstPrinciple) : ∀ P : Prop, P ∨ ¬ P :=
  liftTwo_implies_LEM (phiAsSubst_implies_liftTwo hPhi)

/-- Exact Boundary Theorem 3: Upstream `PhiAsSubst_aux` constructively yields a
    global section of `Quotient.mk` for every `FreeMagmaWithLaws β Γ`. -/
theorem phiAsSubst_implies_quotientSection (hPhi : PhiAsSubstPrinciple) : QuotientSectionPrinciple := by
  intro β Γ
  have ⟨s, hs⟩ := hPhi (FreeMagmaWithLaws β Γ) β Γ id
  exact ⟨s, fun q => (hs q).symm⟩

/-- Exact Boundary Theorem 4: Even a global quotient section on `FreeMagmaWithLaws`
    constructively implies full `LEM`. -/
theorem quotientSection_implies_LEM (hSec : QuotientSectionPrinciple) : ∀ P : Prop, P ∨ ¬ P := by
  intro P
  let Γ := ctxOfProp P
  let a : FreeMagmaWithLaws Bool Γ := embed Γ (Lf true)
  let b : FreeMagmaWithLaws Bool Γ := embed Γ (Lf false)
  have ⟨s, hs⟩ := hSec Bool Γ
  cases decEqFreeMagmaBool (s a) (s b) with
  | isTrue hEq =>
    apply Or.inl
    have hab : a = b := Eq.trans (hs a).symm (Eq.trans (congrArg (embed Γ) hEq) (hs b))
    exact (embed_true_eq_false_iff P).mp hab
  | isFalse hNe =>
    apply Or.inr
    intro hp
    have hab : a = b := (embed_true_eq_false_iff P).mpr hp
    exact hNe (congrArg s hab)

/-! ### Part 3: Constructive Converse with `[DecidableEq α]` & Canonical `Nat` Completeness -/

theorem liftTwo_of_decidableEq {α : Type u} {β : Type v} [DecidableEq α]
    (Γ : Ctx α) (φ : α → FreeMagmaWithLaws β Γ) (a b : α) :
    ∃ σ : α → FreeMagma β, φ a = embed Γ (σ a) ∧ φ b = embed Γ (σ b) := by
  have ⟨ta, hta⟩ := Quotient.exists_rep (φ a)
  have ⟨tb, htb⟩ := Quotient.exists_rep (φ b)
  refine ⟨fun x => if x = a then ta else tb, ?_, ?_⟩
  · simp; exact hta.symm
  · by_cases hba : b = a
    · subst hba; simp; exact hta.symm
    · simp [hba]; exact htb.symm

theorem liftOnList_Nat {β : Type v} (Γ : Ctx Nat) (φ : Nat → FreeMagmaWithLaws β Γ)
    (t₀ : FreeMagma β) :
    ∀ (L : List Nat), ∃ σ : Nat → FreeMagma β, ∀ x, x ∈ L → φ x = embed Γ (σ x)
  | [] => ⟨fun _ => t₀, fun _ h => nomatch h⟩
  | a :: rest => by
    have ⟨σ', hσ'⟩ := liftOnList_Nat Γ φ t₀ rest
    have ⟨ta, hta⟩ := Quotient.exists_rep (φ a)
    refine ⟨fun x => if x = a then ta else σ' x, fun x hx => ?_⟩
    by_cases hxa : x = a
    · subst hxa; simp; exact hta.symm
    · simp [hxa]
      cases hx with
      | head => exact absurd rfl hxa
      | tail _ hmem => exact hσ' x hmem

/-- Canonical `Nat`-indexed completeness (covers all 4,694 laws in `teorth/equational_theories`):
    NO `[DecidableEq]` hypothesis, ZERO `Classical.choice`, ZERO `LEM`. -/
theorem FreeMagmaWithLaws.isModel_Nat (β : Type v) (Γ : Ctx Nat) :
    satisfiesSet (FreeMagmaWithLaws β Γ) Γ := by
  intro E mem φ
  change E.lhs ⬝ φ = E.rhs ⬝ φ
  have ⟨t₀, _⟩ := Quotient.exists_rep (φ E.lhs.first)
  have ⟨σ, hσ⟩ := liftOnList_Nat Γ φ t₀ E.toList
  have hlhs : E.lhs ⬝ φ = E.lhs ⬝ (embed Γ ∘ σ) :=
    evalInMagma_congr_on_list E.lhs φ (embed Γ ∘ σ)
      (fun x hx => hσ x (List.mem_append_left _ hx))
  have hrhs : E.rhs ⬝ φ = E.rhs ⬝ (embed Γ ∘ σ) :=
    evalInMagma_congr_on_list E.rhs φ (embed Γ ∘ σ)
      (fun x hx => hσ x (List.mem_append_right _ hx))
  rw [hlhs, hrhs, FreeMagmaWithLaws.evalInMagmaIsQuot, FreeMagmaWithLaws.evalInMagmaIsQuot]
  exact Quotient.sound ⟨derive'.SubstAx mem σ⟩

theorem Completeness'_Nat_choiceFree {β : Type} {Γ : Ctx Nat} {E : MagmaLaw β}
    (h : models Γ E) : Nonempty (derive' Γ E) :=
  FreeMagmaWithLaws.isDerives (h (FreeMagmaWithLaws β Γ) (FreeMagmaWithLaws.isModel_Nat β Γ))

theorem Completeness_Nat_choiceFree {Γ : Ctx Nat} {E : MagmaLaw Nat}
    (h : models Γ E) : Nonempty (derive Γ E) :=
  match Completeness'_Nat_choiceFree h with
  | .intro d => .intro (derive_of_derive' d)

end ETP499Boundary

#print axioms ETP499Boundary.decEqFreeMagmaBool
#print axioms ETP499Boundary.derive'_ctxOfProp_eq_or
#print axioms ETP499Boundary.embed_true_eq_false_iff
#print axioms ETP499Boundary.liftTwo_implies_LEM
#print axioms ETP499Boundary.phiAsSubst_implies_LEM
#print axioms ETP499Boundary.phiAsSubst_implies_quotientSection
#print axioms ETP499Boundary.quotientSection_implies_LEM
#print axioms ETP499Boundary.liftTwo_of_decidableEq
#print axioms ETP499Boundary.FreeMagmaWithLaws.isModel_Nat
#print axioms ETP499Boundary.Completeness'_Nat_choiceFree
#print axioms ETP499Boundary.Completeness_Nat_choiceFree
