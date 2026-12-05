/-!
# Kourovka120UniformNormalityPR9299Soundness

Target: google-deepmind/formal-conjectures PR #9299 (FormalConjectures/Kourovka/1_20.lean):
preserving normality across uniformly definable classes under subgroup-lattice order isomorphisms.

What this file proves (universally, Pure-Init Lean 4, zero sorry, zero Classical.choice on main theorems):
1. First-order order-language formulas (OrderFormula) and satisfaction (eval).
2. Universal preservation theorem eval_orderIso_iff: every first-order order formula is
   preserved and reflected by every order isomorphism e : OrderIso le1 le2.
3. Exact Pure-Init counterparts of PR #9299 theorems:
   - normal_iff_of_definesNormal
   - normal_iff_of_uniformlyNormalDefinable
   - normal_iff_of_orderIso
4. General obstruction theorems:
   - not_uniformlyNormalDefinable_of_orderIso_witness
   - not_normalDefinable_of_auto_witness
5. Concrete finite M_4 diamond lattice obstruction (modeling L(C_3 x C_3) vs L(S_3)):
   proves both non-uniform definability across {C_3 x C_3, S_3} and non-definability in S_3.

What this file does NOT prove:
- The Mathlib group-theoretic identification of Subgroup (C_3 x C_3) and Subgroup S_3
  with the abstract M_4 diamond poset (verified independently in Python).
-/

namespace Kourovka120PR9299

inductive OrderFormula : Nat → Type where
  | eq : {n : Nat} → Fin n → Fin n → OrderFormula n
  | le : {n : Nat} → Fin n → Fin n → OrderFormula n
  | bot : {n : Nat} → OrderFormula n
  | imp : {n : Nat} → OrderFormula n → OrderFormula n → OrderFormula n
  | all : {n : Nat} → OrderFormula (n + 1) → OrderFormula n

def snocEnv {α : Type} {n : Nat} (env : Fin n → α) (x : α) : Fin (n + 1) → α :=
  fun i =>
    if h : i.val < n then env ⟨i.val, h⟩ else x

def OrderFormula.eval {α : Type} (leR : α → α → Prop) : {n : Nat} → OrderFormula n → (Fin n → α) → Prop
  | _, .eq i j, env => env i = env j
  | _, .le i j, env => leR (env i) (env j)
  | _, .bot, _ => False
  | _, .imp φ ψ, env => φ.eval leR env → ψ.eval leR env
  | _, .all φ, env => ∀ x : α, φ.eval leR (snocEnv env x)

structure OrderIso {α β : Type} (le1 : α → α → Prop) (le2 : β → β → Prop) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_le_iff : ∀ a b, le2 (toFun a) (toFun b) ↔ le1 a b

theorem OrderIso.injective {α β : Type} {le1 : α → α → Prop} {le2 : β → β → Prop}
    (e : OrderIso le1 le2) {a1 a2 : α} (h : e.toFun a1 = e.toFun a2) : a1 = a2 := by
  have h' := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at h'
  exact h'

theorem snocEnv_comp {α β : Type} {n : Nat} (f : α → β) (env : Fin n → α) (x : α) :
    (fun i => f (snocEnv env x i)) = snocEnv (fun i => f (env i)) (f x) := by
  funext i
  simp only [snocEnv]
  split <;> rfl

theorem eval_orderIso_iff {α β : Type} {le1 : α → α → Prop} {le2 : β → β → Prop}
    (e : OrderIso le1 le2) : ∀ {n : Nat} (φ : OrderFormula n) (env : Fin n → α),
    φ.eval le2 (fun i => e.toFun (env i)) ↔ φ.eval le1 env
  | _, .eq i j, env => by
    constructor
    · exact e.injective
    · intro h; exact congrArg e.toFun h
  | _, .le i j, env => e.map_le_iff (env i) (env j)
  | _, .bot, _ => Iff.rfl
  | _, .imp φ ψ, env => by
    have ih1 := eval_orderIso_iff e φ env
    have ih2 := eval_orderIso_iff e ψ env
    constructor
    · intro h h1; exact ih2.mp (h (ih1.mpr h1))
    · intro h h1; exact ih2.mpr (h (ih1.mp h1))
  | _, .all φ, env => by
    constructor
    · intro h x
      have h' := h (e.toFun x)
      rw [← snocEnv_comp e.toFun env x] at h'
      exact (eval_orderIso_iff e φ (snocEnv env x)).mp h'
    · intro h y
      have hx := h (e.invFun y)
      have h' := (eval_orderIso_iff e φ (snocEnv env (e.invFun y))).mpr hx
      rw [snocEnv_comp e.toFun env (e.invFun y), e.right_inv y] at h'
      exact h'

def DefinesNormal {α : Type} (leR : α → α → Prop) (isNorm : α → Prop) (φ : OrderFormula 1) : Prop :=
  ∀ x : α, φ.eval leR (fun _ => x) ↔ isNorm x

def IsNormalDefinable {α : Type} (leR : α → α → Prop) (isNorm : α → Prop) : Prop :=
  ∃ φ : OrderFormula 1, DefinesNormal leR isNorm φ

structure LatticeSystem where
  Carrier : Type
  leR : Carrier → Carrier → Prop
  isNorm : Carrier → Prop

def IsUniformlyNormalDefinable (C : LatticeSystem → Prop) : Prop :=
  ∃ φ : OrderFormula 1, ∀ S : LatticeSystem, C S → DefinesNormal S.leR S.isNorm φ

theorem normal_iff_of_definesNormal {α β : Type}
    {le1 : α → α → Prop} {isNorm1 : α → Prop}
    {le2 : β → β → Prop} {isNorm2 : β → Prop}
    {φ : OrderFormula 1}
    (h1 : DefinesNormal le1 isNorm1 φ) (h2 : DefinesNormal le2 isNorm2 φ)
    (e : OrderIso le1 le2) (x : α) :
    isNorm2 (e.toFun x) ↔ isNorm1 x := by
  have hev := eval_orderIso_iff e φ (fun _ => x)
  exact (h2 (e.toFun x)).symm.trans (hev.trans (h1 x))

theorem normal_iff_of_uniformlyNormalDefinable {C : LatticeSystem → Prop}
    (hC : IsUniformlyNormalDefinable C) {S1 S2 : LatticeSystem}
    (h1 : C S1) (h2 : C S2) (e : OrderIso S1.leR S2.leR) (x : S1.Carrier) :
    S2.isNorm (e.toFun x) ↔ S1.isNorm x := by
  rcases hC with ⟨φ, hφ⟩
  exact normal_iff_of_definesNormal (hφ S1 h1) (hφ S2 h2) e x

theorem normal_iff_of_orderIso {α : Type} {leR : α → α → Prop} {isNorm : α → Prop}
    (h : IsNormalDefinable leR isNorm) (e : OrderIso leR leR) (x : α) :
    isNorm (e.toFun x) ↔ isNorm x := by
  rcases h with ⟨φ, hφ⟩
  exact normal_iff_of_definesNormal hφ hφ e x

theorem not_uniformlyNormalDefinable_of_orderIso_witness {C : LatticeSystem → Prop}
    {S1 S2 : LatticeSystem} (h1 : C S1) (h2 : C S2)
    (e : OrderIso S1.leR S2.leR) (x : S1.Carrier)
    (hn1 : S1.isNorm x) (hn2 : ¬ S2.isNorm (e.toFun x)) :
    ¬ IsUniformlyNormalDefinable C := by
  intro hC
  exact hn2 ((normal_iff_of_uniformlyNormalDefinable hC h1 h2 e x).mpr hn1)

theorem not_normalDefinable_of_auto_witness {α : Type}
    {leR : α → α → Prop} {isNorm : α → Prop}
    (e : OrderIso leR leR) (x : α)
    (hn : isNorm x) (hnn : ¬ isNorm (e.toFun x)) :
    ¬ IsNormalDefinable leR isNorm := by
  intro h
  exact hnn ((normal_iff_of_orderIso h e x).mpr hn)

-- Concrete M_4 diamond lattice: bot, four atoms a1..a4, top (models L(C_3 x C_3) and L(S_3))
inductive M4Elem where
  | bot | a1 | a2 | a3 | a4 | top

def M4Le (a b : M4Elem) : Prop :=
  a = .bot ∨ b = .top ∨ a = b

def C3xC3Normal (_ : M4Elem) : Prop := True

def S3Normal : M4Elem → Prop
  | .bot | .a1 | .top => True
  | .a2 | .a3 | .a4 => False

def sysC3xC3 : LatticeSystem := ⟨M4Elem, M4Le, C3xC3Normal⟩
def sysS3 : LatticeSystem := ⟨M4Elem, M4Le, S3Normal⟩

def m4IdIso : OrderIso M4Le M4Le where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_le_iff := fun _ _ => Iff.rfl

theorem not_uniformlyNormalDefinable_C3xC3_S3 (C : LatticeSystem → Prop)
    (hC1 : C sysC3xC3) (hC2 : C sysS3) :
    ¬ IsUniformlyNormalDefinable C :=
  not_uniformlyNormalDefinable_of_orderIso_witness hC1 hC2 m4IdIso .a2 trivial (fun h => h)

def swap12 : M4Elem → M4Elem
  | .a1 => .a2
  | .a2 => .a1
  | x => x

theorem swap12_involutive (a : M4Elem) : swap12 (swap12 a) = a := by
  cases a <;> rfl

theorem swap12_eq_bot (a : M4Elem) : swap12 a = .bot ↔ a = .bot := by
  cases a <;> constructor <;> intro h <;> cases h <;> rfl

theorem swap12_eq_top (a : M4Elem) : swap12 a = .top ↔ a = .top := by
  cases a <;> constructor <;> intro h <;> cases h <;> rfl

theorem swap12_eq_iff (a b : M4Elem) : swap12 a = swap12 b ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg swap12 h
    rw [swap12_involutive, swap12_involutive] at h'
    exact h'
  · intro h; rw [h]

theorem swap12_preserves_M4Le (a b : M4Elem) : M4Le (swap12 a) (swap12 b) ↔ M4Le a b := by
  simp only [M4Le, swap12_eq_bot, swap12_eq_top, swap12_eq_iff]

def m4Swap12Iso : OrderIso M4Le M4Le where
  toFun := swap12
  invFun := swap12
  left_inv := swap12_involutive
  right_inv := swap12_involutive
  map_le_iff := swap12_preserves_M4Le

theorem not_normalDefinable_S3 : ¬ IsNormalDefinable M4Le S3Normal :=
  not_normalDefinable_of_auto_witness m4Swap12Iso .a1 trivial (fun h => h)

end Kourovka120PR9299

#print axioms Kourovka120PR9299.eval_orderIso_iff
#print axioms Kourovka120PR9299.normal_iff_of_definesNormal
#print axioms Kourovka120PR9299.normal_iff_of_uniformlyNormalDefinable
#print axioms Kourovka120PR9299.not_uniformlyNormalDefinable_C3xC3_S3
#print axioms Kourovka120PR9299.not_normalDefinable_S3
