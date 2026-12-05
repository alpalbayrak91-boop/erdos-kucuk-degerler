/-!
# Eq21866AustinLawPR1536Soundness

Target: teorth/equational_theories PR #1536 (order-five Austin-law dual pairs:
21714/24200, 21864/24199, 21865/24197, 21866/24201).

What this file proves (universally, Pure-Init Lean 4, zero sorry, zero Classical.choice):
1. Exact literal definitions of all 8 order-five equations (4 primal + 4 dual) and
   exact duality equivalences under opDual a b := op b a.
2. Universal specialization chain: Eq21866 implies Eq21714, Eq21864, Eq21865 (and duals).
3. Pair-map left-inverse theorem: for D a t := op a (op a t), pairF (a,b) := (D a b, D b a),
   pairG (u,v) := (op v u, op u v), Eq21866 implies pairG (pairF (a, b)) = (a, b) and pairF is injective.
4. Universal directed-path rigidity triviality theorem: any binary relation R with
   outgoing edges, edge subdivision, length-3 walk existence, and unique first
   intermediate vertex on length-3 walks forces all elements to be equal.
5. Right-projection triviality for Eq21864 and Eq21865.

What this file does NOT prove:
- The derivation of the four rigidity hypotheses from bijectivity of pairF on finite magmas
  (externalized in Zenodo 10.5281/zenodo.24294129).
- The countably infinite binary-tree model construction (Zenodo 10.5281/zenodo.24310726).
-/

namespace Eq21866PR1536

def opDual {α : Type} (op : α → α → α) : α → α → α := fun a b => op b a

def Eq21714 {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op y (op y x)) (op x (op x z))

def Eq24200 {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op (op y x) x) (op (op x z) z)

def Eq21864 {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op y (op z x)) (op x (op x y))

def Eq24199 {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op (op y x) x) (op (op x z) y)

def Eq21865 {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op y (op z x)) (op x (op x z))

def Eq24197 {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op (op y x) x) (op (op x y) z)

def Eq21866 {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z w : α, x = op (op y (op z x)) (op x (op x w))

def Eq24201 {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z w : α, x = op (op (op y x) x) (op (op x z) w)

theorem eq21714_dual_iff_eq24200 {α : Type} (op : α → α → α) :
    Eq21714 (opDual op) ↔ Eq24200 op := by
  constructor
  · intro h x y z
    exact h x z y
  · intro h x y z
    exact h x z y

theorem eq21864_dual_iff_eq24199 {α : Type} (op : α → α → α) :
    Eq21864 (opDual op) ↔ Eq24199 op := by
  constructor
  · intro h x y z
    exact h x y z
  · intro h x y z
    exact h x y z

theorem eq21865_dual_iff_eq24197 {α : Type} (op : α → α → α) :
    Eq21865 (opDual op) ↔ Eq24197 op := by
  constructor
  · intro h x y z
    exact h x z y
  · intro h x y z
    exact h x z y

theorem eq21866_dual_iff_eq24201 {α : Type} (op : α → α → α) :
    Eq21866 (opDual op) ↔ Eq24201 op := by
  constructor
  · intro h x y z w
    exact h x w z y
  · intro h x y z w
    exact h x w z y

theorem eq21866_implies_eq21714 {α : Type} {op : α → α → α} (h : Eq21866 op) : Eq21714 op :=
  fun x y z => h x y y z

theorem eq21866_implies_eq21864 {α : Type} {op : α → α → α} (h : Eq21866 op) : Eq21864 op :=
  fun x y z => h x y z y

theorem eq21866_implies_eq21865 {α : Type} {op : α → α → α} (h : Eq21866 op) : Eq21865 op :=
  fun x y z => h x y z z

theorem eq24201_implies_eq24200 {α : Type} {op : α → α → α} (h : Eq24201 op) : Eq24200 op :=
  fun x y z => h x y z z

theorem eq24201_implies_eq24199 {α : Type} {op : α → α → α} (h : Eq24201 op) : Eq24199 op :=
  fun x y z => h x y z y

theorem eq24201_implies_eq24197 {α : Type} {op : α → α → α} (h : Eq24201 op) : Eq24197 op :=
  fun x y z => h x y y z

def D {α : Type} (op : α → α → α) (a t : α) : α := op a (op a t)

def pairF {α : Type} (op : α → α → α) (p : α × α) : α × α :=
  (D op p.1 p.2, D op p.2 p.1)

def pairG {α : Type} (op : α → α → α) (p : α × α) : α × α :=
  (op p.2 p.1, op p.1 p.2)

theorem eq21866_pairG_comp_pairF {α : Type} {op : α → α → α} (h : Eq21866 op) (p : α × α) :
    pairG op (pairF op p) = p := by
  cases p with
  | mk a b =>
    simp only [pairG, pairF, D]
    have h1 : a = op (op b (op b a)) (op a (op a b)) := h a b b b
    have h2 : b = op (op a (op a b)) (op b (op b a)) := h b a a a
    exact Prod.ext h1.symm h2.symm

theorem eq21714_pairG_comp_pairF {α : Type} {op : α → α → α} (h : Eq21714 op) (p : α × α) :
    pairG op (pairF op p) = p := by
  cases p with
  | mk a b =>
    simp only [pairG, pairF, D]
    have h1 : a = op (op b (op b a)) (op a (op a b)) := h a b b
    have h2 : b = op (op a (op a b)) (op b (op b a)) := h b a a
    exact Prod.ext h1.symm h2.symm

theorem eq21866_pairF_injective {α : Type} {op : α → α → α} (h : Eq21866 op) :
    ∀ p q : α × α, pairF op p = pairF op q → p = q := by
  intro p q hpq
  calc
    p = pairG op (pairF op p) := (eq21866_pairG_comp_pairF h p).symm
    _ = pairG op (pairF op q) := congrArg (pairG op) hpq
    _ = q := eq21866_pairG_comp_pairF h q

theorem rigidity_refl {α : Type} (R : α → α → Prop)
    (h_out : ∀ a, ∃ b, R a b)
    (h_sub : ∀ a b, R a b → ∃ c, R a c ∧ R c b)
    (h_w3 : ∀ a b, ∃ c d, R a c ∧ R c d ∧ R d b)
    (h_uniq : ∀ a b c1 d1 c2 d2,
      R a c1 → R c1 d1 → R d1 b → R a c2 → R c2 d2 → R d2 b → c1 = c2) :
    ∀ u : α, R u u := by
  intro u
  rcases h_w3 u u with ⟨c0, a, _, _, hau⟩
  rcases h_out u with ⟨d, hud⟩
  rcases h_sub a u hau with ⟨x, hax, hxu⟩
  rcases h_sub u d hud with ⟨y, huy, hyd⟩
  have hxu_eq : x = u := h_uniq a d x u u y hax hxu hud hau huy hyd
  rw [hxu_eq] at hxu
  exact hxu

theorem rigidity_implies_trivial {α : Type} (R : α → α → Prop)
    (h_out : ∀ a, ∃ b, R a b)
    (h_sub : ∀ a b, R a b → ∃ c, R a c ∧ R c b)
    (h_w3 : ∀ a b, ∃ c d, R a c ∧ R c d ∧ R d b)
    (h_uniq : ∀ a b c1 d1 c2 d2,
      R a c1 → R c1 d1 → R d1 b → R a c2 → R c2 d2 → R d2 b → c1 = c2) :
    ∀ a b : α, a = b := by
  have hrefl := rigidity_refl R h_out h_sub h_w3 h_uniq
  intro a b
  rcases h_w3 a b with ⟨c, d, hac, hcd, hdb⟩
  have hac_eq : a = c :=
    h_uniq a d a c c d (hrefl a) hac hcd hac hcd (hrefl d)
  have had : R a d := by rw [hac_eq]; exact hcd
  have had_eq : a = d :=
    h_uniq a b a d d b (hrefl a) had hdb had hdb (hrefl b)
  have hab : R a b := by rw [had_eq]; exact hdb
  exact h_uniq a b a b b b (hrefl a) hab (hrefl b) hab (hrefl b) (hrefl b)

theorem eq21864_right_proj_trivial {α : Type} {op : α → α → α}
    (h : Eq21864 op) (hrp : ∀ a b, op a b = b) : ∀ x y : α, x = y := by
  intro x y
  have hx := h x y x
  simp only [hrp] at hx
  exact hx

theorem eq21865_right_proj_trivial {α : Type} {op : α → α → α}
    (h : Eq21865 op) (hrp : ∀ a b, op a b = b) : ∀ x z : α, x = z := by
  intro x z
  have hx := h x x z
  simp only [hrp] at hx
  exact hx

end Eq21866PR1536

#print axioms Eq21866PR1536.eq21866_dual_iff_eq24201
#print axioms Eq21866PR1536.eq21866_pairG_comp_pairF
#print axioms Eq21866PR1536.eq21866_pairF_injective
#print axioms Eq21866PR1536.rigidity_implies_trivial
#print axioms Eq21866PR1536.eq21864_right_proj_trivial
#print axioms Eq21866PR1536.eq21865_right_proj_trivial
