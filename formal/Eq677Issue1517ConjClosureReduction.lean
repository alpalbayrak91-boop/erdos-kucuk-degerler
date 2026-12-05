/-!
# Equation 677 -> Equation 255 under Left-Translation Commutativity & Conjugacy Closure
Target external issue: https://github.com/teorth/equational_theories/issues/1517

## What this file proves (Pure-Init Lean 4, zero Mathlib, zero sorry, zero decide)
1. `eq677_leftMul_faithful`: In any left-cancellative Equation 677 magma, `L_a = L_b -> a = b`.
2. `eq677_left_invariant_univ`: In any Equation 677 magma (finite or infinite, no cancellation),
   every nonempty `L`-invariant predicate holds on all of `G` (3-step transitivity).
3. `eq677_leftComm_implies_eq255`: If an Equation 677 magma has commuting left translations
   (`a ◇ (b ◇ z) = b ◇ (a ◇ z)`), then Equation 255 holds unconditionally (no finiteness or
   left-cancellation required).
4. `eq677_conj_unique`, `eq677_conj_idemp`, `eq677_conj_ldist`: Under `Equation677` and
   `LeftCancel`, the conjugation law `L_c ∘ L_a = L_a ∘ L_b` uniquely determines `c = a ▷ b`
   and satisfies the quandle axioms `a ▷ a = a` and `a ▷ (b ▷ d) = (a ▷ b) ▷ (a ▷ d)`.
5. `eq677_conj_one_fixer_implies_eq255`, `eq677_conj_one_eq255_implies_all_eq255`,
   `eq677_conj_one_rightSurj_implies_eq255`: Under `Equation677 + LeftCancel + ConjClosed`,
   global `Equation255` follows from the existence of even a single fixer, a single point
   satisfying Equation 255, or a single point with surjective right multiplication.

## What this file does NOT prove
- It does NOT prove the non-abelian finite fixed-point existence step
  (`Finite G -> Equation677 G -> ConjClosed G -> exists x, HasFixer x`) when `a ▷ b != b`.
- It does NOT resolve the unrestricted open finite implication `Equation677 -> Equation255`.
-/

namespace Eq677Issue1517

class Magma (G : Type u) where
  op : G → G → G

infixl:65 " ◇ " => Magma.op

/-- Equation 677 from teorth/equational_theories (Eqns1_999.lean). -/
def Equation677 (G : Type u) [Magma G] : Prop :=
  ∀ x y : G, x = y ◇ (x ◇ ((y ◇ x) ◇ y))

/-- Equation 255 from teorth/equational_theories (Eqns1_999.lean). -/
def Equation255 (G : Type u) [Magma G] : Prop :=
  ∀ x : G, x = ((x ◇ x) ◇ x) ◇ x

/-- Left cancellation (automatic on finite Equation 677 magmas). -/
def LeftCancel (G : Type u) [Magma G] : Prop :=
  ∀ y a b : G, y ◇ a = y ◇ b → a = b

/-- Commuting left translations (the trivial-quandle case of Issue #1517). -/
def LeftComm (G : Type u) [Magma G] : Prop :=
  ∀ a b z : G, a ◇ (b ◇ z) = b ◇ (a ◇ z)

/-- Left-translation conjugacy closure: `L_c ∘ L_a = L_a ∘ L_b` (equivalently `L_c = L_a ∘ L_b ∘ L_a⁻¹`). -/
def ConjClosed (G : Type u) [Magma G] : Prop :=
  ∀ a b : G, ∃ c : G, ∀ z : G, c ◇ (a ◇ z) = a ◇ (b ◇ z)

/-- Predicate that `x` has a left fixer `y ◇ x = x`. -/
def HasFixer {G : Type u} [Magma G] (x : G) : Prop :=
  ∃ y : G, y ◇ x = x

variable {G : Type u} [Magma G]

theorem eq677_leftMul_surj (h : Equation677 G) (y x : G) :
    ∃ z : G, y ◇ z = x :=
  ⟨x ◇ ((y ◇ x) ◇ y), (h x y).symm⟩

theorem eq677_leftInv_formula (h : Equation677 G) (x y : G) :
    y ◇ (x ◇ ((y ◇ x) ◇ y)) = x :=
  (h x y).symm

/-- Faithfulness of left translations: `L_a = L_b -> a = b` in any left-cancellative E677 magma. -/
theorem eq677_leftMul_faithful (h : Equation677 G) (hlc : LeftCancel G)
    {a b : G} (hab : ∀ z : G, a ◇ z = b ◇ z) : a = b := by
  have h1 : a ◇ (a ◇ ((a ◇ a) ◇ a)) = a := eq677_leftInv_formula h a a
  have h2 : b ◇ (a ◇ ((b ◇ a) ◇ b)) = a := eq677_leftInv_formula h a b
  have h3 : a ◇ (a ◇ ((b ◇ a) ◇ b)) = a := by
    rw [hab (a ◇ ((b ◇ a) ◇ b))]
    exact h2
  have h4 : a ◇ ((a ◇ a) ◇ a) = a ◇ ((b ◇ a) ◇ b) := hlc a _ _ (h1.trans h3.symm)
  have h5 : (a ◇ a) ◇ a = (b ◇ a) ◇ b := hlc a _ _ h4
  have hba : a ◇ a = b ◇ a := hab a
  rw [← hba] at h5
  exact hlc (a ◇ a) a b h5

/-- 3-step transitivity: every nonempty `L`-invariant subset of an E677 magma is all of `G`. -/
theorem eq677_left_invariant_univ (h : Equation677 G) {P : G → Prop}
    (hinv : ∀ a u : G, P u → P (a ◇ u)) {x : G} (hx : P x) (y : G) : P y := by
  have h1 : P ((x ◇ y) ◇ x) := hinv (x ◇ y) x hx
  have h2 : P (y ◇ ((x ◇ y) ◇ x)) := hinv y ((x ◇ y) ◇ x) h1
  have h3 : P (x ◇ (y ◇ ((x ◇ y) ◇ x))) := hinv x (y ◇ ((x ◇ y) ◇ x)) h2
  rw [← h y x] at h3
  exact h3

/-- Fixer uniqueness: `y ◇ x = x -> y = (x ◇ x) ◇ x`. -/
theorem eq677_fixer_unique (h : Equation677 G) (hlc : LeftCancel G)
    {x y : G} (hfix : y ◇ x = x) : y = (x ◇ x) ◇ x := by
  have hinv : y ◇ (x ◇ (x ◇ y)) = x := by
    have h0 := eq677_leftInv_formula h x y
    rw [hfix] at h0
    exact h0
  have hxy : x = x ◇ (x ◇ y) := by
    apply hlc y
    rw [hfix, hinv]
  exact hlc x _ _ (hlc x _ _ (hxy.symm.trans (h x x)))

/-- Existence of a fixer at `x` implies Equation 255 at `x`. -/
theorem eq255_from_fixer_exists (h : Equation677 G) (hlc : LeftCancel G)
    {x : G} (hfix : HasFixer x) : x = ((x ◇ x) ◇ x) ◇ x := by
  rcases hfix with ⟨y, hy⟩
  have hyeq : y = (x ◇ x) ◇ x := eq677_fixer_unique h hlc hy
  rw [← hyeq]
  exact hy.symm

/-- Key square identity under commuting left translations (no finiteness, no cancellation). -/
theorem eq677_leftComm_square_identity (h : Equation677 G) (hcomm : LeftComm G) (x : G) :
    x = (x ◇ x) ◇ (x ◇ (x ◇ x)) := by
  have h0 : x = x ◇ (x ◇ ((x ◇ x) ◇ x)) := h x x
  rw [hcomm x (x ◇ x) x] at h0
  rw [hcomm x (x ◇ x) (x ◇ x)] at h0
  exact h0

/-- Unconditional finiteness-free proof: `Equation677 + LeftComm -> Equation255`. -/
theorem eq677_leftComm_implies_eq255 (h : Equation677 G) (hcomm : LeftComm G) :
    Equation255 G := by
  intro x
  have h1 : x = (x ◇ x) ◇ (x ◇ (((x ◇ x) ◇ x) ◇ (x ◇ x))) := h x (x ◇ x)
  rw [hcomm x ((x ◇ x) ◇ x) (x ◇ x)] at h1
  rw [hcomm (x ◇ x) ((x ◇ x) ◇ x) (x ◇ (x ◇ x))] at h1
  rw [← eq677_leftComm_square_identity h hcomm x] at h1
  exact h1

/-- Conjugacy witness uniqueness: `L_c ∘ L_a = L_a ∘ L_b` determines `c` uniquely. -/
theorem eq677_conj_unique (h : Equation677 G) (hlc : LeftCancel G)
    {a b c₁ c₂ : G}
    (hc₁ : ∀ z : G, c₁ ◇ (a ◇ z) = a ◇ (b ◇ z))
    (hc₂ : ∀ z : G, c₂ ◇ (a ◇ z) = a ◇ (b ◇ z)) : c₁ = c₂ := by
  apply eq677_leftMul_faithful h hlc
  intro w
  rcases eq677_leftMul_surj h a w with ⟨z, hz⟩
  rw [← hz, hc₁ z, hc₂ z]

/-- Quandle idempotence: `a ▷ a = a`. -/
theorem eq677_conj_idemp (h : Equation677 G) (hlc : LeftCancel G)
    {a c : G} (hc : ∀ z : G, c ◇ (a ◇ z) = a ◇ (a ◇ z)) : c = a :=
  eq677_conj_unique h hlc hc (fun _ => rfl)

/-- Quandle left self-distributivity: `a ▷ (b ▷ d) = (a ▷ b) ▷ (a ▷ d)`. -/
theorem eq677_conj_ldist (h : Equation677 G) (hlc : LeftCancel G)
    {a b d c_ab c_ad c_bd c_lhs c_rhs : G}
    (hab : ∀ z : G, c_ab ◇ (a ◇ z) = a ◇ (b ◇ z))
    (had : ∀ z : G, c_ad ◇ (a ◇ z) = a ◇ (d ◇ z))
    (hbd : ∀ z : G, c_bd ◇ (b ◇ z) = b ◇ (d ◇ z))
    (hlhs : ∀ z : G, c_lhs ◇ (a ◇ z) = a ◇ (c_bd ◇ z))
    (hrhs : ∀ z : G, c_rhs ◇ (c_ab ◇ z) = c_ab ◇ (c_ad ◇ z)) :
    c_lhs = c_rhs := by
  apply eq677_leftMul_faithful h hlc
  intro w
  rcases eq677_leftMul_surj h a w with ⟨u, hu⟩
  rcases eq677_leftMul_surj h b u with ⟨z, hz⟩
  rw [← hu, ← hz]
  have h1 : c_lhs ◇ (a ◇ (b ◇ z)) = a ◇ (b ◇ (d ◇ z)) := by
    rw [hlhs (b ◇ z), hbd z]
  have h2 : c_rhs ◇ (a ◇ (b ◇ z)) = a ◇ (b ◇ (d ◇ z)) := by
    rw [← hab z, hrhs (a ◇ z), had z, hab (d ◇ z)]
  exact h1.trans h2.symm

/-- Conjugacy closure preserves `HasFixer` along every left translation. -/
theorem eq677_conj_hasFixer_invariant (hconj : ConjClosed G)
    {x : G} (hx : HasFixer x) (a : G) : HasFixer (a ◇ x) := by
  rcases hx with ⟨b, hb⟩
  rcases hconj a b with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [hc x, hb]

/-- Under `E677 + LeftCancel + ConjClosed`, a single fixer implies global Equation 255. -/
theorem eq677_conj_one_fixer_implies_eq255 (h : Equation677 G) (hlc : LeftCancel G)
    (hconj : ConjClosed G) (hex : ∃ x₀ : G, HasFixer x₀) : Equation255 G := by
  rcases hex with ⟨x₀, hx₀⟩
  intro y
  have hy : HasFixer y :=
    eq677_left_invariant_univ (P := HasFixer) h
      (fun a u hu => eq677_conj_hasFixer_invariant hconj hu a) hx₀ y
  exact eq255_from_fixer_exists h hlc hy

/-- Under `E677 + LeftCancel + ConjClosed`, Equation 255 at a single point implies global Equation 255. -/
theorem eq677_conj_one_eq255_implies_all_eq255 (h : Equation677 G) (hlc : LeftCancel G)
    (hconj : ConjClosed G) (hex : ∃ x₀ : G, x₀ = ((x₀ ◇ x₀) ◇ x₀) ◇ x₀) : Equation255 G := by
  rcases hex with ⟨x₀, hx₀⟩
  exact eq677_conj_one_fixer_implies_eq255 h hlc hconj ⟨x₀, ⟨(x₀ ◇ x₀) ◇ x₀, hx₀.symm⟩⟩

/-- Under `E677 + LeftCancel + ConjClosed`, surjective right multiplication at one point implies global Equation 255. -/
theorem eq677_conj_one_rightSurj_implies_eq255 (h : Equation677 G) (hlc : LeftCancel G)
    (hconj : ConjClosed G) (hex : ∃ x₀ : G, ∀ y : G, ∃ a : G, a ◇ x₀ = y) : Equation255 G := by
  rcases hex with ⟨x₀, hsurj⟩
  exact eq677_conj_one_fixer_implies_eq255 h hlc hconj ⟨x₀, hsurj x₀⟩

#print axioms eq677_leftMul_surj
#print axioms eq677_leftMul_faithful
#print axioms eq677_left_invariant_univ
#print axioms eq677_fixer_unique
#print axioms eq255_from_fixer_exists
#print axioms eq677_leftComm_square_identity
#print axioms eq677_leftComm_implies_eq255
#print axioms eq677_conj_unique
#print axioms eq677_conj_idemp
#print axioms eq677_conj_ldist
#print axioms eq677_conj_hasFixer_invariant
#print axioms eq677_conj_one_fixer_implies_eq255
#print axioms eq677_conj_one_eq255_implies_all_eq255
#print axioms eq677_conj_one_rightSurj_implies_eq255

end Eq677Issue1517
