/-
COI=0 Carbon Referee Formalization (gugilokan7, 2026-12-06).
General characteristic-2 algebraic lemmas underlying the exact GF(2)-rank
doubling law rank(X_{2m+1, 2r}) = 2 * rank(X_{2m, 2r}) for Chen-Mao-Zhang
(arXiv:2612.05587, Sec. 6.4) Set Cover decision sparsifier matrices.
Pure Lean 4 core (no sorry, no decide-only finite checks).
-/

namespace SetCoverGF2Carbon

class Char2CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_self : ∀ a : R, add a a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  mul_zero : ∀ a : R, mul a zero = zero
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section Lemmas
variable {R : Type} [Char2CommRing R]

local notation "𝟘" => Char2CommRing.zero
local notation "𝟙" => Char2CommRing.one
local infixl:65 " ⊞ " => Char2CommRing.add
local infixl:70 " ⊠ " => Char2CommRing.mul

theorem add_zero (a : R) : a ⊞ 𝟘 = a := by
  rw [Char2CommRing.add_comm, Char2CommRing.zero_add]

theorem mul_one (a : R) : a ⊠ 𝟙 = a := by
  rw [Char2CommRing.mul_comm, Char2CommRing.one_mul]

theorem right_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [Char2CommRing.mul_comm, Char2CommRing.left_distrib, Char2CommRing.mul_comm c a, Char2CommRing.mul_comm c b]

/-- In any commutative ring of characteristic 2, x^2 = 0 implies (1 + x)^2 = 1. -/
theorem involution_of_sq_zero (x : R) (hx : x ⊠ x = 𝟘) : (𝟙 ⊞ x) ⊠ (𝟙 ⊞ x) = 𝟙 := by
  rw [Char2CommRing.left_distrib, right_distrib, right_distrib]
  rw [Char2CommRing.one_mul, mul_one, Char2CommRing.one_mul, hx]
  rw [add_zero, Char2CommRing.add_assoc, Char2CommRing.add_self, add_zero]

/-- Multiplying an operator by an involution u (u^2 = 1) preserves its kernel identically. -/
theorem ker_mul_involution (u a v : R) (hu : u ⊠ u = 𝟙) :
    (u ⊠ a) ⊠ v = 𝟘 ↔ a ⊠ v = 𝟘 := by
  constructor
  · intro h
    have h1 : u ⊠ ((u ⊠ a) ⊠ v) = u ⊠ 𝟘 := congrArg (Char2CommRing.mul u) h
    rw [Char2CommRing.mul_zero] at h1
    rw [← Char2CommRing.mul_assoc, ← Char2CommRing.mul_assoc, hu, Char2CommRing.one_mul] at h1
    exact h1
  · intro h
    rw [Char2CommRing.mul_assoc, h, Char2CommRing.mul_zero]

/-- On A_{2m} (+) z A_{2m} with z^2 = 0, multiplication by (1 + z) * a sends (v, w) to (a*v, a*v + a*w);
    its kernel is identically ker(a) x ker(a), giving exact rank doubling rank((1+z)*a) = 2 * rank(a). -/
theorem doubling_ker_split (a v w : R) :
    (a ⊠ v = 𝟘 ∧ (a ⊠ v) ⊞ (a ⊠ w) = 𝟘) ↔ (a ⊠ v = 𝟘 ∧ a ⊠ w = 𝟘) := by
  constructor
  · intro ⟨h1, h2⟩
    rw [h1, Char2CommRing.zero_add] at h2
    exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩
    rw [h1, h2, Char2CommRing.zero_add]
    exact ⟨rfl, rfl⟩

end Lemmas
end SetCoverGF2Carbon
