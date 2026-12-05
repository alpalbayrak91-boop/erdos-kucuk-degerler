import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.TakeDrop

/-!
# KONU-3 Meta-Audit Soundness Proofs for `SparseRuler.lean` and `CollatzLike.lean`

Verifies that:
1. In `FormalConjectures/Wikipedia/SparseRuler.lean`, omitting `∀ x ∈ g, 0 < x` from `g : List ℕ`
   does NOT create a zero-gap loophole under `IsMinimal` (erasing a `0` preserves `marks` and `sum`
   while strictly decreasing `length`).
2. In `SparseRuler.lean`, `ℕ` subtraction in `Finset.IsDifferenceBasis` introduces no truncation
   loophole for positive distances `1 ≤ k`.
3. In `FormalConjectures/Arxiv/2107.12475/CollatzLike.lean`, `2 ∉ Nat.digits 3 m` is equivalent
   to every base-3 digit being `0` or `1` (sum of distinct powers of 3), and among `n ≤ 8`, the
   exact boundary where `2 ∉ Nat.digits 3 (2^n)` is `n ∈ {0, 2, 8}`.
-/

namespace Konu3MetaAudit

/-- Local copy of `SparseRuler.marks` from `FormalConjectures/Wikipedia/SparseRuler.lean`. -/
def marks (g : List ℕ) : Finset ℕ :=
  (Finset.range (g.length + 1)).image (fun i => (g.take i).sum)

/-- Local copy of `SparseRuler.IsComplete` (inlining `Finset.IsDifferenceBasis` on `ℕ`). -/
def IsComplete (g : List ℕ) : Prop :=
  ∀ k ∈ Finset.range (g.sum + 1), ∃ a ∈ marks g, ∃ b ∈ marks g, a - b = k

/-- Local copy of `SparseRuler.IsMinimal`. -/
def IsMinimal (g : List ℕ) : Prop :=
  IsComplete g ∧ ∀ g' : List ℕ, IsComplete g' → g'.sum = g.sum → g.length ≤ g'.length

/-- Splitting a list around an element `0` preserves `marks`. -/
theorem marks_append_zero_cons (l₁ l₂ : List ℕ) :
    marks (l₁ ++ 0 :: l₂) = marks (l₁ ++ l₂) := by
  ext m
  simp only [marks, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hle : i ≤ l₁.length
    · refine ⟨i, by simp at hi ⊢; omega, ?_⟩
      rw [List.take_append_of_le_length hle, List.take_append_of_le_length hle]
    · have hgt : l₁.length < i := Nat.lt_of_not_ge hle
      refine ⟨i - 1, by simp at hi ⊢; omega, ?_⟩
      have hsub : i - l₁.length = (i - 1 - l₁.length) + 1 := by omega
      have htake1 : l₁.take (i - 1) = l₁ := List.take_of_length_le (by omega)
      have htake2 : l₁.take i = l₁ := List.take_of_length_le (by omega)
      rw [List.take_append, List.take_append, htake1, htake2, hsub, List.take_succ_cons]
      simp [List.sum_append]
  · rintro ⟨i, hi, rfl⟩
    by_cases hle : i ≤ l₁.length
    · refine ⟨i, by simp at hi ⊢; omega, ?_⟩
      rw [List.take_append_of_le_length hle, List.take_append_of_le_length hle]
    · have hgt : l₁.length < i := Nat.lt_of_not_ge hle
      refine ⟨i + 1, by simp at hi ⊢; omega, ?_⟩
      have hsub : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      have htake1 : l₁.take (i + 1) = l₁ := List.take_of_length_le (by omega)
      have htake2 : l₁.take i = l₁ := List.take_of_length_le (by omega)
      rw [List.take_append, List.take_append, htake1, htake2, hsub, List.take_succ_cons]
      simp [List.sum_append]

/-- Every segment of a minimal sparse ruler is strictly positive (no zero-gap loophole). -/
theorem isMinimal_pos {g : List ℕ} (hmin : IsMinimal g) : ∀ x ∈ g, 0 < x := by
  intro x hx
  by_contra hle
  have hx0 : x = 0 := by omega
  subst hx0
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  have hsum : (l₁ ++ l₂).sum = (l₁ ++ 0 :: l₂).sum := by
    simp [List.sum_append]
  have hmarks : marks (l₁ ++ l₂) = marks (l₁ ++ 0 :: l₂) :=
    (marks_append_zero_cons l₁ l₂).symm
  have hcomp : IsComplete (l₁ ++ l₂) := by
    intro k hk
    rw [hsum] at hk
    obtain ⟨a, ha, b, hb, hab⟩ := hmin.1 k hk
    exact ⟨a, hmarks ▸ ha, b, hmarks ▸ hb, hab⟩
  have hlen := hmin.2 (l₁ ++ l₂) hcomp hsum
  simp at hlen

/-- No `ℕ`-subtraction truncation loophole for positive distances `1 ≤ k`. -/
theorem nat_sub_eq_iff_add {a b k : ℕ} (hk : 1 ≤ k) : a - b = k ↔ a = b + k := by
  omega

/-- For any `m : ℕ`, `2 ∉ Nat.digits 3 m` iff all base-3 digits are in `{0, 1}`. -/
theorem not_two_mem_digits3_iff (m : ℕ) :
    2 ∉ Nat.digits 3 m ↔ ∀ d ∈ Nat.digits 3 m, d = 0 ∨ d = 1 := by
  constructor
  · intro h2 d hd
    have hlt : d < 3 := Nat.digits_lt_base (by decide) hd
    have hne : d ≠ 2 := fun heq => h2 (heq ▸ hd)
    omega
  · intro h h2
    rcases h 2 h2 with h0 | h1 <;> omega

/-- Exact boundary verification for `n ≤ 8` in `CollatzLike`: only `n ∈ {0, 2, 8}` omit digit `2`. -/
theorem collatzLike_boundary_le_eight :
    ∀ n ≤ 8, (2 ∉ Nat.digits 3 (2 ^ n)) ↔ (n = 0 ∨ n = 2 ∨ n = 8) := by
  decide

#print axioms isMinimal_pos
#print axioms nat_sub_eq_iff_add
#print axioms not_two_mem_digits3_iff
#print axioms collatzLike_boundary_le_eight

end Konu3MetaAudit
