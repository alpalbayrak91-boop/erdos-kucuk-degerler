import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Order.Filter.AtTopBot.Basic

namespace WeighingMatrix

def IsWeighingMatrix {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * W.transpose = (w : ℤ) • 1

/-! ### Part 1: Reindexing, Direct Sum, and Sylvester Coin Lemma -/

private lemma reindex_mul_transpose {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (e : α ≃ Fin n) (M : Matrix α α ℤ) :
    Matrix.reindex e e M * (Matrix.reindex e e M).transpose =
      Matrix.reindex e e (M * M.transpose) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun a => M (e.symm i) a * M (e.symm j) a)

private lemma reindex_transpose_mul {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (e : α ≃ Fin n) (M : Matrix α α ℤ) :
    (Matrix.reindex e e M).transpose * Matrix.reindex e e M =
      Matrix.reindex e e (M.transpose * M) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun a => M a (e.symm i) * M a (e.symm j))

private lemma reindex_isWeighingMatrix {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (e : α ≃ Fin n) {w : ℕ} (M : Matrix α α ℤ)
    (hE : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (hO : M * M.transpose = (w : ℤ) • 1) :
    IsWeighingMatrix (n := n) w (Matrix.reindex e e M) := by
  refine ⟨fun i j => hE (e.symm i) (e.symm j), ?_⟩
  rw [reindex_mul_transpose, hO]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Equiv.apply_eq_iff_eq]

private lemma isWeighingMatrix_directSum {n₁ n₂ w : ℕ}
    {W₁ : Matrix (Fin n₁) (Fin n₁) ℤ} {W₂ : Matrix (Fin n₂) (Fin n₂) ℤ}
    (h₁ : IsWeighingMatrix (n := n₁) w W₁) (h₂ : IsWeighingMatrix (n := n₂) w W₂) :
    ∃ W, IsWeighingMatrix (n := n₁ + n₂) w W := by
  let B : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ := Matrix.fromBlocks W₁ 0 0 W₂
  have hE : ∀ i j, B i j = -1 ∨ B i j = 0 ∨ B i j = 1 := by
    rintro (i | i) (j | j)
    · exact h₁.1 i j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact h₂.1 i j
  have hO : B * B.transpose = (w : ℤ) • 1 := by
    dsimp only [B]
    simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h₁.2, h₂.2,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
  exact ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv B,
    reindex_isWeighingMatrix finSumFinEquiv B hE hO⟩

private lemma isWeighingMatrix_nsmul_order {n w : ℕ}
    (hW : ∃ W, IsWeighingMatrix (n := n) w W) :
    ∀ k : ℕ, ∃ W, IsWeighingMatrix (n := k * n) w W
  | 0 => ⟨0, ⟨fun i => Fin.elim0 (i.cast (zero_mul n)),
      by ext i; exact Fin.elim0 (i.cast (zero_mul n))⟩⟩
  | k + 1 => by
    obtain ⟨W₁, h₁⟩ := isWeighingMatrix_nsmul_order hW k
    obtain ⟨W₂, h₂⟩ := hW
    obtain ⟨W, h⟩ := isWeighingMatrix_directSum h₁ h₂
    have heq : k * n + n = (k + 1) * n := by ring
    exact heq ▸ ⟨W, h⟩

private lemma sylvester_coin {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.Coprime x y) {m : ℕ} (hm : x * y ≤ m) :
    ∃ a b : ℕ, a * x + b * y = m := by
  have hbez : (1 : ℤ) = (x : ℤ) * Nat.gcdA x y + (y : ℤ) * Nat.gcdB x y := by
    have h := Nat.gcd_eq_gcd_ab x y
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  set u : ℤ := (m : ℤ) * Nat.gcdA x y
  set v : ℤ := (m : ℤ) * Nat.gcdB x y
  have huv : u * (x : ℤ) + v * (y : ℤ) = (m : ℤ) := by
    have h1 : (m : ℤ) * 1 = (m : ℤ) * ((x : ℤ) * Nat.gcdA x y + (y : ℤ) * Nat.gcdB x y) :=
      congrArg ((m : ℤ) * ·) hbez
    linarith
  have hyZ : (0 : ℤ) < (y : ℤ) := Int.natCast_pos.mpr hy
  set r : ℤ := u % (y : ℤ)
  set q : ℤ := u / (y : ℤ)
  have hqr : (y : ℤ) * q + r = u := Int.mul_ediv_add_emod u (y : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg u (ne_of_gt hyZ)
  have hrl : r < (y : ℤ) := Int.emod_lt_of_pos u hyZ
  set bZ : ℤ := v + q * (x : ℤ)
  have hcomb : r * (x : ℤ) + bZ * (y : ℤ) = (m : ℤ) := by
    have : r * (x : ℤ) + (v + q * (x : ℤ)) * (y : ℤ) =
        ((y : ℤ) * q + r) * (x : ℤ) + v * (y : ℤ) := by ring
    rw [this, hqr, huv]
  have hrx : r * (x : ℤ) ≤ (x : ℤ) * (y : ℤ) := by
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := Int.natCast_nonneg x
    nlinarith
  have hmZ : (x : ℤ) * (y : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hbZ : 0 ≤ bZ := by nlinarith
  refine ⟨r.toNat, bZ.toNat, ?_⟩
  have h1 : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have h2 : (bZ.toNat : ℤ) = bZ := Int.toNat_of_nonneg hbZ
  exact_mod_cast (by rw [h1, h2]; exact hcomb :
    (r.toNat : ℤ) * (x : ℤ) + (bZ.toNat : ℤ) * (y : ℤ) = (m : ℤ))

/-! ### Part 2: Power-of-Two Weighing Matrix W(4 * 2^w, w) -/

private lemma exists_two_pow_weighing (w : ℕ) :
    ∃ W : Matrix (Fin (4 * 2 ^ w)) (Fin (4 * 2 ^ w)) ℤ,
      IsWeighingMatrix (n := 4 * 2 ^ w) w W ∧ W.transpose * W = (w : ℤ) • 1 := by
  induction w with
  | zero =>
    refine ⟨0, ⟨fun _ _ => Or.inr (Or.inl rfl), ?_⟩, ?_⟩ <;> simp
  | succ w ih =>
    obtain ⟨A, ⟨hAE, hAO⟩, hAT⟩ := ih
    let B : Matrix (Fin (4 * 2 ^ w) ⊕ Fin (4 * 2 ^ w))
        (Fin (4 * 2 ^ w) ⊕ Fin (4 * 2 ^ w)) ℤ :=
      Matrix.fromBlocks A 1 (-1) A.transpose
    have hBE : ∀ i j, B i j = -1 ∨ B i j = 0 ∨ B i j = 1 := by
      rintro (i | i) (j | j)
      · exact hAE i j
      · by_cases h : i = j
        · subst h; exact Or.inr (Or.inr (by simp [B]))
        · exact Or.inr (Or.inl (by simp [B, Matrix.one_apply_ne h]))
      · by_cases h : i = j
        · subst h; exact Or.inl (by simp [B])
        · exact Or.inr (Or.inl (by simp [B, Matrix.one_apply_ne h]))
      · exact hAE j i
    have h3 : (w : ℤ) • (1 : Matrix (Fin (4 * 2 ^ w)) (Fin (4 * 2 ^ w)) ℤ) + 1 =
        ((w + 1 : ℕ) : ℤ) • 1 := by
      push_cast; rw [add_smul, one_smul]
    have h4 : (1 : Matrix (Fin (4 * 2 ^ w)) (Fin (4 * 2 ^ w)) ℤ) + (w : ℤ) • 1 =
        ((w + 1 : ℕ) : ℤ) • 1 := by
      rw [add_comm]; exact h3
    have hBO : B * B.transpose = ((w + 1 : ℕ) : ℤ) • 1 := by
      dsimp only [B]
      simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_transpose,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
        neg_neg, hAO, hAT, h3, h4, neg_add_cancel,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    have hBT : B.transpose * B = ((w + 1 : ℕ) : ℤ) • 1 := by
      dsimp only [B]
      simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_transpose,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
        neg_neg, hAO, hAT, h3, h4, add_neg_cancel,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    have heq : 4 * 2 ^ w + 4 * 2 ^ w = 4 * 2 ^ (w + 1) := by ring
    let e : Fin (4 * 2 ^ w) ⊕ Fin (4 * 2 ^ w) ≃ Fin (4 * 2 ^ (w + 1)) :=
      finSumFinEquiv.trans (finCongr heq)
    refine ⟨Matrix.reindex e e B, reindex_isWeighingMatrix e B hBE hBO, ?_⟩
    rw [reindex_transpose_mul, hBT]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Equiv.apply_eq_iff_eq]

/-! ### Part 3: Group-Invariant Weighing Functions and Goethals-Seidel Array -/

private def IsGroupWeighing (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (w : ℕ) (f : G → ℤ) : Prop :=
  (∀ g, f g = -1 ∨ f g = 0 ∨ f g = 1) ∧
    ∀ d : G, ∑ g : G, f g * f (g + d) = if d = 0 then (w : ℤ) else 0

private lemma isGroupWeighing_zero (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    IsGroupWeighing G 0 (fun _ => 0) :=
  ⟨fun _ => Or.inr (Or.inl rfl), fun d => by simp⟩

private lemma isGroupWeighing_delta (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    IsGroupWeighing G 1 (fun g => if g = 0 then 1 else 0) := by
  refine ⟨fun g => by dsimp only; split_ifs <;> simp, fun d => ?_⟩
  rw [Finset.sum_eq_single (0 : G)]
  · simp
  · intro g _ hg; simp [hg]
  · intro h; exact absurd (Finset.mem_univ 0) h

private lemma isGroupWeighing_prod {G₁ G₂ : Type*}
    [AddCommGroup G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    {w₁ w₂ : ℕ} {f₁ : G₁ → ℤ} {f₂ : G₂ → ℤ}
    (h₁ : IsGroupWeighing G₁ w₁ f₁) (h₂ : IsGroupWeighing G₂ w₂ f₂) :
    IsGroupWeighing (G₁ × G₂) (w₁ * w₂) (fun x => f₁ x.1 * f₂ x.2) := by
  refine ⟨fun x => ?_, fun d => ?_⟩
  · rcases h₁.1 x.1 with a | a | a <;> rcases h₂.1 x.2 with b | b | b <;>
      simp [a, b]
  · have hsum : ∑ x : G₁ × G₂, (f₁ x.1 * f₂ x.2) * (f₁ (x.1 + d.1) * f₂ (x.2 + d.2)) =
        (∑ g₁ : G₁, f₁ g₁ * f₁ (g₁ + d.1)) * (∑ g₂ : G₂, f₂ g₂ * f₂ (g₂ + d.2)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      ring
    rw [show (∑ x : G₁ × G₂, f₁ x.1 * f₂ x.2 * (f₁ (x + d).1 * f₂ (x + d).2)) =
        ∑ x : G₁ × G₂, (f₁ x.1 * f₂ x.2) * (f₁ (x.1 + d.1) * f₂ (x.2 + d.2)) from rfl]
    rw [hsum, h₁.2 d.1, h₂.2 d.2]
    rcases d with ⟨d₁, d₂⟩
    by_cases hd₁ : d₁ = 0 <;> by_cases hd₂ : d₂ = 0 <;>
      simp [hd₁, hd₂, Prod.mk_eq_zero, Nat.cast_mul]

private def gRev {G : Type*} [AddCommGroup G] (f : G → ℤ) : G → ℤ := fun g => f (-g)

private def gCirc {G : Type*} [AddCommGroup G] (f : G → ℤ) : Matrix G G ℤ :=
  fun g h => f (h - g)

private def gFlip (G : Type*) [AddCommGroup G] [DecidableEq G] : Matrix G G ℤ :=
  fun g h => if g + h = 0 then 1 else 0

private lemma gCirc_transpose {G : Type*} [AddCommGroup G] (f : G → ℤ) :
    (gCirc f).transpose = gCirc (gRev f) := by
  ext g h
  simp only [Matrix.transpose_apply, gCirc, gRev, neg_sub]

private lemma gCirc_comm {G : Type*} [AddCommGroup G] [Fintype G]
    (f₁ f₂ : G → ℤ) :
    gCirc f₁ * gCirc f₂ = gCirc f₂ * gCirc f₁ := by
  ext g h
  simp only [Matrix.mul_apply, gCirc]
  refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.addLeft (g + h))) _ _ fun k => ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addLeft]
  rw [show g + h + -k - g = h - k by abel, show h - (g + h + -k) = k - g by abel, mul_comm]

private lemma gFlip_transpose (G : Type*) [AddCommGroup G] [DecidableEq G] :
    (gFlip G).transpose = gFlip G := by
  ext g h
  simp only [Matrix.transpose_apply, gFlip, add_comm]

private lemma gFlip_mul_self (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    gFlip G * gFlip G = 1 := by
  ext g h
  simp only [Matrix.mul_apply, gFlip, Matrix.one_apply]
  rw [Finset.sum_eq_single (-g)]
  · have h1 : -g + h = 0 ↔ g = h := by
      rw [add_eq_zero_iff_eq_neg, neg_inj]
    simp [h1]
  · intro k _ hk
    have hne : g + k ≠ 0 := fun h0 => hk (eq_neg_of_add_eq_zero_right h0)
    simp [hne]
  · intro h0; exact absurd (Finset.mem_univ (-g)) h0

private lemma gFlip_mul_gCirc {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℤ) :
    gFlip G * gCirc f = (gCirc f).transpose * gFlip G := by
  ext g h
  simp only [Matrix.mul_apply, gFlip, gCirc, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (-g), Finset.sum_eq_single (-h)]
  · simp [sub_eq_add_neg, add_comm]
  · intro k _ hk
    have hne : k + h ≠ 0 := fun h0 => hk (eq_neg_of_add_eq_zero_left h0)
    simp [hne]
  · intro h0; exact absurd (Finset.mem_univ (-h)) h0
  · intro k _ hk
    have hne : g + k ≠ 0 := fun h0 => hk (eq_neg_of_add_eq_zero_right h0)
    simp [hne]
  · intro h0; exact absurd (Finset.mem_univ (-g)) h0

private lemma gCirc_mul_gFlip_transpose {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℤ) :
    (gCirc f * gFlip G).transpose = gCirc f * gFlip G := by
  rw [Matrix.transpose_mul, gFlip_transpose, gCirc_transpose, gFlip_mul_gCirc,
    ← gCirc_transpose, Matrix.transpose_transpose]

private lemma gCirc_mul_gFlip_apply {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℤ) (g h : G) :
    (gCirc f * gFlip G) g h = f (-h - g) := by
  simp only [Matrix.mul_apply, gCirc, gFlip]
  rw [Finset.sum_eq_single (-h)]
  · simp
  · intro k _ hk
    have hne : k + h ≠ 0 := fun h0 => hk (eq_neg_of_add_eq_zero_left h0)
    simp [hne]
  · intro h0; exact absurd (Finset.mem_univ (-h)) h0

private lemma gCirc_mul_transpose {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {w : ℕ} {f : G → ℤ} (hf : IsGroupWeighing G w f) :
    gCirc f * (gCirc f).transpose = (w : ℤ) • 1 := by
  ext g h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gCirc, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have h1 : ∑ k : G, f (k - g) * f (k - h) = ∑ k : G, f k * f (k + (g - h)) := by
    refine Fintype.sum_equiv (Equiv.addRight (-g)) _ _ fun k => ?_
    simp only [Equiv.coe_addRight]
    rw [show k - g = k + -g by abel, show k - h = k + -g + (g - h) by abel]
  rw [h1, hf.2 (g - h)]
  by_cases hgh : g = h
  · subst hgh; simp
  · have hne : g - h ≠ 0 := sub_ne_zero.mpr hgh
    simp [hgh, hne]

private lemma gCirc_transpose_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {w : ℕ} {f : G → ℤ} (hf : IsGroupWeighing G w f) :
    (gCirc f).transpose * gCirc f = (w : ℤ) • 1 := by
  rw [gCirc_transpose, gCirc_comm, ← gCirc_transpose]
  exact gCirc_mul_transpose hf

private lemma gCircR_mul_gCircR {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f₁ f₂ : G → ℤ) :
    (gCirc f₁ * gFlip G) * (gCirc f₂ * gFlip G) = gCirc f₁ * (gCirc f₂).transpose := by
  calc (gCirc f₁ * gFlip G) * (gCirc f₂ * gFlip G)
      = gCirc f₁ * (gFlip G * gCirc f₂) * gFlip G := by simp only [Matrix.mul_assoc]
    _ = gCirc f₁ * ((gCirc f₂).transpose * gFlip G) * gFlip G := by rw [gFlip_mul_gCirc]
    _ = gCirc f₁ * (gCirc f₂).transpose * (gFlip G * gFlip G) := by simp only [Matrix.mul_assoc]
    _ = gCirc f₁ * (gCirc f₂).transpose := by rw [gFlip_mul_self, Matrix.mul_one]

private lemma gCircR_mul_gCircT {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f₁ f₂ : G → ℤ) :
    (gCirc f₁ * gFlip G) * (gCirc f₂).transpose = gCirc f₁ * gCirc f₂ * gFlip G := by
  calc (gCirc f₁ * gFlip G) * (gCirc f₂).transpose
      = gCirc f₁ * (gFlip G * gCirc (gRev f₂)) := by rw [gCirc_transpose, Matrix.mul_assoc]
    _ = gCirc f₁ * ((gCirc (gRev f₂)).transpose * gFlip G) := by rw [gFlip_mul_gCirc]
    _ = gCirc f₁ * gCirc f₂ * gFlip G := by
        rw [← gCirc_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma add4_cancel_b {R : Type*} [AddCommGroup R] (a b : R) :
    a + -b + -a + b = 0 := by abel
private lemma add4_cancel_c {R : Type*} [AddCommGroup R] (a b : R) :
    -a + b + a + -b = 0 := by abel
private lemma add4_cancel_e {R : Type*} [AddCommGroup R] (a b : R) :
    a + -a + b + -b = 0 := by abel
private lemma add4_cancel_f {R : Type*} [AddCommGroup R] (a b : R) :
    -a + a + -b + b = 0 := by abel
private lemma add4_cancel_g {R : Type*} [AddCommGroup R] (a b : R) :
    a + b + -b + -a = 0 := by abel
private lemma add4_cancel_h {R : Type*} [AddCommGroup R] (a b : R) :
    -a + -b + b + a = 0 := by abel
private lemma add4_perm_1 {R : Type*} [AddCommGroup R] (a b c d : R) :
    b + a + d + c = a + b + c + d := by abel
private lemma add4_perm_2 {R : Type*} [AddCommGroup R] (a b c d : R) :
    c + d + a + b = a + b + c + d := by abel
private lemma add4_perm_3 {R : Type*} [AddCommGroup R] (a b c d : R) :
    d + c + b + a = a + b + c + d := by abel

private def gsBlk {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f₁ f₂ f₃ f₄ : G → ℤ) : Fin 4 → Fin 4 → Matrix G G ℤ
  | 0, 0 => gCirc f₁
  | 0, 1 => gCirc f₂ * gFlip G
  | 0, 2 => gCirc f₃ * gFlip G
  | 0, 3 => gCirc f₄ * gFlip G
  | 1, 0 => -(gCirc f₂ * gFlip G)
  | 1, 1 => gCirc f₁
  | 1, 2 => -(gCirc (gRev f₄) * gFlip G)
  | 1, 3 => gCirc (gRev f₃) * gFlip G
  | 2, 0 => -(gCirc f₃ * gFlip G)
  | 2, 1 => gCirc (gRev f₄) * gFlip G
  | 2, 2 => gCirc f₁
  | 2, 3 => -(gCirc (gRev f₂) * gFlip G)
  | 3, 0 => -(gCirc f₄ * gFlip G)
  | 3, 1 => -(gCirc (gRev f₃) * gFlip G)
  | 3, 2 => gCirc (gRev f₂) * gFlip G
  | 3, 3 => gCirc f₁

private lemma goethalsSeidel_exists {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {w₁ w₂ w₃ w₄ : ℕ} {f₁ f₂ f₃ f₄ : G → ℤ}
    (h₁ : IsGroupWeighing G w₁ f₁) (h₂ : IsGroupWeighing G w₂ f₂)
    (h₃ : IsGroupWeighing G w₃ f₃) (h₄ : IsGroupWeighing G w₄ f₄) :
    ∃ W, IsWeighingMatrix (n := 4 * Fintype.card G) (w₁ + w₂ + w₃ + w₄) W := by
  let M : Matrix (Fin 4 × G) (Fin 4 × G) ℤ := fun p q => gsBlk f₁ f₂ f₃ f₄ p.1 q.1 p.2 q.2
  have hneg : ∀ x : ℤ, (x = -1 ∨ x = 0 ∨ x = 1) → (-x = -1 ∨ -x = 0 ∨ -x = 1) := by
    rintro x (rfl | rfl | rfl) <;> simp
  have hME : ∀ p q, M p q = -1 ∨ M p q = 0 ∨ M p q = 1 := by
    rintro ⟨a, g⟩ ⟨b, h⟩
    dsimp only [M]
    fin_cases a <;> fin_cases b <;>
      simp only [gsBlk, Matrix.neg_apply, gCirc, gCirc_mul_gFlip_apply, gRev]
    · exact h₁.1 _
    · exact h₂.1 _
    · exact h₃.1 _
    · exact h₄.1 _
    · exact hneg _ (h₂.1 _)
    · exact h₁.1 _
    · exact hneg _ (h₄.1 _)
    · exact h₃.1 _
    · exact hneg _ (h₃.1 _)
    · exact h₄.1 _
    · exact h₁.1 _
    · exact hneg _ (h₂.1 _)
    · exact hneg _ (h₄.1 _)
    · exact hneg _ (h₃.1 _)
    · exact h₂.1 _
    · exact h₁.1 _
  have hblk : ∀ a b : Fin 4,
      ∑ c : Fin 4, gsBlk f₁ f₂ f₃ f₄ a c * (gsBlk f₁ f₂ f₃ f₄ b c).transpose =
        if a = b then ((w₁ + w₂ + w₃ + w₄ : ℕ) : ℤ) • (1 : Matrix G G ℤ) else 0 := by
    have hW₁ := gCirc_mul_transpose h₁
    have hW₂ := gCirc_mul_transpose h₂
    have hW₃ := gCirc_mul_transpose h₃
    have hW₄ := gCirc_mul_transpose h₄
    have hWT₂ := gCirc_transpose_mul h₂
    have hWT₃ := gCirc_transpose_mul h₃
    have hWT₄ := gCirc_transpose_mul h₄
    have hdiag : ((w₁ : ℤ) • (1 : Matrix G G ℤ)) + (w₂ : ℤ) • 1 + (w₃ : ℤ) • 1 + (w₄ : ℤ) • 1 =
        ((w₁ + w₂ + w₃ + w₄ : ℕ) : ℤ) • 1 := by
      push_cast; simp only [add_smul]
    intro a b
    rw [Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;>
      simp only [gsBlk, Matrix.transpose_neg, gCirc_mul_gFlip_transpose,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg,
        gCircR_mul_gCircR, gCircR_mul_gCircT,
        Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte] <;>
      simp only [← gCirc_transpose, Matrix.transpose_transpose,
        hW₁, hW₂, hW₃, hW₄, hWT₂, hWT₃, hWT₄]
    · exact hdiag
    · rw [gCirc_comm f₂ f₁, gCirc_comm f₄ f₃, ← Matrix.mul_assoc]
      exact add4_cancel_f _ _
    · rw [gCirc_comm f₃ f₁, gCirc_comm f₄ f₂, ← Matrix.mul_assoc]
      exact add4_cancel_c _ _
    · rw [gCirc_comm f₄ f₁, gCirc_comm f₃ f₂, ← Matrix.mul_assoc]
      exact add4_cancel_h _ _
    · rw [gCirc_comm f₂ f₁, gCirc_transpose f₄, gCirc_transpose f₃,
        gCirc_comm (gRev f₄) (gRev f₃), ← Matrix.mul_assoc]
      exact add4_cancel_f _ _
    · rw [add4_perm_1]; exact hdiag
    · rw [gCirc_transpose f₄, gCirc_comm (gRev f₄) f₁, ← Matrix.mul_assoc,
        gCirc_transpose f₃, gCirc_comm (gRev f₃) f₂]
      exact add4_cancel_g _ _
    · rw [gCirc_transpose f₃, gCirc_comm (gRev f₃) f₁, ← Matrix.mul_assoc,
        gCirc_transpose f₄, gCirc_comm (gRev f₄) f₂]
      exact add4_cancel_b _ _
    · rw [gCirc_comm f₃ f₁, gCirc_transpose f₄, gCirc_transpose f₂,
        gCirc_comm (gRev f₄) (gRev f₂), ← Matrix.mul_assoc]
      exact add4_cancel_c _ _
    · rw [gCirc_transpose f₄, gCirc_comm (gRev f₄) f₁, ← Matrix.mul_assoc,
        gCirc_transpose f₂, gCirc_comm (gRev f₂) f₃]
      exact add4_cancel_g _ _
    · rw [add4_perm_2]; exact hdiag
    · rw [gCirc_transpose f₂, gCirc_comm (gRev f₂) f₁, ← Matrix.mul_assoc,
        gCirc_transpose f₄, gCirc_comm (gRev f₄) f₃]
      exact add4_cancel_e _ _
    · rw [gCirc_comm f₄ f₁, gCirc_transpose f₃, gCirc_transpose f₂,
        gCirc_comm (gRev f₃) (gRev f₂), ← Matrix.mul_assoc]
      exact add4_cancel_h _ _
    · rw [gCirc_transpose f₃, gCirc_comm (gRev f₃) f₁, ← Matrix.mul_assoc,
        gCirc_transpose f₂, gCirc_comm (gRev f₂) f₄]
      exact add4_cancel_b _ _
    · rw [gCirc_transpose f₂, gCirc_comm (gRev f₂) f₁, ← Matrix.mul_assoc,
        gCirc_transpose f₃, gCirc_comm (gRev f₃) f₄]
      exact add4_cancel_e _ _
    · rw [add4_perm_3]; exact hdiag
  have hMO : M * M.transpose = ((w₁ + w₂ + w₃ + w₄ : ℕ) : ℤ) • 1 := by
    ext ⟨a, g⟩ ⟨b, h⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hterm : ∀ c : Fin 4, ∀ k : G,
        M (a, g) (c, k) * M.transpose (c, k) (b, h) =
          gsBlk f₁ f₂ f₃ f₄ a c g k * gsBlk f₁ f₂ f₃ f₄ b c h k := fun _ _ => rfl
    simp_rw [hterm]
    have hsum : ∑ c : Fin 4, ∑ k : G, gsBlk f₁ f₂ f₃ f₄ a c g k * gsBlk f₁ f₂ f₃ f₄ b c h k =
        (∑ c : Fin 4, gsBlk f₁ f₂ f₃ f₄ a c * (gsBlk f₁ f₂ f₃ f₄ b c).transpose) g h := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hsum, hblk a b]
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply]
    · simp [hab]
  have hcard : Fintype.card (Fin 4 × G) = 4 * Fintype.card G := by
    rw [Fintype.card_prod, Fintype.card_fin]
  let e : Fin 4 × G ≃ Fin (4 * Fintype.card G) :=
    (Fintype.equivFin (Fin 4 × G)).trans (finCongr hcard)
  exact ⟨Matrix.reindex e e M, reindex_isWeighingMatrix e M hME hMO⟩

/-! ### Part 4: Seberry-Whiteman Circulant W(p^2 + p + 1, p^2) for Every Prime p -/

private lemma seberryWhiteman_two :
    ∃ f : ZMod 7 → ℤ, IsGroupWeighing (ZMod 7) 4 f := by
  refine ⟨fun x => if x = 0 then -1 else if x = 1 ∨ x = 2 ∨ x = 4 then 1 else 0, ?_⟩
  constructor
  · intro x; fin_cases x <;> decide
  · intro d; fin_cases d <;> decide

private lemma trace_mul_nondegenerate (p : ℕ) [Fact (Nat.Prime p)]
    {a : GaloisField p 3} (ha : a ≠ 0) :
    ∃ x : GaloisField p 3, Algebra.trace (ZMod p) (GaloisField p 3) (a * x) ≠ 0 := by
  have hrc : ringChar (GaloisField p 3) = p := ringChar.eq (GaloisField p 3) p
  let _ : Algebra (ZMod (ringChar (GaloisField p 3))) (GaloisField p 3) :=
    hrc.symm ▸ (inferInstance : Algebra (ZMod p) (GaloisField p 3))
  obtain ⟨x, hx⟩ := FiniteField.trace_to_zmod_nondegenerate (GaloisField p 3) ha
  refine ⟨x, ?_⟩
  intro h0
  apply hx
  have hcast : ∀ (q : ℕ) (h : q = p) (inst : Algebra (ZMod q) (GaloisField p 3)),
      inst = (h.symm ▸ (inferInstance : Algebra (ZMod p) (GaloisField p 3))) →
      @Algebra.trace (ZMod q) (GaloisField p 3) _ _ inst (a * x) = 0 := by
    rintro _ rfl _ rfl; exact h0
  exact hcast _ hrc _ rfl

private lemma trace_nondegenerate_zmod (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ x : GaloisField p 3, Algebra.trace (ZMod p) (GaloisField p 3) x ≠ 0 := by
  obtain ⟨x, hx⟩ := trace_mul_nondegenerate p (one_ne_zero : (1 : GaloisField p 3) ≠ 0)
  refine ⟨x, ?_⟩
  simpa [one_mul] using hx

private lemma card_fiber_linearMap {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
    [AddCommGroup W] [Module K W] [Fintype W] [DecidableEq W]
    (L : V →ₗ[K] W) [Fintype (LinearMap.ker L)]
    (hsurj : Function.Surjective L) (y : W) :
    (Finset.univ.filter (fun x : V => L x = y)).card =
      Fintype.card (LinearMap.ker L) := by
  obtain ⟨x₀, hx₀⟩ := hsurj y
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun x hx => ⟨x - x₀, ?_⟩) ?_ ?_ ?_
  · rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, hx₀, sub_self]
  · intro _ _; exact Finset.mem_univ _
  · intro x₁ _ x₂ _ heq
    have hsub : x₁ - x₀ = x₂ - x₀ := congrArg Subtype.val heq
    exact sub_left_inj.mp hsub
  · intro ⟨z, hz⟩ _
    refine ⟨z + x₀, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add,
        LinearMap.mem_ker.mp hz, zero_add, hx₀]
    · ext; simp

private lemma exists_base_of_pow_eq (p : ℕ) (hp : Nat.Prime p) [Fact (Nat.Prime p)]
    (x : GaloisField p 3) (hx : x ^ p = x) :
    ∃ c : ZMod p, algebraMap (ZMod p) (GaloisField p 3) c = x := by
  classical
  let F := GaloisField p 3
  let S : Finset F := Finset.image (algebraMap (ZMod p) F) Finset.univ
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) F).injective,
      Finset.card_univ, ZMod.card]
  let P : Polynomial F := Polynomial.X ^ p - Polynomial.X
  have hPdeg : P.natDegree = p := by
    have hlt : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ p : Polynomial F).natDegree := by
      simp [hp.one_lt]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hPne : P ≠ 0 := by
    intro h0
    have := hPdeg
    rw [h0, Polynomial.natDegree_zero] at this
    exact hp.ne_zero this.symm
  have hRcard : P.roots.toFinset.card ≤ p :=
    (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hPdeg.le)
  have hsub : S ⊆ P.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    rcases Finset.mem_image.mp ha with ⟨c, _, rfl⟩
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← map_pow, ZMod.pow_card, sub_self]
  have hSeq : S = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hxR : x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
    simp [P, hx]
  rw [← hSeq] at hxR
  rcases Finset.mem_image.mp hxR with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

private lemma seberryWhiteman_odd_prime (p : ℕ) (hp : Nat.Prime p) (hp_odd : p % 2 = 1) :
    ∃ f : ZMod (p ^ 2 + p + 1) → ℤ, IsGroupWeighing (ZMod (p ^ 2 + p + 1)) (p ^ 2) f := by
  classical
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let F := GaloisField p 3
  have : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 3 (by norm_num)
  have hFu_card : Fintype.card Fˣ = p ^ 3 - 1 := by
    rw [Fintype.card_units, hFcard]
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf α = p ^ 3 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_eq_fintype_card, hFu_card]
  set m : ℕ := p ^ 2 + p + 1
  have hm_pos : 0 < m := by positivity
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hm_odd : m % 2 = 1 := by
    have : (p ^ 2 + p + 1) % 2 = ((p % 2) ^ 2 + p % 2 + 1) % 2 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [this, hp_odd]; norm_num
  have hprod : (p - 1) * m = p ^ 3 - 1 := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    dsimp only [m]
    zify [hp1, show 1 ≤ p ^ 3 from Nat.one_le_pow 3 p hp.pos]
    ring
  have hp_ne_two : p ≠ 2 := by omega
  have hp_ringchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp_ne_two
  have hαm_pow : ((α : F) ^ m) ^ p = (α : F) ^ m := by
    have h1 : (α ^ m) ^ (p - 1) = 1 := by
      rw [← pow_mul, mul_comm, hprod, ← hord, pow_orderOf_eq_one]
    have h2 : ((α : F) ^ m) ^ (p - 1) = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h1
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    calc ((α : F) ^ m) ^ p = ((α : F) ^ m) ^ (p - 1 + 1) := by rw [hp1]
      _ = ((α : F) ^ m) ^ (p - 1) * (α : F) ^ m := pow_succ _ _
      _ = (α : F) ^ m := by rw [h2, one_mul]
  obtain ⟨c, hc⟩ := exists_base_of_pow_eq p hp ((α : F) ^ m) hαm_pow
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact pow_ne_zero m α.ne_zero hc.symm
  have hnsq : ¬ IsSquare c := by
    rintro ⟨u, hu⟩
    have hhalf : (p - 1) / 2 * 2 = p - 1 := by omega
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hu; exact hc_ne hu
    have hup : u ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu_ne
    have hcp : c ^ ((p - 1) / 2) = 1 := by
      rw [hu, ← sq, ← pow_mul, mul_comm, hhalf, hup]
    have hα_half : α ^ (m * ((p - 1) / 2)) = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      rw [pow_mul, ← hc, ← map_pow, hcp, map_one]
    have hdvd : orderOf α ∣ m * ((p - 1) / 2) := orderOf_dvd_of_pow_eq_one hα_half
    have hlt : m * ((p - 1) / 2) < p ^ 3 - 1 := by
      rw [← hprod, mul_comm]
      have h1 : (p - 1) / 2 < p - 1 := by omega
      exact Nat.mul_lt_mul_of_pos_right h1 hm_pos
    have hpos : 0 < m * ((p - 1) / 2) := by
      have : 0 < (p - 1) / 2 := by omega
      exact Nat.mul_pos hm_pos this
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  let Tr : F →ₗ[ZMod p] ZMod p := Algebra.trace (ZMod p) F
  let χ : MulChar (ZMod p) ℤ := quadraticChar (ZMod p)
  have hχc : χ c = -1 := by
    simp only [χ, quadraticChar_apply, quadraticCharFun, hc_ne, hnsq, ↓reduceIte]
  have hχ_vals : ∀ y : ZMod p, χ y = -1 ∨ χ y = 0 ∨ χ y = 1 := by
    intro y
    by_cases hy : y = 0
    · subst hy; exact Or.inr (Or.inl (MulChar.map_zero χ))
    · by_cases hsq : IsSquare y
      · exact Or.inr (Or.inr (by simp [χ, quadraticChar_apply, quadraticCharFun, hy, hsq]))
      · exact Or.inl (by simp [χ, quadraticChar_apply, quadraticCharFun, hy, hsq])
  have hχ_sq : ∀ y : ZMod p, χ y * χ y = if y = 0 then 0 else 1 := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp [MulChar.map_zero χ]
    · rcases hχ_vals y with h | h | h
      · simp [hy, h]
      · exfalso
        have h1 : χ y ≠ 0 := by
          simp only [χ, quadraticChar_apply, quadraticCharFun, hy, ↓reduceIte]
          split_ifs <;> decide
        exact h1 h
      · simp [hy, h]
  have hχ_sum : ∑ y : ZMod p, χ y = 0 := quadraticChar_sum_zero hp_ringchar
  let g : ℕ → ℤ := fun k => (-1 : ℤ) ^ k * χ (Tr ((α : F) ^ k))
  have hg_per : ∀ k : ℕ, g (k + m) = g k := by
    intro k
    dsimp only [g]
    have h1 : (-1 : ℤ) ^ (k + m) = (-1 : ℤ) ^ k * (-1 : ℤ) := by
      rw [pow_add]
      have hm1 : (-1 : ℤ) ^ m = -1 := by
        rw [← Nat.div_add_mod m 2, hm_odd, pow_add, pow_mul]; norm_num
      rw [hm1]
    have h2 : (α : F) ^ (k + m) = c • (α : F) ^ k := by
      rw [pow_add, ← hc, Algebra.smul_def, mul_comm]
    rw [h1, h2, Tr.map_smul, smul_eq_mul, map_mul, hχc]
    ring
  have hg_mod : ∀ k : ℕ, g (k % m) = g k := by
    intro k
    have hstep : ∀ q r : ℕ, g (r + q * m) = g r := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show r + (q + 1) * m = (r + q * m) + m by ring, hg_per, ih]
    conv_rhs => rw [← Nat.mod_add_div k m, mul_comm m (k / m)]
    exact (hstep (k / m) (k % m)).symm
  let f : ZMod m → ℤ := fun x => g x.val
  refine ⟨f, ?_, ?_⟩
  · intro x
    dsimp only [f, g]
    have hsign : (-1 : ℤ) ^ x.val = 1 ∨ (-1 : ℤ) ^ x.val = -1 := by
      rcases Nat.even_or_odd x.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; rw [hk, ← two_mul, pow_mul]; norm_num
      · right; rw [hk, pow_add, pow_mul]; norm_num
    rcases hsign with hs | hs <;> rcases hχ_vals (Tr ((α : F) ^ x.val)) with hv | hv | hv <;>
      simp [hs, hv]
  · intro d
    have hsum_range : ∑ x : ZMod m, f x * f (x + d) =
        (-1 : ℤ) ^ d.val * ∑ i ∈ Finset.range m,
          χ (Tr ((α : F) ^ i)) * χ (Tr ((α : F) ^ (i + d.val))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
      · intro x₁ _ x₂ _ h; exact ZMod.val_injective m h
      · intro i hi
        refine ⟨(i : ZMod m), Finset.mem_univ _, ?_⟩
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
      · intro x _
        have hadd : (x + d).val = (x.val + d.val) % m := ZMod.val_add x d
        dsimp only [f]
        rw [hadd, hg_mod]
        dsimp only [g]
        have hsq1 : (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ (x.val + d.val) = (-1 : ℤ) ^ d.val := by
          rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℤ) ^ x.val * χ (Tr ((α : F) ^ x.val)) *
              ((-1 : ℤ) ^ (x.val + d.val) * χ (Tr ((α : F) ^ (x.val + d.val))))
            = ((-1 : ℤ) ^ x.val * (-1 : ℤ) ^ (x.val + d.val)) *
              (χ (Tr ((α : F) ^ x.val)) * χ (Tr ((α : F) ^ (x.val + d.val)))) := by ring
          _ = (-1 : ℤ) ^ d.val *
              (χ (Tr ((α : F) ^ x.val)) * χ (Tr ((α : F) ^ (x.val + d.val)))) := by rw [hsq1]
    let S : ℤ := ∑ i ∈ Finset.range m, χ (Tr ((α : F) ^ i)) * χ (Tr ((α : F) ^ (i + d.val)))
    have hlift : ((p - 1 : ℕ) : ℤ) * S =
        ∑ x : F, χ (Tr x) * χ (Tr ((α : F) ^ d.val * x)) := by
      have h0 : χ (Tr (0 : F)) * χ (Tr ((α : F) ^ d.val * 0)) = 0 := by
        simp [map_zero, MulChar.map_zero χ]
      have hF_units : ∑ x : F, χ (Tr x) * χ (Tr ((α : F) ^ d.val * x)) =
          ∑ u : Fˣ, χ (Tr (u : F)) * χ (Tr ((α : F) ^ d.val * (u : F))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), h0, zero_add]
        refine Finset.sum_bij (fun (x : F) (hx : x ∈ Finset.univ.erase 0) =>
            Units.mk0 x (Finset.ne_of_mem_erase hx)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h; exact congrArg Units.val h
        · intro u _
          exact ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩
        · intro x _; rfl
      rw [hF_units]
      have hbij : ∑ u : Fˣ, χ (Tr (u : F)) * χ (Tr ((α : F) ^ d.val * (u : F))) =
          ∑ k ∈ Finset.range (p ^ 3 - 1),
            χ (Tr ((α : F) ^ k)) * χ (Tr ((α : F) ^ (k + d.val))) := by
        symm
        refine Finset.sum_bij (fun k _ => α ^ k) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_range, ← hord] at hk₁ hk₂
          have hmod := pow_inj_mod.mp heq
          rw [Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hmod
          exact hmod
        · intro u _
          obtain ⟨z, hz⟩ := hα u
          have hord_pos : 0 < orderOf α := orderOf_pos α
          set k : ℕ := (z % (orderOf α : ℤ)).toNat
          have hk_lt : k < orderOf α := by
            have h1 : 0 ≤ z % (orderOf α : ℤ) := Int.emod_nonneg z (by omega)
            have h2 : z % (orderOf α : ℤ) < (orderOf α : ℤ) := Int.emod_lt_of_pos z (by omega)
            omega
          refine ⟨k, Finset.mem_range.mpr (hord ▸ hk_lt), ?_⟩
          have hkZ : (k : ℤ) = z % (orderOf α : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
          rw [← hz, ← zpow_natCast, hkZ, zpow_mod_orderOf]
        · intro k _
          simp only [Units.val_pow_eq_pow_val, pow_add, mul_comm ((α : F) ^ d.val)]
      rw [hbij, ← hprod]
      have hsplit : ∑ k ∈ Finset.range ((p - 1) * m),
            χ (Tr ((α : F) ^ k)) * χ (Tr ((α : F) ^ (k + d.val))) =
          ∑ j ∈ Finset.range (p - 1), ∑ i ∈ Finset.range m,
            χ (Tr ((α : F) ^ (j * m + i))) * χ (Tr ((α : F) ^ (j * m + i + d.val))) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun k _ => (k / m, k % m)) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨Nat.div_lt_of_lt_mul (mul_comm (p - 1) m ▸ hk), Nat.mod_lt k hm_pos⟩
        · intro k₁ _ k₂ _ heq
          have h1 : k₁ / m = k₂ / m := congrArg Prod.fst heq
          have h2 : k₁ % m = k₂ % m := congrArg Prod.snd heq
          rw [← Nat.div_add_mod k₁ m, ← Nat.div_add_mod k₂ m, h1, h2]
        · intro ⟨j, i⟩ hji
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hji
          refine ⟨j * m + i, Finset.mem_range.mpr ?_, ?_⟩
          · nlinarith
          · ext
            · rw [mul_comm j m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hji.2, add_zero]
            · rw [mul_comm j m, Nat.mul_add_mod, Nat.mod_eq_of_lt hji.2]
        · intro k _
          have hk : k / m * m + k % m = k := by rw [mul_comm]; exact Nat.div_add_mod k m
          simp only [hk]
      rw [hsplit]
      have hterm : ∀ j ∈ Finset.range (p - 1), ∀ i ∈ Finset.range m,
          χ (Tr ((α : F) ^ (j * m + i))) * χ (Tr ((α : F) ^ (j * m + i + d.val))) =
            χ (Tr ((α : F) ^ i)) * χ (Tr ((α : F) ^ (i + d.val))) := by
        intro j _ i _
        have hpow : ∀ n : ℕ, (α : F) ^ (j * m + n) = (c ^ j) • (α : F) ^ n := by
          intro n
          rw [pow_add, mul_comm j m, pow_mul, ← hc, ← map_pow, Algebra.smul_def]
        rw [hpow i, show j * m + i + d.val = j * m + (i + d.val) by ring, hpow (i + d.val),
          Tr.map_smul, Tr.map_smul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow, hχc]
        have hsq : ((-1 : ℤ) ^ j) * ((-1 : ℤ) ^ j) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℤ) ^ j * χ (Tr ((α : F) ^ i)) *
              ((-1 : ℤ) ^ j * χ (Tr ((α : F) ^ (i + d.val))))
            = ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) *
              (χ (Tr ((α : F) ^ i)) * χ (Tr ((α : F) ^ (i + d.val)))) := by ring
          _ = χ (Tr ((α : F) ^ i)) * χ (Tr ((α : F) ^ (i + d.val))) := by rw [hsq, one_mul]
      have hinner : ∑ j ∈ Finset.range (p - 1), ∑ i ∈ Finset.range m,
            χ (Tr ((α : F) ^ (j * m + i))) * χ (Tr ((α : F) ^ (j * m + i + d.val))) =
          ∑ _j ∈ Finset.range (p - 1), S := by
        refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => hterm j hj i hi
      rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hp1_ne : ((p - 1 : ℕ) : ℤ) ≠ 0 := by omega
    by_cases hd : d = 0
    · subst hd
      simp only [ZMod.val_zero, pow_zero, one_mul, ↓reduceIte] at hsum_range hlift ⊢
      have hTr_surj : Function.Surjective Tr := by
        obtain ⟨x₀, hx₀⟩ := trace_nondegenerate_zmod p
        intro y
        refine ⟨(y * (Tr x₀)⁻¹) • x₀, ?_⟩
        rw [Tr.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
      have hker_card : Fintype.card (LinearMap.ker Tr) = p ^ 2 := by
        have h1 : Fintype.card F = Fintype.card (ZMod p) * Fintype.card (LinearMap.ker Tr) := by
          rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Tr) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          have hfib : ∀ y : ZMod p, (Finset.univ.filter (fun x : F => Tr x = y)).card =
              Fintype.card (LinearMap.ker Tr) := card_fiber_linearMap Tr hTr_surj
          simp [hfib]
        rw [hFcard, ZMod.card] at h1
        have hp_pos : 0 < p := hp.pos
        nlinarith
      have hrhs : ∑ x : F, χ (Tr x) * χ (Tr x) = ((p - 1 : ℕ) : ℤ) * ((p ^ 2 : ℕ) : ℤ) := by
        have h1 : ∑ x : F, χ (Tr x) * χ (Tr x) =
            ∑ y : ZMod p, ∑ x ∈ Finset.univ.filter (fun x : F => Tr x = y), (if y = 0 then (0 : ℤ) else 1) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Tr) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2, hχ_sq]
        rw [h1]
        have h2 : ∀ y : ZMod p,
            ∑ _x ∈ Finset.univ.filter (fun x : F => Tr x = y), (if y = 0 then (0 : ℤ) else 1) =
              if y = 0 then 0 else (p ^ 2 : ℤ) := by
          intro y
          rw [Finset.sum_const, card_fiber_linearMap Tr hTr_surj y, hker_card]
          split_ifs <;> simp
        simp_rw [h2]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
        have h3 : ∑ y ∈ Finset.univ.erase (0 : ZMod p), (if y = 0 then (0 : ℤ) else (p ^ 2 : ℤ)) =
            ∑ _y ∈ Finset.univ.erase (0 : ZMod p), (p ^ 2 : ℤ) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          simp [Finset.ne_of_mem_erase hy]
        simp only [↓reduceIte, zero_add]
        rw [h3, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card, nsmul_eq_mul]
        push_cast; rfl
      rw [hsum_range]
      have hS_eq : ((p - 1 : ℕ) : ℤ) * S = ((p - 1 : ℕ) : ℤ) * ((p ^ 2 : ℕ) : ℤ) := by
        rw [hlift, hrhs]
      exact mul_left_cancel₀ hp1_ne hS_eq
    · simp only [hd, ↓reduceIte]
      have hαd_not_base : ∀ r : ZMod p, algebraMap (ZMod p) F r ≠ (α : F) ^ d.val := by
        intro r hr
        have hr_ne : r ≠ 0 := by
          intro h0; rw [h0, map_zero] at hr; exact pow_ne_zero d.val α.ne_zero hr.symm
        have hrp : r ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne
        have hαdp : α ^ (d.val * (p - 1)) = 1 := by
          apply Units.ext
          simp only [Units.val_pow_eq_pow_val, Units.val_one]
          rw [pow_mul, ← hr, ← map_pow, hrp, map_one]
        have hdvd : orderOf α ∣ d.val * (p - 1) := orderOf_dvd_of_pow_eq_one hαdp
        have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h0 => hd (by
          rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero]))
        have hd_lt : d.val < m := ZMod.val_lt d
        have hlt : d.val * (p - 1) < p ^ 3 - 1 := by
          rw [← hprod, mul_comm (p - 1) m]
          exact Nat.mul_lt_mul_of_pos_right hd_lt (by omega)
        have hpos : 0 < d.val * (p - 1) := Nat.mul_pos hd_pos (by omega)
        exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
      let β : F := (α : F) ^ d.val
      let L : F →ₗ[ZMod p] ZMod p × ZMod p :=
        { toFun := fun x => (Tr x, Tr (β * x))
          map_add' := fun x y => by simp [mul_add, map_add]
          map_smul' := fun r x => by
            apply Prod.ext
            · simp only [RingHom.id_apply, Prod.smul_fst, Tr.map_smul, smul_eq_mul]
            · simp only [RingHom.id_apply, Prod.smul_snd]
              rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def, Tr.map_smul] }
      have hL_surj : Function.Surjective L := by
        have hex₁ : ∃ x₁ : F, Tr x₁ = 0 ∧ Tr (β * x₁) ≠ 0 := by
          by_contra hall
          push Not at hall
          obtain ⟨x₀, hx₀⟩ := trace_nondegenerate_zmod p
          let r : ZMod p := Tr (β * x₀) * (Tr x₀)⁻¹
          have hlin : ∀ x : F, Tr ((β - algebraMap (ZMod p) F r) * x) = 0 := by
            intro x
            let z : F := x - (Tr x * (Tr x₀)⁻¹) • x₀
            have hz : Tr z = 0 := by
              dsimp only [z]
              rw [map_sub, Tr.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx₀, mul_one, sub_self]
            have hβz : Tr (β * z) = 0 := hall z hz
            have hβx : Tr (β * x) = r * Tr x := by
              have h1 : β * z = β * x - (Tr x * (Tr x₀)⁻¹) • (β * x₀) := by
                simp only [z, mul_sub, Algebra.smul_def]; ring
              rw [h1, map_sub, Tr.map_smul, smul_eq_mul] at hβz
              have h2 : Tr (β * x) = Tr x * (Tr x₀)⁻¹ * Tr (β * x₀) := sub_eq_zero.mp hβz
              rw [h2]; dsimp only [r]; ring
            have hrx : Tr (algebraMap (ZMod p) F r * x) = r * Tr x := by
              rw [← Algebra.smul_def, Tr.map_smul, smul_eq_mul]
            rw [sub_mul, map_sub, hβx, hrx, sub_self]
          have hdiff_ne : β - algebraMap (ZMod p) F r ≠ 0 :=
            sub_ne_zero.mpr (fun heq => hαd_not_base r heq.symm)
          obtain ⟨y, hy⟩ := trace_mul_nondegenerate p hdiff_ne
          exact hy (hlin y)
        obtain ⟨x₁, hx₁0, hx₁1⟩ := hex₁
        obtain ⟨x₀, hx₀⟩ := trace_nondegenerate_zmod p
        intro ⟨y₁, y₂⟩
        let a : ZMod p := y₁ * (Tr x₀)⁻¹
        let b : ZMod p := (y₂ - a * Tr (β * x₀)) * (Tr (β * x₁))⁻¹
        refine ⟨a • x₀ + b • x₁, ?_⟩
        apply Prod.ext
        · dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          rw [map_add, Tr.map_smul, Tr.map_smul, hx₁0, smul_zero, add_zero, smul_eq_mul]
          dsimp only [a]
          rw [mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
        · dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          have h1 : β * (a • x₀) = a • (β * x₀) := by
            rw [Algebra.smul_def, Algebra.smul_def]; ring
          have h2 : β * (b • x₁) = b • (β * x₁) := by
            rw [Algebra.smul_def, Algebra.smul_def]; ring
          rw [mul_add, h1, h2, map_add, Tr.map_smul, Tr.map_smul, smul_eq_mul, smul_eq_mul]
          dsimp only [b]
          rw [mul_assoc (y₂ - a * Tr (β * x₀)), inv_mul_cancel₀ hx₁1, mul_one, add_sub_cancel]
      have hrhs : ∑ x : F, χ (Tr x) * χ (Tr (β * x)) = 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := L) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        have h1 : ∀ y : ZMod p × ZMod p,
            ∑ x ∈ Finset.univ.filter (fun x : F => L x = y), χ (Tr x) * χ (Tr (β * x)) =
              (Fintype.card (LinearMap.ker L) : ℤ) * (χ y.1 * χ y.2) := by
          intro y
          have hcongr : ∑ x ∈ Finset.univ.filter (fun x : F => L x = y), χ (Tr x) * χ (Tr (β * x)) =
              ∑ _x ∈ Finset.univ.filter (fun x : F => L x = y), (χ y.1 * χ y.2) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hLx := (Finset.mem_filter.mp hx).2
            have h1' : Tr x = y.1 := congrArg Prod.fst hLx
            have h2' : Tr (β * x) = y.2 := congrArg Prod.snd hLx
            rw [h1', h2']
          rw [hcongr, Finset.sum_const, card_fiber_linearMap L hL_surj y, nsmul_eq_mul]
        simp_rw [h1, ← Finset.mul_sum, Fintype.sum_prod_type]
        have hprod0 : ∑ y₁ : ZMod p, ∑ y₂ : ZMod p, χ y₁ * χ y₂ = 0 := by
          simp_rw [← Finset.mul_sum, hχ_sum, mul_zero, Finset.sum_const_zero]
        rw [hprod0, mul_zero]
      have hS0 : S = 0 := mul_left_cancel₀ hp1_ne (by rw [hlift, hrhs, mul_zero])
      rw [hsum_range]
      change (-1 : ℤ) ^ d.val * S = 0
      rw [hS0, mul_zero]

/-! ### Part 5: Assembly — Asymptotic Existence of Weighing Matrices -/

private lemma exists_odd_groupWeighing_sq (k : ℕ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G) (f : G → ℤ),
      Fintype.card G % 2 = 1 ∧ IsGroupWeighing G (k ^ 2) f := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨ZMod 1, inferInstance, inferInstance, inferInstance, fun _ => 0,
        by simp, isGroupWeighing_zero (ZMod 1)⟩
    · by_cases hk1 : k = 1
      · subst hk1
        exact ⟨ZMod 1, inferInstance, inferInstance, inferInstance,
          fun g => if g = 0 then 1 else 0, by simp, isGroupWeighing_delta (ZMod 1)⟩
      · let p := k.minFac
        have hp : Nat.Prime p := Nat.minFac_prime hk1
        have hdvd : p ∣ k := Nat.minFac_dvd k
        let k' := k / p
        have hk'_lt : k' < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) hp.one_lt
        have hk_eq : k = p * k' := (Nat.mul_div_cancel' hdvd).symm
        rcases ih k' hk'_lt with ⟨G₁, _, _, _, f₁, hodd₁, hW₁⟩
        have hp_group : ∃ (G₂ : Type) (_ : AddCommGroup G₂) (_ : Fintype G₂) (_ : DecidableEq G₂)
            (f₂ : G₂ → ℤ), Fintype.card G₂ % 2 = 1 ∧ IsGroupWeighing G₂ (p ^ 2) f₂ := by
          rcases Nat.even_or_odd p with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hp2 : p = 2 := by
              have h2dvd : 2 ∣ p := ⟨t, by omega⟩
              exact ((hp.eq_one_or_self_of_dvd 2 h2dvd).resolve_left (by omega)).symm
            rw [hp2]
            obtain ⟨f₂, hf₂⟩ := seberryWhiteman_two
            exact ⟨ZMod 7, inferInstance, inferInstance, inferInstance, f₂, by decide, hf₂⟩
          · have hp_odd : p % 2 = 1 := by omega
            obtain ⟨f₂, hf₂⟩ := seberryWhiteman_odd_prime p hp hp_odd
            have hm_pos : 0 < p ^ 2 + p + 1 := by positivity
            have : NeZero (p ^ 2 + p + 1) := ⟨Nat.ne_of_gt hm_pos⟩
            have hcard_odd : Fintype.card (ZMod (p ^ 2 + p + 1)) % 2 = 1 := by
              rw [ZMod.card]
              have : (p ^ 2 + p + 1) % 2 = ((p % 2) ^ 2 + p % 2 + 1) % 2 := by
                simp [Nat.add_mod, Nat.pow_mod]
              rw [this, hp_odd]; norm_num
            exact ⟨ZMod (p ^ 2 + p + 1), inferInstance, inferInstance, inferInstance, f₂,
              hcard_odd, hf₂⟩
        rcases hp_group with ⟨G₂, _, _, _, f₂, hodd₂, hW₂⟩
        refine ⟨G₁ × G₂, inferInstance, inferInstance, inferInstance,
          fun x => f₁ x.1 * f₂ x.2, ?_, ?_⟩
        · rw [Fintype.card_prod, Nat.mul_mod, hodd₁, hodd₂]
        · have hsq : k' ^ 2 * p ^ 2 = k ^ 2 := by rw [hk_eq]; ring
          rw [← hsq]
          exact isGroupWeighing_prod hW₁ hW₂

private lemma exists_odd_multiple_four_weighing (w : ℕ) :
    ∃ q : ℕ, q % 2 = 1 ∧ ∃ W, IsWeighingMatrix (n := 4 * q) w W := by
  obtain ⟨a, b, c, d, h4⟩ := Nat.sum_four_squares w
  rcases exists_odd_groupWeighing_sq a with ⟨G₁, _, _, _, f₁, hodd₁, hW₁⟩
  rcases exists_odd_groupWeighing_sq b with ⟨G₂, _, _, _, f₂, hodd₂, hW₂⟩
  rcases exists_odd_groupWeighing_sq c with ⟨G₃, _, _, _, f₃, hodd₃, hW₃⟩
  rcases exists_odd_groupWeighing_sq d with ⟨G₄, _, _, _, f₄, hodd₄, hW₄⟩
  let G := (G₁ × G₂) × (G₃ × G₄)
  have hodd : Fintype.card G % 2 = 1 := by
    dsimp only [G]
    have h12 : (Fintype.card G₁ * Fintype.card G₂) % 2 = 1 := by
      rw [Nat.mul_mod, hodd₁, hodd₂]
    have h34 : (Fintype.card G₃ * Fintype.card G₄) % 2 = 1 := by
      rw [Nat.mul_mod, hodd₃, hodd₄]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Nat.mul_mod, h12, h34]
  let g₁ : G → ℤ := fun x =>
    (f₁ x.1.1 * (if x.1.2 = 0 then 1 else 0)) *
      ((if x.2.1 = 0 then 1 else 0) * (if x.2.2 = 0 then 1 else 0))
  let g₂ : G → ℤ := fun x =>
    ((if x.1.1 = 0 then 1 else 0) * f₂ x.1.2) *
      ((if x.2.1 = 0 then 1 else 0) * (if x.2.2 = 0 then 1 else 0))
  let g₃ : G → ℤ := fun x =>
    ((if x.1.1 = 0 then 1 else 0) * (if x.1.2 = 0 then 1 else 0)) *
      (f₃ x.2.1 * (if x.2.2 = 0 then 1 else 0))
  let g₄ : G → ℤ := fun x =>
    ((if x.1.1 = 0 then 1 else 0) * (if x.1.2 = 0 then 1 else 0)) *
      ((if x.2.1 = 0 then 1 else 0) * f₄ x.2.2)
  have hg₁ : IsGroupWeighing G (a ^ 2) g₁ := by
    have h := isGroupWeighing_prod
      (isGroupWeighing_prod hW₁ (isGroupWeighing_delta G₂))
      (isGroupWeighing_prod (isGroupWeighing_delta G₃) (isGroupWeighing_delta G₄))
    rw [mul_one, mul_one, mul_one] at h
    exact h
  have hg₂ : IsGroupWeighing G (b ^ 2) g₂ := by
    have h := isGroupWeighing_prod
      (isGroupWeighing_prod (isGroupWeighing_delta G₁) hW₂)
      (isGroupWeighing_prod (isGroupWeighing_delta G₃) (isGroupWeighing_delta G₄))
    rw [one_mul, mul_one, mul_one] at h
    exact h
  have hg₃ : IsGroupWeighing G (c ^ 2) g₃ := by
    have h := isGroupWeighing_prod
      (isGroupWeighing_prod (isGroupWeighing_delta G₁) (isGroupWeighing_delta G₂))
      (isGroupWeighing_prod hW₃ (isGroupWeighing_delta G₄))
    rw [one_mul, mul_one, one_mul] at h
    exact h
  have hg₄ : IsGroupWeighing G (d ^ 2) g₄ := by
    have h := isGroupWeighing_prod
      (isGroupWeighing_prod (isGroupWeighing_delta G₁) (isGroupWeighing_delta G₂))
      (isGroupWeighing_prod (isGroupWeighing_delta G₃) hW₄)
    rw [one_mul, one_mul, one_mul] at h
    exact h
  obtain ⟨W, hW⟩ := goethalsSeidel_exists hg₁ hg₂ hg₃ hg₄
  have hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = w := by linarith
  exact ⟨Fintype.card G, hodd, W, hsum ▸ hW⟩

theorem weighing_matrix_conjecture.variants.asymptotic (w : ℕ) :
    ∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  obtain ⟨W₁, hW₁, _⟩ := exists_two_pow_weighing w
  obtain ⟨q, hq_odd, W₂, hW₂⟩ := exists_odd_multiple_four_weighing w
  have hx_pos : 0 < 2 ^ w := Nat.pos_of_ne_zero (pow_ne_zero w (by norm_num))
  have hy_pos : 0 < q := by omega
  have hcop : Nat.Coprime (2 ^ w) q := by
    refine Nat.Coprime.pow_left w ?_
    rw [Nat.coprime_two_left]
    exact Nat.odd_iff.mpr hq_odd
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ w * q, fun m hm => ?_⟩
  obtain ⟨a, b, hab⟩ := sylvester_coin hx_pos hy_pos hcop hm
  obtain ⟨Wa, hWa⟩ := isWeighingMatrix_nsmul_order ⟨W₁, hW₁⟩ a
  obtain ⟨Wb, hWb⟩ := isWeighingMatrix_nsmul_order ⟨W₂, hW₂⟩ b
  obtain ⟨W, hW⟩ := isWeighingMatrix_directSum hWa hWb
  have hord : a * (4 * 2 ^ w) + b * (4 * q) = 4 * m := by
    calc a * (4 * 2 ^ w) + b * (4 * q) = 4 * (a * 2 ^ w + b * q) := by ring
      _ = 4 * m := by rw [hab]
  exact hord ▸ ⟨W, hW⟩

end WeighingMatrix

#print axioms WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic
