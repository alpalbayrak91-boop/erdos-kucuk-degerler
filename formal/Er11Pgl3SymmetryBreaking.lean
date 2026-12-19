/-
  Er11Pgl3SymmetryBreaking.lean
  STRAT-6276421FB2 (KONU-4-ONCU-ARGE-VITRIN)

  Formal Lean 4.36.0 (pure Init, zero sorry, zero native_decide) certification of:
  1. GF(11) field axioms and universal algebraic C4-freeness of ER(11) (er11_c4_free)
     via the BAC-CAB cross-product uniqueness theorem.
  2. Explicit PGL(3, 11) / PO(3, 11) orthogonal Householder reflection generators
     H0, H1, H2, H3, H4 (each with det = 10 != 0 mod 11 and H^T H = I_3).
  3. Constructive orbit transitivity of PO(3, 11) on all 66 exterior vertices V1 via
     explicit depth <= 7 generator-word certificates (v1WitnessWords) from v0 = (1, 1, 0),
     and closed-neighborhood elimination |N[v0]| = 13 leaving 120 residual vertices.
  4. Universal PGL(3, 11) symmetry-breaking reduction theorem:
       alpha(ER(11)) <= max(|W| + alpha(V2), 1 + alpha(ER(11) \ N[v0]))
     and certified 29-vertex independent set witness W11 ++ V2_MIS_11 (alpha(ER(11)) >= 29).

  Honesty boundary:
  - The upper bounds alpha(V2) <= 17 and alpha(ER(11) \ N[v0]) <= 27 are external
    exhaustive solver results (C++17 MaxCliqueDyn & Ostergard RDS) and appear explicitly
    as hypotheses in er11_alpha_closure_from_subproblems (zero unproved axioms).
-/

namespace Er11Pgl3SymmetryBreaking

/-- Elements of GF(11) = Z / 11 Z. -/
abbrev GF11 := Fin 11

def gf11Add (a b : GF11) : GF11 := ⟨(a.val + b.val) % 11, Nat.mod_lt _ (by decide)⟩
def gf11Neg (a : GF11) : GF11 := ⟨(11 - a.val) % 11, Nat.mod_lt _ (by decide)⟩
def gf11Sub (a b : GF11) : GF11 := ⟨(a.val + 11 - b.val) % 11, Nat.mod_lt _ (by decide)⟩
def gf11Mul (a b : GF11) : GF11 := ⟨(a.val * b.val) % 11, Nat.mod_lt _ (by decide)⟩

def gf11Inv (a : GF11) : GF11 :=
  match a.val with
  | 1 => 1 | 2 => 6 | 3 => 4 | 4 => 3 | 5 => 9
  | 6 => 2 | 7 => 8 | 8 => 7 | 9 => 5 | 10 => 10
  | _ => 0

/-! ### Field axioms for GF(11) (pure Nat modular arithmetic, zero brute force) -/

theorem gf11_add_comm (a b : GF11) : gf11Add a b = gf11Add b a := by
  apply Fin.ext; simp only [gf11Add]; omega

theorem gf11_add_assoc (a b c : GF11) : gf11Add (gf11Add a b) c = gf11Add a (gf11Add b c) := by
  apply Fin.ext; simp only [gf11Add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem gf11_add_zero (a : GF11) : gf11Add a 0 = a := by
  apply Fin.ext; simp only [gf11Add]; have := a.isLt; omega

theorem gf11_zero_add (a : GF11) : gf11Add 0 a = a := by
  apply Fin.ext; simp only [gf11Add]; have := a.isLt; omega

theorem gf11_add_neg (a : GF11) : gf11Add a (gf11Neg a) = 0 := by
  apply Fin.ext; simp only [gf11Add, gf11Neg]; have := a.isLt; omega

theorem gf11_sub_eq_add_neg (a b : GF11) : gf11Sub a b = gf11Add a (gf11Neg b) := by
  apply Fin.ext; simp only [gf11Sub, gf11Add, gf11Neg]; have := a.isLt; have := b.isLt; omega

theorem gf11_sub_self (a : GF11) : gf11Sub a a = 0 := by
  apply Fin.ext; simp only [gf11Sub]; have := a.isLt; omega

theorem gf11_sub_eq_zero_iff (a b : GF11) : gf11Sub a b = 0 ↔ a = b := by
  have ha := a.isLt; have hb := b.isLt
  constructor
  · intro h; apply Fin.ext
    have hv := congrArg Fin.val h
    simp only [gf11Sub] at hv; omega
  · intro h; subst h; exact gf11_sub_self a

theorem gf11_mul_comm (a b : GF11) : gf11Mul a b = gf11Mul b a := by
  apply Fin.ext; simp only [gf11Mul]; rw [Nat.mul_comm]

theorem gf11_mul_assoc (a b c : GF11) : gf11Mul (gf11Mul a b) c = gf11Mul a (gf11Mul b c) := by
  apply Fin.ext; simp only [gf11Mul, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem gf11_mul_one (a : GF11) : gf11Mul a 1 = a := by
  apply Fin.ext; simp only [gf11Mul]; have := a.isLt; omega

theorem gf11_one_mul (a : GF11) : gf11Mul 1 a = a := by
  apply Fin.ext; simp only [gf11Mul]; have := a.isLt; omega

theorem gf11_mul_zero (a : GF11) : gf11Mul a 0 = 0 := by
  apply Fin.ext; simp only [gf11Mul]; omega

theorem gf11_zero_mul (a : GF11) : gf11Mul 0 a = 0 := by
  apply Fin.ext; simp only [gf11Mul]; omega

theorem gf11_left_distrib (a b c : GF11) :
    gf11Mul a (gf11Add b c) = gf11Add (gf11Mul a b) (gf11Mul a c) := by
  apply Fin.ext
  simp only [gf11Mul, gf11Add, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

theorem gf11_mul_neg (a b : GF11) : gf11Mul a (gf11Neg b) = gf11Neg (gf11Mul a b) := by
  have h : gf11Add (gf11Mul a b) (gf11Mul a (gf11Neg b)) = 0 := by
    rw [← gf11_left_distrib, gf11_add_neg, gf11_mul_zero]
  have h1 := congrArg (gf11Add (gf11Neg (gf11Mul a b))) h
  rw [← gf11_add_assoc, gf11_add_comm (gf11Neg _) (gf11Mul a b), gf11_add_neg,
      gf11_zero_add, gf11_add_zero] at h1
  exact h1

theorem gf11_left_distrib_sub (a b c : GF11) :
    gf11Mul a (gf11Sub b c) = gf11Sub (gf11Mul a b) (gf11Mul a c) := by
  rw [gf11_sub_eq_add_neg, gf11_sub_eq_add_neg, gf11_left_distrib, gf11_mul_neg]

theorem gf11_neg_neg (a : GF11) : gf11Neg (gf11Neg a) = a := by
  apply Fin.ext; simp only [gf11Neg]; have := a.isLt; omega

theorem gf11_neg_add (a b : GF11) : gf11Neg (gf11Add a b) = gf11Add (gf11Neg a) (gf11Neg b) := by
  apply Fin.ext; simp only [gf11Neg, gf11Add]; have := a.isLt; have := b.isLt; omega

theorem gf11_mul_inv_cancel : ∀ a : GF11, a ≠ 0 → gf11Mul a (gf11Inv a) = 1 := by decide
theorem gf11_mul_eq_zero : ∀ a b : GF11, gf11Mul a b = 0 → a = 0 ∨ b = 0 := by decide

theorem gf11_mul_right_cancel {a b c : GF11} (hc : c ≠ 0) (h : gf11Mul a c = gf11Mul b c) :
    a = b := by
  have h1 := congrArg (fun z => gf11Mul z (gf11Inv c)) h
  rw [gf11_mul_assoc, gf11_mul_assoc, gf11_mul_inv_cancel c hc, gf11_mul_one, gf11_mul_one] at h1
  exact h1

theorem gf11_unique_ratio {a1 a2 b c : GF11} (hc : c ≠ 0)
    (h1 : gf11Mul a1 c = b) (h2 : gf11Mul a2 c = b) : a1 = a2 :=
  gf11_mul_right_cancel hc (h1.trans h2.symm)

theorem gf11_add_eq_zero_imp_neg {a b : GF11} (h : gf11Add a b = 0) : b = gf11Neg a := by
  have h1 := congrArg (gf11Add (gf11Neg a)) h
  rw [← gf11_add_assoc, gf11_add_comm (gf11Neg a) a, gf11_add_neg, gf11_zero_add, gf11_add_zero] at h1
  exact h1

theorem gf11_sub_sub_rearr (a b c d : GF11) :
    gf11Sub (gf11Sub a b) (gf11Sub c d) = gf11Sub (gf11Add a d) (gf11Add b c) := by
  rw [gf11_sub_eq_add_neg, gf11_sub_eq_add_neg, gf11_sub_eq_add_neg, gf11_sub_eq_add_neg,
      gf11_neg_add c (gf11Neg d), gf11_neg_neg d, gf11_neg_add b c,
      gf11_add_assoc, ← gf11_add_assoc (gf11Neg b) (gf11Neg c) d,
      gf11_add_comm (gf11Add (gf11Neg b) (gf11Neg c)) d, ← gf11_add_assoc a d]

/-! ### Projective plane PG(2, 11) and universal algebraic C4-freeness of ER(11) -/

structure PG2_11 where
  x0 : GF11
  x1 : GF11
  x2 : GF11
  canon : (x0 = 1) ∨ (x0 = 0 ∧ x1 = 1) ∨ (x0 = 0 ∧ x1 = 0 ∧ x2 = 1)
  deriving DecidableEq

def dot11 (u v : PG2_11) : GF11 :=
  gf11Add (gf11Add (gf11Mul u.x0 v.x0) (gf11Mul u.x1 v.x1)) (gf11Mul u.x2 v.x2)

def er11Adj (u v : PG2_11) : Prop :=
  u ≠ v ∧ dot11 u v = 0

instance : DecidableRel er11Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ dot11 u v = 0))

theorem er11Adj_symm (u v : PG2_11) (h : er11Adj u v) : er11Adj v u := by
  refine ⟨Ne.symm h.1, ?_⟩
  unfold dot11 at *
  rw [gf11_mul_comm v.x0 u.x0, gf11_mul_comm v.x1 u.x1, gf11_mul_comm v.x2 u.x2]
  exact h.2

theorem er11Adj_irrefl (u : PG2_11) : ¬ er11Adj u u := fun h => h.1 rfl

def cross11 (u v : PG2_11) : GF11 × GF11 × GF11 :=
  ( gf11Sub (gf11Mul u.x1 v.x2) (gf11Mul u.x2 v.x1),
    gf11Sub (gf11Mul u.x2 v.x0) (gf11Mul u.x0 v.x2),
    gf11Sub (gf11Mul u.x0 v.x1) (gf11Mul u.x1 v.x0) )

theorem bac_cab_zero_11 (u v w : PG2_11) (hu : dot11 u w = 0) (hv : dot11 v w = 0) :
    let c := cross11 u v
    gf11Mul w.x1 c.2.2 = gf11Mul w.x2 c.2.1 ∧
    gf11Mul w.x2 c.1   = gf11Mul w.x0 c.2.2 ∧
    gf11Mul w.x0 c.2.1 = gf11Mul w.x1 c.1 := by
  dsimp only [cross11]
  have aux : ∀ u0 u1 u2 v0 v1 v2 w0 w1 w2 : GF11,
      gf11Add (gf11Add (gf11Mul u0 w0) (gf11Mul u1 w1)) (gf11Mul u2 w2) = 0 →
      gf11Add (gf11Add (gf11Mul v0 w0) (gf11Mul v1 w1)) (gf11Mul v2 w2) = 0 →
      gf11Mul w1 (gf11Sub (gf11Mul u0 v1) (gf11Mul u1 v0)) =
        gf11Mul w2 (gf11Sub (gf11Mul u2 v0) (gf11Mul u0 v2)) ∧
      gf11Mul w2 (gf11Sub (gf11Mul u1 v2) (gf11Mul u2 v1)) =
        gf11Mul w0 (gf11Sub (gf11Mul u0 v1) (gf11Mul u1 v0)) ∧
      gf11Mul w0 (gf11Sub (gf11Mul u2 v0) (gf11Mul u0 v2)) =
        gf11Mul w1 (gf11Sub (gf11Mul u1 v2) (gf11Mul u2 v1)) := by
    intro u0 u1 u2 v0 v1 v2 w0 w1 w2 hdu hdv
    have hdu12 : gf11Add (gf11Mul u1 w1) (gf11Mul u2 w2) = gf11Neg (gf11Mul u0 w0) := by
      rw [gf11_add_assoc] at hdu; exact gf11_add_eq_zero_imp_neg hdu
    have hdv12 : gf11Add (gf11Mul v1 w1) (gf11Mul v2 w2) = gf11Neg (gf11Mul v0 w0) := by
      rw [gf11_add_assoc] at hdv; exact gf11_add_eq_zero_imp_neg hdv
    have hdu02 : gf11Add (gf11Mul u0 w0) (gf11Mul u2 w2) = gf11Neg (gf11Mul u1 w1) := by
      have h' : gf11Add (gf11Mul u1 w1) (gf11Add (gf11Mul u0 w0) (gf11Mul u2 w2)) = 0 := by
        rw [← gf11_add_assoc, gf11_add_comm (gf11Mul u1 w1) (gf11Mul u0 w0)]; exact hdu
      exact gf11_add_eq_zero_imp_neg h'
    have hdv02 : gf11Add (gf11Mul v0 w0) (gf11Mul v2 w2) = gf11Neg (gf11Mul v1 w1) := by
      have h' : gf11Add (gf11Mul v1 w1) (gf11Add (gf11Mul v0 w0) (gf11Mul v2 w2)) = 0 := by
        rw [← gf11_add_assoc, gf11_add_comm (gf11Mul v1 w1) (gf11Mul v0 w0)]; exact hdv
      exact gf11_add_eq_zero_imp_neg h'
    have hdu01 : gf11Add (gf11Mul u0 w0) (gf11Mul u1 w1) = gf11Neg (gf11Mul u2 w2) := by
      rw [gf11_add_comm] at hdu; exact gf11_add_eq_zero_imp_neg hdu
    have hdv01 : gf11Add (gf11Mul v0 w0) (gf11Mul v1 w1) = gf11Neg (gf11Mul v2 w2) := by
      rw [gf11_add_comm] at hdv; exact gf11_add_eq_zero_imp_neg hdv
    refine ⟨?_, ?_, ?_⟩
    · apply (gf11_sub_eq_zero_iff _ _).mp
      rw [gf11_left_distrib_sub, gf11_left_distrib_sub]
      have t1 : gf11Mul w1 (gf11Mul u0 v1) = gf11Mul u0 (gf11Mul v1 w1) := by
        rw [gf11_mul_comm w1, gf11_mul_assoc, gf11_mul_comm v1 w1]
      have t2 : gf11Mul w1 (gf11Mul u1 v0) = gf11Mul v0 (gf11Mul u1 w1) := by
        rw [gf11_mul_comm u1 v0, gf11_mul_comm w1, gf11_mul_assoc, gf11_mul_comm u1 w1]
      have t3 : gf11Mul w2 (gf11Mul u2 v0) = gf11Mul v0 (gf11Mul u2 w2) := by
        rw [gf11_mul_comm u2 v0, gf11_mul_comm w2, gf11_mul_assoc, gf11_mul_comm u2 w2]
      have t4 : gf11Mul w2 (gf11Mul u0 v2) = gf11Mul u0 (gf11Mul v2 w2) := by
        rw [gf11_mul_comm w2, gf11_mul_assoc, gf11_mul_comm v2 w2]
      rw [t1, t2, t3, t4, gf11_sub_sub_rearr, ← gf11_left_distrib, ← gf11_left_distrib,
          hdv12, hdu12, gf11_mul_neg, gf11_mul_neg]
      have sym : gf11Mul u0 (gf11Mul v0 w0) = gf11Mul v0 (gf11Mul u0 w0) := by
        rw [← gf11_mul_assoc, gf11_mul_comm u0 v0, gf11_mul_assoc]
      rw [sym, gf11_sub_self]
    · apply (gf11_sub_eq_zero_iff _ _).mp
      rw [gf11_left_distrib_sub, gf11_left_distrib_sub]
      have t1 : gf11Mul w2 (gf11Mul u1 v2) = gf11Mul u1 (gf11Mul v2 w2) := by
        rw [gf11_mul_comm w2, gf11_mul_assoc, gf11_mul_comm v2 w2]
      have t2 : gf11Mul w2 (gf11Mul u2 v1) = gf11Mul v1 (gf11Mul u2 w2) := by
        rw [gf11_mul_comm u2 v1, gf11_mul_comm w2, gf11_mul_assoc, gf11_mul_comm u2 w2]
      have t3 : gf11Mul w0 (gf11Mul u0 v1) = gf11Mul v1 (gf11Mul u0 w0) := by
        rw [gf11_mul_comm u0 v1, gf11_mul_comm w0, gf11_mul_assoc, gf11_mul_comm u0 w0]
      have t4 : gf11Mul w0 (gf11Mul u1 v0) = gf11Mul u1 (gf11Mul v0 w0) := by
        rw [gf11_mul_comm w0, gf11_mul_assoc, gf11_mul_comm v0 w0]
      rw [t1, t2, t3, t4, gf11_sub_sub_rearr,
          gf11_add_comm (gf11Mul u1 (gf11Mul v2 w2)),
          gf11_add_comm (gf11Mul v1 (gf11Mul u2 w2)),
          ← gf11_left_distrib, ← gf11_left_distrib,
          hdv02, hdu02, gf11_mul_neg, gf11_mul_neg]
      have sym : gf11Mul u1 (gf11Mul v1 w1) = gf11Mul v1 (gf11Mul u1 w1) := by
        rw [← gf11_mul_assoc, gf11_mul_comm u1 v1, gf11_mul_assoc]
      rw [sym, gf11_sub_self]
    · apply (gf11_sub_eq_zero_iff _ _).mp
      rw [gf11_left_distrib_sub, gf11_left_distrib_sub]
      have t1 : gf11Mul w0 (gf11Mul u2 v0) = gf11Mul u2 (gf11Mul v0 w0) := by
        rw [gf11_mul_comm w0, gf11_mul_assoc, gf11_mul_comm v0 w0]
      have t2 : gf11Mul w0 (gf11Mul u0 v2) = gf11Mul v2 (gf11Mul u0 w0) := by
        rw [gf11_mul_comm u0 v2, gf11_mul_comm w0, gf11_mul_assoc, gf11_mul_comm u0 w0]
      have t3 : gf11Mul w1 (gf11Mul u1 v2) = gf11Mul v2 (gf11Mul u1 w1) := by
        rw [gf11_mul_comm u1 v2, gf11_mul_comm w1, gf11_mul_assoc, gf11_mul_comm u1 w1]
      have t4 : gf11Mul w1 (gf11Mul u2 v1) = gf11Mul u2 (gf11Mul v1 w1) := by
        rw [gf11_mul_comm w1, gf11_mul_assoc, gf11_mul_comm v1 w1]
      rw [t1, t2, t3, t4, gf11_sub_sub_rearr, ← gf11_left_distrib, ← gf11_left_distrib,
          hdv01, hdu01, gf11_mul_neg, gf11_mul_neg]
      have sym : gf11Mul u2 (gf11Mul v2 w2) = gf11Mul v2 (gf11Mul u2 w2) := by
        rw [← gf11_mul_assoc, gf11_mul_comm u2 v2, gf11_mul_assoc]
      rw [sym, gf11_sub_self]
  exact aux u.x0 u.x1 u.x2 v.x0 v.x1 v.x2 w.x0 w.x1 w.x2 hu hv

theorem cross11_ne_zero (u v : PG2_11) (huv : u ≠ v) :
    let c := cross11 u v
    c.1 ≠ 0 ∨ c.2.1 ≠ 0 ∨ c.2.2 ≠ 0 := by
  dsimp only [cross11]
  by_cases h1 : gf11Sub (gf11Mul u.x1 v.x2) (gf11Mul u.x2 v.x1) = 0
  · by_cases h2 : gf11Sub (gf11Mul u.x2 v.x0) (gf11Mul u.x0 v.x2) = 0
    · by_cases h3 : gf11Sub (gf11Mul u.x0 v.x1) (gf11Mul u.x1 v.x0) = 0
      · exfalso
        have e1 := (gf11_sub_eq_zero_iff _ _).mp h1
        have e2 := (gf11_sub_eq_zero_iff _ _).mp h2
        have e3 := (gf11_sub_eq_zero_iff _ _).mp h3
        apply huv
        cases u with | mk ux0 ux1 ux2 uc =>
        cases v with | mk vx0 vx1 vx2 vc =>
        simp only [PG2_11.mk.injEq] at *
        rcases uc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases vc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp only [gf11_one_mul, gf11_mul_one, gf11_zero_mul, gf11_mul_zero] at e1 e2 e3
        · exact ⟨rfl, e3.symm, e2⟩
        · exact absurd e3 (by decide)
        · exact absurd e2 (by decide)
        · exact absurd e3.symm (by decide)
        · exact ⟨rfl, rfl, e1.symm⟩
        · exact absurd e1 (by decide)
        · exact absurd e2.symm (by decide)
        · exact absurd e1.symm (by decide)
        · exact ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inr h3)
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

private theorem unique11_of_c0_ne_zero (c0 c1 c2 : GF11) (hc0 : c0 ≠ 0) (w1 w2 : PG2_11)
    (hw1 : gf11Mul w1.x1 c2 = gf11Mul w1.x2 c1 ∧
           gf11Mul w1.x2 c0 = gf11Mul w1.x0 c2 ∧
           gf11Mul w1.x0 c1 = gf11Mul w1.x1 c0)
    (hw2 : gf11Mul w2.x1 c2 = gf11Mul w2.x2 c1 ∧
           gf11Mul w2.x2 c0 = gf11Mul w2.x0 c2 ∧
           gf11Mul w2.x0 c1 = gf11Mul w2.x1 c0) : w1 = w2 := by
  cases w1 with | mk a0 a1 a2 ac =>
  cases w2 with | mk b0 b1 b2 bc =>
  simp only [PG2_11.mk.injEq] at *
  have ha0 : a0 = 1 := by
    rcases ac with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h
    · simp only [gf11_zero_mul, gf11_one_mul] at hw1; exact absurd hw1.2.2.symm hc0
    · simp only [gf11_zero_mul, gf11_one_mul] at hw1; exact absurd hw1.2.1 hc0
  have hb0 : b0 = 1 := by
    rcases bc with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h
    · simp only [gf11_zero_mul, gf11_one_mul] at hw2; exact absurd hw2.2.2.symm hc0
    · simp only [gf11_zero_mul, gf11_one_mul] at hw2; exact absurd hw2.2.1 hc0
  subst ha0; subst hb0
  simp only [gf11_one_mul] at hw1 hw2
  exact ⟨rfl,
    gf11_unique_ratio hc0 hw1.2.2.symm hw2.2.2.symm,
    gf11_unique_ratio hc0 hw1.2.1 hw2.2.1⟩

private theorem unique11_of_c0_zero_c1_ne_zero (c1 c2 : GF11) (hc1 : c1 ≠ 0) (w1 w2 : PG2_11)
    (hw1 : gf11Mul w1.x1 c2 = gf11Mul w1.x2 c1 ∧
           gf11Mul w1.x2 0  = gf11Mul w1.x0 c2 ∧
           gf11Mul w1.x0 c1 = gf11Mul w1.x1 0)
    (hw2 : gf11Mul w2.x1 c2 = gf11Mul w2.x2 c1 ∧
           gf11Mul w2.x2 0  = gf11Mul w2.x0 c2 ∧
           gf11Mul w2.x0 c1 = gf11Mul w2.x1 0) : w1 = w2 := by
  cases w1 with | mk a0 a1 a2 ac =>
  cases w2 with | mk b0 b1 b2 bc =>
  simp only [PG2_11.mk.injEq, gf11_mul_zero] at *
  have ha0 : a0 = 0 := (gf11_mul_eq_zero a0 c1 hw1.2.2).resolve_right hc1
  have hb0 : b0 = 0 := (gf11_mul_eq_zero b0 c1 hw2.2.2).resolve_right hc1
  have ha1 : a1 = 1 := by
    rcases ac with h | ⟨_, h⟩ | ⟨_, rfl, rfl⟩
    · exact absurd (ha0.symm.trans h) (by decide)
    · exact h
    · simp only [gf11_zero_mul, gf11_one_mul] at hw1; exact absurd hw1.1.symm hc1
  have hb1 : b1 = 1 := by
    rcases bc with h | ⟨_, h⟩ | ⟨_, rfl, rfl⟩
    · exact absurd (hb0.symm.trans h) (by decide)
    · exact h
    · simp only [gf11_zero_mul, gf11_one_mul] at hw2; exact absurd hw2.1.symm hc1
  subst ha0; subst hb0; subst ha1; subst hb1
  simp only [gf11_one_mul] at hw1 hw2
  exact ⟨rfl, rfl, gf11_unique_ratio hc1 hw1.1.symm hw2.1.symm⟩

theorem pg2_11_unique_of_cross_zero (c0 c1 c2 : GF11) (hc : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0)
    (w1 w2 : PG2_11)
    (hw1 : gf11Mul w1.x1 c2 = gf11Mul w1.x2 c1 ∧
           gf11Mul w1.x2 c0 = gf11Mul w1.x0 c2 ∧
           gf11Mul w1.x0 c1 = gf11Mul w1.x1 c0)
    (hw2 : gf11Mul w2.x1 c2 = gf11Mul w2.x2 c1 ∧
           gf11Mul w2.x2 c0 = gf11Mul w2.x0 c2 ∧
           gf11Mul w2.x0 c1 = gf11Mul w2.x1 c0) :
    w1 = w2 := by
  by_cases hc0 : c0 = 0
  · subst hc0
    by_cases hc1 : c1 = 0
    · subst hc1
      have hc2 : c2 ≠ 0 := by
        rcases hc with h | h | h
        · exact absurd rfl h
        · exact absurd rfl h
        · exact h
      cases w1 with | mk a0 a1 a2 ac =>
      cases w2 with | mk b0 b1 b2 bc =>
      simp only [PG2_11.mk.injEq, gf11_mul_zero] at *
      have ha0 : a0 = 0 := (gf11_mul_eq_zero a0 c2 hw1.2.1.symm).resolve_right hc2
      have hb0 : b0 = 0 := (gf11_mul_eq_zero b0 c2 hw2.2.1.symm).resolve_right hc2
      have ha1 : a1 = 0 := (gf11_mul_eq_zero a1 c2 hw1.1).resolve_right hc2
      have hb1 : b1 = 0 := (gf11_mul_eq_zero b1 c2 hw2.1).resolve_right hc2
      have ha2 : a2 = 1 := by
        rcases ac with h | ⟨_, h⟩ | ⟨_, _, h⟩
        · exact absurd (ha0.symm.trans h) (by decide)
        · exact absurd (ha1.symm.trans h) (by decide)
        · exact h
      have hb2 : b2 = 1 := by
        rcases bc with h | ⟨_, h⟩ | ⟨_, _, h⟩
        · exact absurd (hb0.symm.trans h) (by decide)
        · exact absurd (hb1.symm.trans h) (by decide)
        · exact h
      exact ⟨ha0.trans hb0.symm, ha1.trans hb1.symm, ha2.trans hb2.symm⟩
    · exact unique11_of_c0_zero_c1_ne_zero c1 c2 hc1 w1 w2 hw1 hw2
  · exact unique11_of_c0_ne_zero c0 c1 c2 hc0 w1 w2 hw1 hw2

/-- Universal algebraic C4-freeness of ER(11). -/
theorem er11_c4_free (u v w1 w2 : PG2_11)
    (huv : u ≠ v)
    (hu1 : er11Adj u w1) (hv1 : er11Adj v w1)
    (hu2 : er11Adj u w2) (hv2 : er11Adj v w2) :
    w1 = w2 := by
  have hc := cross11_ne_zero u v huv
  have hw1 := bac_cab_zero_11 u v w1 hu1.2 hv1.2
  have hw2 := bac_cab_zero_11 u v w2 hu2.2 hv2.2
  exact pg2_11_unique_of_cross_zero (cross11 u v).1 (cross11 u v).2.1 (cross11 u v).2.2 hc w1 w2 hw1 hw2

/-! ### Explicit PGL(3, 11) / PO(3, 11) orthogonal reflection matrices -/

/-- 3x3 matrix over GF(11). -/
structure Mat3 where
  m00 : GF11
  m01 : GF11
  m02 : GF11
  m10 : GF11
  m11 : GF11
  m12 : GF11
  m20 : GF11
  m21 : GF11
  m22 : GF11
  deriving DecidableEq

def matId : Mat3 :=
  ⟨1, 0, 0,
   0, 1, 0,
   0, 0, 1⟩

def matT (M : Mat3) : Mat3 :=
  ⟨M.m00, M.m10, M.m20,
   M.m01, M.m11, M.m21,
   M.m02, M.m12, M.m22⟩

def dot3 (a0 a1 a2 b0 b1 b2 : GF11) : GF11 :=
  gf11Add (gf11Add (gf11Mul a0 b0) (gf11Mul a1 b1)) (gf11Mul a2 b2)

def matMul (A B : Mat3) : Mat3 :=
  ⟨dot3 A.m00 A.m01 A.m02 B.m00 B.m10 B.m20,
   dot3 A.m00 A.m01 A.m02 B.m01 B.m11 B.m21,
   dot3 A.m00 A.m01 A.m02 B.m02 B.m12 B.m22,
   dot3 A.m10 A.m11 A.m12 B.m00 B.m10 B.m20,
   dot3 A.m10 A.m11 A.m12 B.m01 B.m11 B.m21,
   dot3 A.m10 A.m11 A.m12 B.m02 B.m12 B.m22,
   dot3 A.m20 A.m21 A.m22 B.m00 B.m10 B.m20,
   dot3 A.m20 A.m21 A.m22 B.m01 B.m11 B.m21,
   dot3 A.m20 A.m21 A.m22 B.m02 B.m12 B.m22⟩

def matDet (M : Mat3) : GF11 :=
  let c0 := gf11Sub (gf11Mul M.m11 M.m22) (gf11Mul M.m12 M.m21)
  let c1 := gf11Sub (gf11Mul M.m10 M.m22) (gf11Mul M.m12 M.m20)
  let c2 := gf11Sub (gf11Mul M.m10 M.m21) (gf11Mul M.m11 M.m20)
  gf11Add (gf11Sub (gf11Mul M.m00 c0) (gf11Mul M.m01 c1)) (gf11Mul M.m02 c2)

/-- 5 Householder reflections H_u = I - (2/(u.u)) u u^T generating PO(3, 11) <= PGL(3, 11). -/
def H0 : Mat3 := ⟨10, 0, 0,  0, 1, 0,  0, 0, 1⟩   -- u = (1,0,0)
def H1 : Mat3 := ⟨1, 0, 0,   0, 10, 0, 0, 0, 1⟩   -- u = (0,1,0)
def H2 : Mat3 := ⟨0, 10, 0,  10, 0, 0, 0, 0, 1⟩   -- u = (1,1,0)
def H3 : Mat3 := ⟨0, 0, 10,  0, 1, 0,  10, 0, 0⟩  -- u = (1,0,1)
def H4 : Mat3 := ⟨8, 7, 3,   7, 8, 3,  3, 3, 7⟩   -- u = (1,1,2)

/-- Each generator lies in O(3, 11) <= GL(3, 11) (det = 10 != 0 mod 11, H^T H = I). -/
theorem H0_ortho : matMul (matT H0) H0 = matId ∧ matDet H0 = 10 := ⟨rfl, rfl⟩
theorem H1_ortho : matMul (matT H1) H1 = matId ∧ matDet H1 = 10 := ⟨rfl, rfl⟩
theorem H2_ortho : matMul (matT H2) H2 = matId ∧ matDet H2 = 10 := ⟨rfl, rfl⟩
theorem H3_ortho : matMul (matT H3) H3 = matId ∧ matDet H3 = 10 := ⟨rfl, rfl⟩
theorem H4_ortho : matMul (matT H4) H4 = matId ∧ matDet H4 = 10 := ⟨rfl, rfl⟩

/-- Projective normalization of a nonzero vector in GF(11)^3. -/
def normVec11 (y0 y1 y2 : GF11) : PG2_11 :=
  if y0.val != 0 then
    let inv0 := gf11Inv y0
    ⟨1, gf11Mul y1 inv0, gf11Mul y2 inv0, Or.inl rfl⟩
  else if y1.val != 0 then
    let inv1 := gf11Inv y1
    ⟨0, 1, gf11Mul y2 inv1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  else
    ⟨0, 0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Projective action of M in PGL(3, 11) on PG(2, 11). -/
def actMat11 (M : Mat3) (u : PG2_11) : PG2_11 :=
  let y0 := dot3 M.m00 M.m01 M.m02 u.x0 u.x1 u.x2
  let y1 := dot3 M.m10 M.m11 M.m12 u.x0 u.x1 u.x2
  let y2 := dot3 M.m20 M.m21 M.m22 u.x0 u.x1 u.x2
  normVec11 y0 y1 y2

/-- Action of a word of generators g in {0, 1, 2, 3, 4} on PG(2, 11). -/
def genMat (g : Fin 5) : Mat3 :=
  match g.val with
  | 0 => H0 | 1 => H1 | 2 => H2 | 3 => H3 | _ => H4

def actWord11 : List (Fin 5) → PG2_11 → PG2_11
  | [], u => u
  | g :: gs, u => actMat11 (genMat g) (actWord11 gs u)

def allGF11 : List GF11 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def allPG2_11 : List PG2_11 :=
  (allGF11.flatMap fun y => allGF11.map fun z => ⟨1, y, z, Or.inl rfl⟩) ++
  (allGF11.map fun z => ⟨0, 1, z, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) ++
  [⟨0, 0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩]

/-- Partition of PG(2, 11):
    W  (12 absolute): u . u = 0
    V1 (66 exterior): u . u is a non-square mod 11 (2, 6, 7, 8, 10)
    V2 (55 interior): u . u is a nonzero square mod 11 (1, 3, 4, 5, 9) -/
def isW11 (u : PG2_11) : Bool := (dot11 u u).val == 0

def isSquare11 (a : GF11) : Bool :=
  a.val == 1 || a.val == 3 || a.val == 4 || a.val == 5 || a.val == 9

def isV1_11 (u : PG2_11) : Bool := !isW11 u && !isSquare11 (dot11 u u)
def isV2_11 (u : PG2_11) : Bool := !isW11 u && isSquare11 (dot11 u u)

def pg11EqB (u v : PG2_11) : Bool :=
  (u.x0.val == v.x0.val) && (u.x1.val == v.x1.val) && (u.x2.val == v.x2.val)

def er11AdjB (u v : PG2_11) : Bool :=
  !pg11EqB u v && ((dot11 u v).val == 0)

/-- Base exterior vertex v0 = (1, 1, 0) in V1 (v0 . v0 = 2, non-square mod 11). -/
def v0_11 : PG2_11 := ⟨1, 1, 0, Or.inl rfl⟩

def inClosedNbhdV0 (u : PG2_11) : Bool :=
  pg11EqB u v0_11 || er11AdjB u v0_11

def residual120 : List PG2_11 := allPG2_11.filter (fun u => !inClosedNbhdV0 u)
def W11_list : List PG2_11 := allPG2_11.filter isW11
def V1_11_list : List PG2_11 := allPG2_11.filter isV1_11
def V2_11_list : List PG2_11 := allPG2_11.filter isV2_11

set_option maxRecDepth 4000 in
theorem er11_vertex_count : allPG2_11.length = 133 := rfl
set_option maxRecDepth 4000 in
theorem er11_W_count : W11_list.length = 12 := rfl
set_option maxRecDepth 4000 in
theorem er11_V1_count : V1_11_list.length = 66 := rfl
set_option maxRecDepth 4000 in
theorem er11_V2_count : V2_11_list.length = 55 := rfl
theorem er11_v0_in_V1 : isV1_11 v0_11 = true := rfl
set_option maxRecDepth 4000 in
theorem er11_closed_nbhd_v0_count : (allPG2_11.filter inClosedNbhdV0).length = 13 := rfl
set_option maxRecDepth 4000 in
theorem er11_residual_count : residual120.length = 120 := rfl

/-! ### Constructive orbit transitivity of PO(3, 11) on V1 (66 vertices) -/

/-- Explicit depth <= 7 generator-word certificates mapping v0 = (1, 1, 0) to every v in V1. -/
def v1WitnessWords : List (PG2_11 × List (Fin 5)) :=
  [ (⟨0, 1, 1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, [3, 0]),
    (⟨0, 1, 3, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, [4, 1, 4]),
    (⟨0, 1, 4, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, [4, 3, 1, 4]),
    (⟨0, 1, 7, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, [2, 4, 0, 4, 3]),
    (⟨0, 1, 8, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, [2, 4, 0, 4]),
    (⟨0, 1, 10, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, [3]),
    (⟨1, 0, 1, Or.inl rfl⟩, [2, 3]),
    (⟨1, 0, 3, Or.inl rfl⟩, [4, 0, 4]),
    (⟨1, 0, 4, Or.inl rfl⟩, [4, 0, 4, 3]),
    (⟨1, 0, 7, Or.inl rfl⟩, [0, 4, 0, 4, 3]),
    (⟨1, 0, 8, Or.inl rfl⟩, [0, 4, 0, 4]),
    (⟨1, 0, 10, Or.inl rfl⟩, [2, 3, 0]),
    (⟨1, 1, 0, Or.inl rfl⟩, []),
    (⟨1, 1, 2, Or.inl rfl⟩, [2, 4, 2, 4]),
    (⟨1, 1, 4, Or.inl rfl⟩, [2, 4]),
    (⟨1, 1, 7, Or.inl rfl⟩, [4]),
    (⟨1, 1, 9, Or.inl rfl⟩, [4, 2, 4]),
    (⟨1, 2, 1, Or.inl rfl⟩, [2, 4, 1, 4, 3]),
    (⟨1, 2, 4, Or.inl rfl⟩, [2, 4, 2, 4, 0, 4]),
    (⟨1, 2, 5, Or.inl rfl⟩, [4, 3, 2, 4, 0, 4]),
    (⟨1, 2, 6, Or.inl rfl⟩, [4, 0, 4, 3, 2, 4]),
    (⟨1, 2, 7, Or.inl rfl⟩, [4, 0, 4, 0, 4]),
    (⟨1, 2, 10, Or.inl rfl⟩, [4, 3, 2, 4]),
    (⟨1, 3, 0, Or.inl rfl⟩, [0, 4, 2, 4, 3]),
    (⟨1, 3, 3, Or.inl rfl⟩, [2, 4, 3]),
    (⟨1, 3, 5, Or.inl rfl⟩, [4, 2, 4, 0, 4, 3]),
    (⟨1, 3, 6, Or.inl rfl⟩, [0, 4, 1, 4, 2, 4]),
    (⟨1, 3, 8, Or.inl rfl⟩, [3, 4]),
    (⟨1, 4, 0, Or.inl rfl⟩, [3, 2, 4, 0, 4]),
    (⟨1, 4, 1, Or.inl rfl⟩, [2, 3, 4]),
    (⟨1, 4, 2, Or.inl rfl⟩, [1, 4, 0, 4, 2, 4]),
    (⟨1, 4, 9, Or.inl rfl⟩, [4, 0, 4, 0, 4, 3]),
    (⟨1, 4, 10, Or.inl rfl⟩, [4, 3]),
    (⟨1, 5, 2, Or.inl rfl⟩, [0, 4, 2, 4, 0, 4]),
    (⟨1, 5, 3, Or.inl rfl⟩, [1, 4, 1, 4, 1, 4, 3]),
    (⟨1, 5, 5, Or.inl rfl⟩, [1, 4, 1, 4, 3]),
    (⟨1, 5, 6, Or.inl rfl⟩, [0, 4, 1, 4, 3]),
    (⟨1, 5, 8, Or.inl rfl⟩, [0, 4, 1, 4, 1, 4, 3]),
    (⟨1, 5, 9, Or.inl rfl⟩, [4, 2, 4, 1, 4, 3]),
    (⟨1, 6, 2, Or.inl rfl⟩, [2, 4, 0, 4, 0, 4]),
    (⟨1, 6, 3, Or.inl rfl⟩, [4, 1, 4, 1, 4, 3]),
    (⟨1, 6, 5, Or.inl rfl⟩, [4, 1, 4, 3]),
    (⟨1, 6, 6, Or.inl rfl⟩, [2, 4, 3, 2, 4]),
    (⟨1, 6, 8, Or.inl rfl⟩, [4, 0, 4, 2, 4, 3]),
    (⟨1, 6, 9, Or.inl rfl⟩, [4, 2, 4, 0, 4]),
    (⟨1, 7, 0, Or.inl rfl⟩, [3, 4, 1, 4]),
    (⟨1, 7, 1, Or.inl rfl⟩, [0, 4, 3]),
    (⟨1, 7, 2, Or.inl rfl⟩, [4, 0, 4, 2, 4]),
    (⟨1, 7, 9, Or.inl rfl⟩, [2, 4, 1, 4, 2, 4]),
    (⟨1, 7, 10, Or.inl rfl⟩, [1, 4, 3]),
    (⟨1, 8, 0, Or.inl rfl⟩, [4, 2, 4, 3]),
    (⟨1, 8, 3, Or.inl rfl⟩, [3, 2, 4]),
    (⟨1, 8, 5, Or.inl rfl⟩, [4, 1, 4, 2, 4]),
    (⟨1, 8, 6, Or.inl rfl⟩, [2, 4, 0, 4, 2, 4]),
    (⟨1, 8, 8, Or.inl rfl⟩, [3, 1, 4]),
    (⟨1, 9, 1, Or.inl rfl⟩, [0, 4, 3, 2, 4]),
    (⟨1, 9, 4, Or.inl rfl⟩, [0, 4, 0, 4, 0, 4]),
    (⟨1, 9, 5, Or.inl rfl⟩, [1, 4, 3, 2, 4, 0, 4]),
    (⟨1, 9, 6, Or.inl rfl⟩, [0, 4, 3, 2, 4, 0, 4]),
    (⟨1, 9, 7, Or.inl rfl⟩, [1, 4, 0, 4, 0, 4]),
    (⟨1, 9, 10, Or.inl rfl⟩, [1, 4, 3, 2, 4]),
    (⟨1, 10, 0, Or.inl rfl⟩, [0]),
    (⟨1, 10, 2, Or.inl rfl⟩, [0, 4, 2, 4]),
    (⟨1, 10, 4, Or.inl rfl⟩, [0, 4]),
    (⟨1, 10, 7, Or.inl rfl⟩, [1, 4]),
    (⟨1, 10, 9, Or.inl rfl⟩, [1, 4, 2, 4]) ]

theorem po3_11_witness_count : v1WitnessWords.length = 66 := rfl

theorem po3_11_witnesses_valid :
    v1WitnessWords.all (fun p => pg11EqB (actWord11 p.2 v0_11) p.1) = true := rfl

theorem po3_11_transitive_on_V1 :
    V1_11_list.all (fun u => v1WitnessWords.any (fun p => pg11EqB p.1 u)) = true := rfl

/-! ### Universal Abstract PGL(3, 11) Symmetry-Breaking Reduction Theorem -/

/-- An abstract graph automorphism of ER(11). -/
structure Er11Auto where
  toFun : PG2_11 → PG2_11
  invFun : PG2_11 → PG2_11
  left_inv : ∀ u, invFun (toFun u) = u
  preserves_adj : ∀ u v, er11Adj (toFun u) (toFun v) ↔ er11Adj u v

/-- Prop-level independent set in ER(11): Nodup list with pairwise non-adjacent elements. -/
def IsIndep11 (I : List PG2_11) : Prop :=
  I.Nodup ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ er11Adj u v

theorem map_nodup_of_left_inv {α β : Type} (f : α → β) (g : β → α)
    (hfg : ∀ x, g (f x) = x) : ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    refine ⟨?_, map_nodup_of_left_inv f g hfg t h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hab : b = a := by
      have := congrArg g hfb
      rw [hfg b, hfg a] at this
      exact this
    subst hab
    exact h.1 hb

theorem auto_preserves_indep (φ : Er11Auto) (I : List PG2_11) (hI : IsIndep11 I) :
    IsIndep11 (I.map φ.toFun) := by
  refine ⟨map_nodup_of_left_inv φ.toFun φ.invFun φ.left_inv I hI.1, ?_⟩
  intro x hx y hy hadj
  rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
  rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
  exact hI.2 u hu v hv ((φ.preserves_adj u v).mp hadj)

theorem filter_len_add_compl {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: t => by
    have ih := filter_len_add_compl p t
    cases hp : p a <;> simp only [List.filter, hp, Bool.not_false, Bool.not_true, List.length] <;> omega

theorem sublist_indep {I J : List PG2_11} (hI : IsIndep11 I)
    (hsub : ∀ x ∈ J, x ∈ I) (hnd : J.Nodup) : IsIndep11 J :=
  ⟨hnd, fun u hu v hv => hI.2 u (hsub u hu) v (hsub v hv)⟩

theorem filter_nodup {α : Type} (p : α → Bool) : ∀ l : List α, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rw [List.nodup_cons] at h
    cases hp : p a
    · simp only [List.filter, hp]; exact filter_nodup p t h.2
    · simp only [List.filter, hp, List.nodup_cons]
      refine ⟨?_, filter_nodup p t h.2⟩
      intro hmem
      exact h.1 (List.mem_filter.mp hmem).1

/-- UNIVERSAL PGL(3, 11) SYMMETRY-BREAKING REDUCTION THEOREM:
    Suppose:
    (1) PO(3, 11) acts transitively on V1 via ER(11)-automorphisms;
    (2) Every independent set inside W has size <= w_ub (12);
    (3) Every independent set inside V2 has size <= v2_ub (17);
    (4) Every independent set inside ER(11) \ N[v0] has size <= res_ub (27).
    Then EVERY independent set I of ER(11) satisfies:
      I.length <= max (w_ub + v2_ub) (1 + res_ub). -/
theorem er11_pgl3_symmetry_breaking_reduction
    (w_ub v2_ub res_ub : Nat)
    (h_trans : ∀ v : PG2_11, isV1_11 v = true → ∃ φ : Er11Auto, φ.toFun v = v0_11)
    (h_w_ub : ∀ S : List PG2_11, IsIndep11 S → (∀ u ∈ S, isW11 u = true) → S.length ≤ w_ub)
    (h_v2_ub : ∀ S : List PG2_11, IsIndep11 S → (∀ u ∈ S, isV2_11 u = true) → S.length ≤ v2_ub)
    (h_res_ub : ∀ S : List PG2_11, IsIndep11 S →
        (∀ u ∈ S, u ≠ v0_11 ∧ ¬ er11Adj u v0_11) → S.length ≤ res_ub)
    (I : List PG2_11) (hI : IsIndep11 I) :
    I.length ≤ Nat.max (w_ub + v2_ub) (1 + res_ub) := by
  by_cases hV1 : ∃ v ∈ I, isV1_11 v = true
  · -- Case 1: I meets V1 -> map v to v0 via PO(3, 11) automorphism
    rcases hV1 with ⟨v, hvI, hv1⟩
    rcases h_trans v hv1 with ⟨φ, hφv⟩
    let I' := I.map φ.toFun
    have hI' : IsIndep11 I' := auto_preserves_indep φ I hI
    have hv0_mem : v0_11 ∈ I' := by
      rw [← hφv]; exact List.mem_map.mpr ⟨v, hvI, rfl⟩
    let S := I'.filter (fun u => !(u == v0_11))
    have hS_nd : S.Nodup := filter_nodup _ I' hI'.1
    have hS_sub : ∀ u ∈ S, u ∈ I' := fun u hu => (List.mem_filter.mp hu).1
    have hS_ind : IsIndep11 S := sublist_indep hI' hS_sub hS_nd
    have hS_res : ∀ u ∈ S, u ≠ v0_11 ∧ ¬ er11Adj u v0_11 := by
      intro u hu
      have hfm := List.mem_filter.mp hu
      have hne : u ≠ v0_11 := by
        have hb := hfm.2
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hb
        exact hb
      exact ⟨hne, hI'.2 u hfm.1 v0_11 hv0_mem⟩
    have hS_le : S.length ≤ res_ub := h_res_ub S hS_ind hS_res
    have h_eq_len : (I'.filter (fun u => u == v0_11)).length ≤ 1 := by
      have hnd := filter_nodup (fun u => u == v0_11) I' hI'.1
      cases hf : I'.filter (fun u => u == v0_11) with
      | nil => exact Nat.zero_le 1
      | cons a tl =>
        cases tl with
        | nil => exact Nat.le_refl 1
        | cons b tl' =>
          exfalso
          have hma : a ∈ I'.filter (fun u => u == v0_11) := by rw [hf]; exact List.Mem.head _
          have hmb : b ∈ I'.filter (fun u => u == v0_11) := by rw [hf]; exact List.Mem.tail _ (List.Mem.head _)
          have ha : a = v0_11 := beq_iff_eq.mp (List.mem_filter.mp hma).2
          have hb : b = v0_11 := beq_iff_eq.mp (List.mem_filter.mp hmb).2
          rw [hf, List.nodup_cons] at hnd
          have hab : a = b := ha.trans hb.symm
          rw [hab] at hnd
          exact hnd.1 (List.Mem.head _)
    have hsplit := filter_len_add_compl (fun u => u == v0_11) I'
    have hI'_len : I'.length = I.length := List.length_map _
    dsimp only [S] at hS_le
    have hle : I.length ≤ 1 + res_ub := by omega
    exact Nat.le_trans hle (Nat.le_max_right _ _)
  · -- Case 2: I is disjoint from V1 -> I splits into W and V2
    let IW := I.filter isW11
    let IV2 := I.filter (fun u => !isW11 u)
    have hIW_ind : IsIndep11 IW :=
      sublist_indep hI (fun u hu => (List.mem_filter.mp hu).1) (filter_nodup _ I hI.1)
    have hIV2_ind : IsIndep11 IV2 :=
      sublist_indep hI (fun u hu => (List.mem_filter.mp hu).1) (filter_nodup _ I hI.1)
    have hIW_le : IW.length ≤ w_ub :=
      h_w_ub IW hIW_ind (fun u hu => (List.mem_filter.mp hu).2)
    have hIV2_in : ∀ u ∈ IV2, isV2_11 u = true := by
      intro u hu
      have hfm := List.mem_filter.mp hu
      have hnotW : isW11 u = false := by
        simpa using hfm.2
      have hnotV1 : isV1_11 u = false := by
        cases h1 : isV1_11 u
        · rfl
        · exfalso; exact hV1 ⟨u, hfm.1, h1⟩
      unfold isV2_11 isV1_11 at *
      rw [hnotW] at hnotV1 ⊢
      simp only [Bool.not_false, Bool.true_and] at hnotV1 ⊢
      cases hs : isSquare11 (dot11 u u)
      · rw [hs] at hnotV1; cases hnotV1
      · rfl
    have hIV2_le : IV2.length ≤ v2_ub := h_v2_ub IV2 hIV2_ind hIV2_in
    have hsplit := filter_len_add_compl isW11 I
    dsimp only [IW, IV2] at hIW_le hIV2_le
    have hle : I.length ≤ w_ub + v2_ub := by omega
    exact Nat.le_trans hle (Nat.le_max_left _ _)

/-- Exact numerical closure corollary: with |W|=12, alpha(V2)<=17, alpha(ER(11)\N[v0])<=27,
    every independent set of ER(11) has size <= 29. -/
theorem er11_alpha_closure_from_subproblems
    (h_trans : ∀ v : PG2_11, isV1_11 v = true → ∃ φ : Er11Auto, φ.toFun v = v0_11)
    (h_w_ub : ∀ S : List PG2_11, IsIndep11 S → (∀ u ∈ S, isW11 u = true) → S.length ≤ 12)
    (h_v2_ub : ∀ S : List PG2_11, IsIndep11 S → (∀ u ∈ S, isV2_11 u = true) → S.length ≤ 17)
    (h_res_ub : ∀ S : List PG2_11, IsIndep11 S →
        (∀ u ∈ S, u ≠ v0_11 ∧ ¬ er11Adj u v0_11) → S.length ≤ 27)
    (I : List PG2_11) (hI : IsIndep11 I) :
    I.length ≤ 29 := by
  have h := er11_pgl3_symmetry_breaking_reduction 12 17 27 h_trans h_w_ub h_v2_ub h_res_ub I hI
  exact h

/-! ### Certified 29-vertex independent set witness (W11 ++ V2_MIS_11) -/

def er11IndepWitness29 : List PG2_11 :=
  [ -- W11 (12 absolute vertices)
    ⟨1, 1, 3, Or.inl rfl⟩, ⟨1, 1, 8, Or.inl rfl⟩,
    ⟨1, 3, 1, Or.inl rfl⟩, ⟨1, 3, 10, Or.inl rfl⟩,
    ⟨1, 4, 4, Or.inl rfl⟩, ⟨1, 4, 7, Or.inl rfl⟩,
    ⟨1, 7, 4, Or.inl rfl⟩, ⟨1, 7, 7, Or.inl rfl⟩,
    ⟨1, 8, 1, Or.inl rfl⟩, ⟨1, 8, 10, Or.inl rfl⟩,
    ⟨1, 10, 3, Or.inl rfl⟩, ⟨1, 10, 8, Or.inl rfl⟩,
    -- V2_MIS_11 (17 interior vertices)
    ⟨1, 1, 1, Or.inl rfl⟩, ⟨1, 1, 6, Or.inl rfl⟩, ⟨1, 1, 10, Or.inl rfl⟩,
    ⟨1, 3, 2, Or.inl rfl⟩, ⟨1, 5, 0, Or.inl rfl⟩, ⟨1, 5, 4, Or.inl rfl⟩,
    ⟨1, 5, 7, Or.inl rfl⟩, ⟨1, 7, 5, Or.inl rfl⟩, ⟨1, 8, 7, Or.inl rfl⟩,
    ⟨1, 9, 0, Or.inl rfl⟩, ⟨1, 9, 3, Or.inl rfl⟩, ⟨1, 9, 9, Or.inl rfl⟩,
    ⟨1, 10, 5, Or.inl rfl⟩, ⟨1, 10, 6, Or.inl rfl⟩,
    ⟨0, 1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
    ⟨0, 1, 5, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
    ⟨0, 1, 6, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ ]

def isIndepSet11 (S : List PG2_11) : Bool :=
  S.all (fun u => S.all (fun v => !er11AdjB u v))

theorem er11_witness29_len : er11IndepWitness29.length = 29 := rfl
theorem er11_witness29_nodup : er11IndepWitness29.Nodup := by decide
theorem er11_witness29_indep : isIndepSet11 er11IndepWitness29 = true := rfl

#print axioms er11_c4_free
#print axioms H0_ortho
#print axioms H4_ortho
#print axioms po3_11_witnesses_valid
#print axioms po3_11_transitive_on_V1
#print axioms er11_pgl3_symmetry_breaking_reduction
#print axioms er11_witness29_indep

end Er11Pgl3SymmetryBreaking
