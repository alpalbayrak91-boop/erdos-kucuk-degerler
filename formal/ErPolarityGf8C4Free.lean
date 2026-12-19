/-
  ErPolarityGf8C4Free.lean
  STRAT-6276421FB2 (KONU-4-ONCU-ARGE-VITRIN)

  Formal Lean 4.36.0 (pure Init, zero sorry, zero native_decide) certification
  of the Erdos-Renyi orthogonal polarity graph ER(8) over GF(8) = GF(2)[x]/(x^3 + x + 1).

  Proof methodology:
  - C4-freeness (er8_c4_free) is proved ALGEBRAICALLY (universally over all canonical
    projective points) via the BAC-CAB cross-product uniqueness theorem over GF(8),
    without brute-force 4-tuple enumeration.
  - Field axioms on GF(8), explicit 9-point orthogonal line parameterization u^perp
    (|V| = 73, |Abs| = 9 Frobenius line, |E| = (9*8 + 64*9)/2 = 324), and the
    17-vertex independent set witness are verified by kernel reduction (rfl / decide).
-/

namespace ErPolarityGf8

/-- Elements of GF(8) = GF(2)[x]/(x^3 + x + 1): k = b0 + 2*b1 + 4*b2. -/
abbrev GF8 := Fin 8

def allGF8 : List GF8 := [0, 1, 2, 3, 4, 5, 6, 7]

theorem mem_allGF8 (a : GF8) : a ∈ allGF8 := by
  rcases a with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact List.Mem.head _
  | 1, _ => exact List.Mem.tail _ (List.Mem.head _)
  | 2, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  | 3, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  | 4, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  | 5, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  | 6, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  | 7, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))

private theorem forall1_gf8 (p : GF8 → Bool) (h : allGF8.all p = true) :
    ∀ a : GF8, p a = true := fun a => List.all_eq_true.mp h a (mem_allGF8 a)

private theorem forall2_gf8 (p : GF8 → GF8 → Bool)
    (h : allGF8.all (fun a => allGF8.all (fun b => p a b)) = true) :
    ∀ a b : GF8, p a b = true :=
  fun a b => List.all_eq_true.mp (List.all_eq_true.mp h a (mem_allGF8 a)) b (mem_allGF8 b)

private theorem forall3_gf8 (p : GF8 → GF8 → GF8 → Bool)
    (h : allGF8.all (fun a => allGF8.all (fun b => allGF8.all (fun c => p a b c))) = true) :
    ∀ a b c : GF8, p a b c = true :=
  fun a b c =>
    List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp h a (mem_allGF8 a)) b (mem_allGF8 b))
      c (mem_allGF8 c)

/-- Pure arithmetic GF(8) addition (coefficient-wise mod 2). -/
def gf8Add (a b : GF8) : GF8 :=
  let a0 := a.val % 2; let a1 := (a.val / 2) % 2; let a2 := a.val / 4
  let b0 := b.val % 2; let b1 := (b.val / 2) % 2; let b2 := b.val / 4
  let c0 := (a0 + b0) % 2
  let c1 := (a1 + b1) % 2
  let c2 := (a2 + b2) % 2
  ⟨(c0 + 2 * c1 + 4 * c2) % 8, Nat.mod_lt _ (by decide)⟩

/-- Pure arithmetic GF(8) multiplication modulo x^3 + x + 1 (x^3 = x + 1, x^4 = x^2 + x). -/
def gf8Mul (a b : GF8) : GF8 :=
  let a0 := a.val % 2; let a1 := (a.val / 2) % 2; let a2 := a.val / 4
  let b0 := b.val % 2; let b1 := (b.val / 2) % 2; let b2 := b.val / 4
  let p0 := a0 * b0
  let p1 := a0 * b1 + a1 * b0
  let p2 := a0 * b2 + a1 * b1 + a2 * b0
  let p3 := a1 * b2 + a2 * b1
  let p4 := a2 * b2
  let c0 := (p0 + p3) % 2
  let c1 := (p1 + p3 + p4) % 2
  let c2 := (p2 + p4) % 2
  ⟨(c0 + 2 * c1 + 4 * c2) % 8, Nat.mod_lt _ (by decide)⟩

def gf8Inv (a : GF8) : GF8 :=
  match a.val with
  | 1 => 1 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 2 | 6 => 3 | 7 => 4 | _ => 0

/-! ### Field axioms for GF(8) (characteristic 2, kernel-verified via List.all) -/

theorem gf8_add_comm (a b : GF8) : gf8Add a b = gf8Add b a :=
  beq_iff_eq.mp (forall2_gf8 (fun x y => gf8Add x y == gf8Add y x) rfl a b)

theorem gf8_add_assoc (a b c : GF8) : gf8Add (gf8Add a b) c = gf8Add a (gf8Add b c) :=
  beq_iff_eq.mp (forall3_gf8 (fun x y z => gf8Add (gf8Add x y) z == gf8Add x (gf8Add y z)) rfl a b c)

theorem gf8_add_zero (a : GF8) : gf8Add a 0 = a :=
  beq_iff_eq.mp (forall1_gf8 (fun x => gf8Add x 0 == x) rfl a)

theorem gf8_zero_add (a : GF8) : gf8Add 0 a = a :=
  beq_iff_eq.mp (forall1_gf8 (fun x => gf8Add 0 x == x) rfl a)

theorem gf8_add_self (a : GF8) : gf8Add a a = 0 :=
  beq_iff_eq.mp (forall1_gf8 (fun x => gf8Add x x == 0) rfl a)

theorem gf8_mul_comm (a b : GF8) : gf8Mul a b = gf8Mul b a :=
  beq_iff_eq.mp (forall2_gf8 (fun x y => gf8Mul x y == gf8Mul y x) rfl a b)

theorem gf8_mul_assoc (a b c : GF8) : gf8Mul (gf8Mul a b) c = gf8Mul a (gf8Mul b c) :=
  beq_iff_eq.mp (forall3_gf8 (fun x y z => gf8Mul (gf8Mul x y) z == gf8Mul x (gf8Mul y z)) rfl a b c)

theorem gf8_mul_one (a : GF8) : gf8Mul a 1 = a :=
  beq_iff_eq.mp (forall1_gf8 (fun x => gf8Mul x 1 == x) rfl a)

theorem gf8_one_mul (a : GF8) : gf8Mul 1 a = a :=
  beq_iff_eq.mp (forall1_gf8 (fun x => gf8Mul 1 x == x) rfl a)

theorem gf8_mul_zero (a : GF8) : gf8Mul a 0 = 0 :=
  beq_iff_eq.mp (forall1_gf8 (fun x => gf8Mul x 0 == 0) rfl a)

theorem gf8_zero_mul (a : GF8) : gf8Mul 0 a = 0 :=
  beq_iff_eq.mp (forall1_gf8 (fun x => gf8Mul 0 x == 0) rfl a)

theorem gf8_left_distrib (a b c : GF8) :
    gf8Mul a (gf8Add b c) = gf8Add (gf8Mul a b) (gf8Mul a c) :=
  beq_iff_eq.mp (forall3_gf8
    (fun x y z => gf8Mul x (gf8Add y z) == gf8Add (gf8Mul x y) (gf8Mul x z)) rfl a b c)

theorem gf8_mul_inv_cancel (a : GF8) (ha : a ≠ 0) : gf8Mul a (gf8Inv a) = 1 := by
  have h := forall1_gf8 (fun x => (x == 0) || (gf8Mul x (gf8Inv x) == 1)) rfl a
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  exact h.resolve_left ha

theorem gf8_mul_eq_zero (a b : GF8) (h0 : gf8Mul a b = 0) : a = 0 ∨ b = 0 := by
  have h := forall2_gf8 (fun x y => !(gf8Mul x y == 0) || (x == 0) || (y == 0)) rfl a b
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  rcases h with (hne | ha) | hb
  · exact absurd h0 hne
  · exact Or.inl ha
  · exact Or.inr hb

theorem gf8_add_eq_zero_iff (a b : GF8) : gf8Add a b = 0 ↔ a = b := by
  have h := forall2_gf8 (fun x y => (gf8Add x y == 0) == (x == y)) rfl a b
  rw [beq_iff_eq] at h
  constructor
  · intro hab; exact beq_iff_eq.mp (h.symm.trans (beq_iff_eq.mpr hab))
  · intro hab; exact beq_iff_eq.mp (h.trans (beq_iff_eq.mpr hab))

/-- Canonical projective points of PG(2, 8): first nonzero coordinate equals 1. -/
structure PG2_8 where
  x0 : GF8
  x1 : GF8
  x2 : GF8
  canon : (x0 = 1) ∨ (x0 = 0 ∧ x1 = 1) ∨ (x0 = 0 ∧ x1 = 0 ∧ x2 = 1)
  deriving DecidableEq

/-- Standard orthogonal bilinear form on PG(2, 8). -/
def dot8 (u v : PG2_8) : GF8 :=
  gf8Add (gf8Add (gf8Mul u.x0 v.x0) (gf8Mul u.x1 v.x1)) (gf8Mul u.x2 v.x2)

/-- Adjacency in ER(8): distinct points with u . v = 0. -/
def er8Adj (u v : PG2_8) : Prop :=
  u ≠ v ∧ dot8 u v = 0

instance : DecidableRel er8Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ dot8 u v = 0))

theorem er8Adj_symm (u v : PG2_8) (h : er8Adj u v) : er8Adj v u := by
  refine ⟨Ne.symm h.1, ?_⟩
  unfold dot8 at *
  rw [gf8_mul_comm v.x0 u.x0, gf8_mul_comm v.x1 u.x1, gf8_mul_comm v.x2 u.x2]
  exact h.2

theorem er8Adj_irrefl (u : PG2_8) : ¬ er8Adj u u := fun h => h.1 rfl

/-! ### Universal algebraic C4-freeness via BAC-CAB cross-product uniqueness -/

def cross8 (u v : PG2_8) : GF8 × GF8 × GF8 :=
  ( gf8Add (gf8Mul u.x1 v.x2) (gf8Mul u.x2 v.x1),
    gf8Add (gf8Mul u.x2 v.x0) (gf8Mul u.x0 v.x2),
    gf8Add (gf8Mul u.x0 v.x1) (gf8Mul u.x1 v.x0) )

theorem gf8_mul_right_cancel {a b c : GF8} (hc : c ≠ 0) (h : gf8Mul a c = gf8Mul b c) :
    a = b := by
  have h1 : gf8Mul (gf8Mul a c) (gf8Inv c) = gf8Mul (gf8Mul b c) (gf8Inv c) :=
    congrArg (fun z => gf8Mul z (gf8Inv c)) h
  rw [gf8_mul_assoc, gf8_mul_assoc, gf8_mul_inv_cancel c hc, gf8_mul_one, gf8_mul_one] at h1
  exact h1

theorem gf8_unique_ratio {a1 a2 b c : GF8} (hc : c ≠ 0)
    (h1 : gf8Mul a1 c = b) (h2 : gf8Mul a2 c = b) : a1 = a2 :=
  gf8_mul_right_cancel hc (h1.trans h2.symm)

theorem gf8_rearr_ad_bc (a b c d : GF8) :
    gf8Add (gf8Add a b) (gf8Add c d) = gf8Add (gf8Add a d) (gf8Add b c) := by
  rw [gf8_add_assoc, ← gf8_add_assoc b c d, gf8_add_comm (gf8Add b c) d,
      ← gf8_add_assoc a d (gf8Add b c)]

theorem gf8_rearr_da_cb (a b c d : GF8) :
    gf8Add (gf8Add a b) (gf8Add c d) = gf8Add (gf8Add d a) (gf8Add c b) := by
  rw [gf8_rearr_ad_bc, gf8_add_comm a d, gf8_add_comm b c]

theorem bac_cab_zero_8 (u v w : PG2_8) (hu : dot8 u w = 0) (hv : dot8 v w = 0) :
    let c := cross8 u v
    gf8Mul w.x1 c.2.2 = gf8Mul w.x2 c.2.1 ∧
    gf8Mul w.x2 c.1   = gf8Mul w.x0 c.2.2 ∧
    gf8Mul w.x0 c.2.1 = gf8Mul w.x1 c.1 := by
  dsimp only [cross8]
  have aux : ∀ u0 u1 u2 v0 v1 v2 w0 w1 w2 : GF8,
      gf8Add (gf8Add (gf8Mul u0 w0) (gf8Mul u1 w1)) (gf8Mul u2 w2) = 0 →
      gf8Add (gf8Add (gf8Mul v0 w0) (gf8Mul v1 w1)) (gf8Mul v2 w2) = 0 →
      gf8Mul w1 (gf8Add (gf8Mul u0 v1) (gf8Mul u1 v0)) =
        gf8Mul w2 (gf8Add (gf8Mul u2 v0) (gf8Mul u0 v2)) ∧
      gf8Mul w2 (gf8Add (gf8Mul u1 v2) (gf8Mul u2 v1)) =
        gf8Mul w0 (gf8Add (gf8Mul u0 v1) (gf8Mul u1 v0)) ∧
      gf8Mul w0 (gf8Add (gf8Mul u2 v0) (gf8Mul u0 v2)) =
        gf8Mul w1 (gf8Add (gf8Mul u1 v2) (gf8Mul u2 v1)) := by
    intro u0 u1 u2 v0 v1 v2 w0 w1 w2 hdu hdv
    have hdu12 : gf8Add (gf8Mul u1 w1) (gf8Mul u2 w2) = gf8Mul u0 w0 := by
      rw [gf8_add_assoc] at hdu
      exact (gf8_add_eq_zero_iff _ _).mp (by rw [gf8_add_comm]; exact hdu)
    have hdv12 : gf8Add (gf8Mul v1 w1) (gf8Mul v2 w2) = gf8Mul v0 w0 := by
      rw [gf8_add_assoc] at hdv
      exact (gf8_add_eq_zero_iff _ _).mp (by rw [gf8_add_comm]; exact hdv)
    have hdu02 : gf8Add (gf8Mul u0 w0) (gf8Mul u2 w2) = gf8Mul u1 w1 := by
      have h' : gf8Add (gf8Mul u1 w1) (gf8Add (gf8Mul u0 w0) (gf8Mul u2 w2)) = 0 := by
        rw [← gf8_add_assoc, gf8_add_comm (gf8Mul u1 w1) (gf8Mul u0 w0)]
        exact hdu
      exact (gf8_add_eq_zero_iff _ _).mp (by rw [gf8_add_comm]; exact h')
    have hdv02 : gf8Add (gf8Mul v0 w0) (gf8Mul v2 w2) = gf8Mul v1 w1 := by
      have h' : gf8Add (gf8Mul v1 w1) (gf8Add (gf8Mul v0 w0) (gf8Mul v2 w2)) = 0 := by
        rw [← gf8_add_assoc, gf8_add_comm (gf8Mul v1 w1) (gf8Mul v0 w0)]
        exact hdv
      exact (gf8_add_eq_zero_iff _ _).mp (by rw [gf8_add_comm]; exact h')
    have hdu01 : gf8Add (gf8Mul u0 w0) (gf8Mul u1 w1) = gf8Mul u2 w2 :=
      (gf8_add_eq_zero_iff _ _).mp hdu
    have hdv01 : gf8Add (gf8Mul v0 w0) (gf8Mul v1 w1) = gf8Mul v2 w2 :=
      (gf8_add_eq_zero_iff _ _).mp hdv
    refine ⟨?_, ?_, ?_⟩
    · apply (gf8_add_eq_zero_iff _ _).mp
      rw [gf8_left_distrib, gf8_left_distrib]
      have t1 : gf8Mul w1 (gf8Mul u0 v1) = gf8Mul u0 (gf8Mul v1 w1) := by
        rw [gf8_mul_comm w1, gf8_mul_assoc, gf8_mul_comm v1 w1]
      have t2 : gf8Mul w1 (gf8Mul u1 v0) = gf8Mul v0 (gf8Mul u1 w1) := by
        rw [gf8_mul_comm u1 v0, gf8_mul_comm w1, gf8_mul_assoc, gf8_mul_comm u1 w1]
      have t3 : gf8Mul w2 (gf8Mul u2 v0) = gf8Mul v0 (gf8Mul u2 w2) := by
        rw [gf8_mul_comm u2 v0, gf8_mul_comm w2, gf8_mul_assoc, gf8_mul_comm u2 w2]
      have t4 : gf8Mul w2 (gf8Mul u0 v2) = gf8Mul u0 (gf8Mul v2 w2) := by
        rw [gf8_mul_comm w2, gf8_mul_assoc, gf8_mul_comm v2 w2]
      rw [t1, t2, t3, t4, gf8_rearr_ad_bc, ← gf8_left_distrib, ← gf8_left_distrib, hdv12, hdu12]
      have sym : gf8Mul u0 (gf8Mul v0 w0) = gf8Mul v0 (gf8Mul u0 w0) := by
        rw [← gf8_mul_assoc, gf8_mul_comm u0 v0, gf8_mul_assoc]
      rw [sym, gf8_add_self]
    · apply (gf8_add_eq_zero_iff _ _).mp
      rw [gf8_left_distrib, gf8_left_distrib]
      have t1 : gf8Mul w2 (gf8Mul u1 v2) = gf8Mul u1 (gf8Mul v2 w2) := by
        rw [gf8_mul_comm w2, gf8_mul_assoc, gf8_mul_comm v2 w2]
      have t2 : gf8Mul w2 (gf8Mul u2 v1) = gf8Mul v1 (gf8Mul u2 w2) := by
        rw [gf8_mul_comm u2 v1, gf8_mul_comm w2, gf8_mul_assoc, gf8_mul_comm u2 w2]
      have t3 : gf8Mul w0 (gf8Mul u0 v1) = gf8Mul v1 (gf8Mul u0 w0) := by
        rw [gf8_mul_comm u0 v1, gf8_mul_comm w0, gf8_mul_assoc, gf8_mul_comm u0 w0]
      have t4 : gf8Mul w0 (gf8Mul u1 v0) = gf8Mul u1 (gf8Mul v0 w0) := by
        rw [gf8_mul_comm w0, gf8_mul_assoc, gf8_mul_comm v0 w0]
      rw [t1, t2, t3, t4, gf8_rearr_da_cb, ← gf8_left_distrib, ← gf8_left_distrib, hdv02, hdu02]
      have sym : gf8Mul u1 (gf8Mul v1 w1) = gf8Mul v1 (gf8Mul u1 w1) := by
        rw [← gf8_mul_assoc, gf8_mul_comm u1 v1, gf8_mul_assoc]
      rw [sym, gf8_add_self]
    · apply (gf8_add_eq_zero_iff _ _).mp
      rw [gf8_left_distrib, gf8_left_distrib]
      have t1 : gf8Mul w0 (gf8Mul u2 v0) = gf8Mul u2 (gf8Mul v0 w0) := by
        rw [gf8_mul_comm w0, gf8_mul_assoc, gf8_mul_comm v0 w0]
      have t2 : gf8Mul w0 (gf8Mul u0 v2) = gf8Mul v2 (gf8Mul u0 w0) := by
        rw [gf8_mul_comm u0 v2, gf8_mul_comm w0, gf8_mul_assoc, gf8_mul_comm u0 w0]
      have t3 : gf8Mul w1 (gf8Mul u1 v2) = gf8Mul v2 (gf8Mul u1 w1) := by
        rw [gf8_mul_comm u1 v2, gf8_mul_comm w1, gf8_mul_assoc, gf8_mul_comm u1 w1]
      have t4 : gf8Mul w1 (gf8Mul u2 v1) = gf8Mul u2 (gf8Mul v1 w1) := by
        rw [gf8_mul_comm w1, gf8_mul_assoc, gf8_mul_comm v1 w1]
      rw [t1, t2, t3, t4, gf8_rearr_ad_bc, ← gf8_left_distrib, ← gf8_left_distrib, hdv01, hdu01]
      have sym : gf8Mul u2 (gf8Mul v2 w2) = gf8Mul v2 (gf8Mul u2 w2) := by
        rw [← gf8_mul_assoc, gf8_mul_comm u2 v2, gf8_mul_assoc]
      rw [sym, gf8_add_self]
  exact aux u.x0 u.x1 u.x2 v.x0 v.x1 v.x2 w.x0 w.x1 w.x2 hu hv

theorem cross8_ne_zero (u v : PG2_8) (huv : u ≠ v) :
    let c := cross8 u v
    c.1 ≠ 0 ∨ c.2.1 ≠ 0 ∨ c.2.2 ≠ 0 := by
  dsimp only [cross8]
  by_cases h1 : gf8Add (gf8Mul u.x1 v.x2) (gf8Mul u.x2 v.x1) = 0
  · by_cases h2 : gf8Add (gf8Mul u.x2 v.x0) (gf8Mul u.x0 v.x2) = 0
    · by_cases h3 : gf8Add (gf8Mul u.x0 v.x1) (gf8Mul u.x1 v.x0) = 0
      · exfalso
        have e1 := (gf8_add_eq_zero_iff _ _).mp h1
        have e2 := (gf8_add_eq_zero_iff _ _).mp h2
        have e3 := (gf8_add_eq_zero_iff _ _).mp h3
        apply huv
        cases u with | mk ux0 ux1 ux2 uc =>
        cases v with | mk vx0 vx1 vx2 vc =>
        simp only [PG2_8.mk.injEq] at *
        rcases uc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases vc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp only [gf8_one_mul, gf8_mul_one, gf8_zero_mul, gf8_mul_zero] at e1 e2 e3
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

private theorem unique8_of_c0_ne_zero (c0 c1 c2 : GF8) (hc0 : c0 ≠ 0) (w1 w2 : PG2_8)
    (hw1 : gf8Mul w1.x1 c2 = gf8Mul w1.x2 c1 ∧
           gf8Mul w1.x2 c0 = gf8Mul w1.x0 c2 ∧
           gf8Mul w1.x0 c1 = gf8Mul w1.x1 c0)
    (hw2 : gf8Mul w2.x1 c2 = gf8Mul w2.x2 c1 ∧
           gf8Mul w2.x2 c0 = gf8Mul w2.x0 c2 ∧
           gf8Mul w2.x0 c1 = gf8Mul w2.x1 c0) : w1 = w2 := by
  cases w1 with | mk a0 a1 a2 ac =>
  cases w2 with | mk b0 b1 b2 bc =>
  simp only [PG2_8.mk.injEq] at *
  have ha0 : a0 = 1 := by
    rcases ac with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h
    · simp only [gf8_zero_mul, gf8_one_mul] at hw1; exact absurd hw1.2.2.symm hc0
    · simp only [gf8_zero_mul, gf8_one_mul] at hw1; exact absurd hw1.2.1 hc0
  have hb0 : b0 = 1 := by
    rcases bc with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h
    · simp only [gf8_zero_mul, gf8_one_mul] at hw2; exact absurd hw2.2.2.symm hc0
    · simp only [gf8_zero_mul, gf8_one_mul] at hw2; exact absurd hw2.2.1 hc0
  subst ha0; subst hb0
  simp only [gf8_one_mul] at hw1 hw2
  exact ⟨rfl,
    gf8_unique_ratio hc0 hw1.2.2.symm hw2.2.2.symm,
    gf8_unique_ratio hc0 hw1.2.1 hw2.2.1⟩

private theorem unique8_of_c0_zero_c1_ne_zero (c1 c2 : GF8) (hc1 : c1 ≠ 0) (w1 w2 : PG2_8)
    (hw1 : gf8Mul w1.x1 c2 = gf8Mul w1.x2 c1 ∧
           gf8Mul w1.x2 0  = gf8Mul w1.x0 c2 ∧
           gf8Mul w1.x0 c1 = gf8Mul w1.x1 0)
    (hw2 : gf8Mul w2.x1 c2 = gf8Mul w2.x2 c1 ∧
           gf8Mul w2.x2 0  = gf8Mul w2.x0 c2 ∧
           gf8Mul w2.x0 c1 = gf8Mul w2.x1 0) : w1 = w2 := by
  cases w1 with | mk a0 a1 a2 ac =>
  cases w2 with | mk b0 b1 b2 bc =>
  simp only [PG2_8.mk.injEq, gf8_mul_zero] at *
  have ha0 : a0 = 0 := (gf8_mul_eq_zero a0 c1 hw1.2.2).resolve_right hc1
  have hb0 : b0 = 0 := (gf8_mul_eq_zero b0 c1 hw2.2.2).resolve_right hc1
  have ha1 : a1 = 1 := by
    rcases ac with h | ⟨_, h⟩ | ⟨_, rfl, rfl⟩
    · exact absurd (ha0.symm.trans h) (by decide)
    · exact h
    · simp only [gf8_zero_mul, gf8_one_mul] at hw1; exact absurd hw1.1.symm hc1
  have hb1 : b1 = 1 := by
    rcases bc with h | ⟨_, h⟩ | ⟨_, rfl, rfl⟩
    · exact absurd (hb0.symm.trans h) (by decide)
    · exact h
    · simp only [gf8_zero_mul, gf8_one_mul] at hw2; exact absurd hw2.1.symm hc1
  subst ha0; subst hb0; subst ha1; subst hb1
  simp only [gf8_one_mul] at hw1 hw2
  exact ⟨rfl, rfl, gf8_unique_ratio hc1 hw1.1.symm hw2.1.symm⟩

theorem pg2_8_unique_of_cross_zero (c0 c1 c2 : GF8) (hc : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0)
    (w1 w2 : PG2_8)
    (hw1 : gf8Mul w1.x1 c2 = gf8Mul w1.x2 c1 ∧
           gf8Mul w1.x2 c0 = gf8Mul w1.x0 c2 ∧
           gf8Mul w1.x0 c1 = gf8Mul w1.x1 c0)
    (hw2 : gf8Mul w2.x1 c2 = gf8Mul w2.x2 c1 ∧
           gf8Mul w2.x2 c0 = gf8Mul w2.x0 c2 ∧
           gf8Mul w2.x0 c1 = gf8Mul w2.x1 c0) :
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
      simp only [PG2_8.mk.injEq, gf8_mul_zero] at *
      have ha0 : a0 = 0 := (gf8_mul_eq_zero a0 c2 hw1.2.1.symm).resolve_right hc2
      have hb0 : b0 = 0 := (gf8_mul_eq_zero b0 c2 hw2.2.1.symm).resolve_right hc2
      have ha1 : a1 = 0 := (gf8_mul_eq_zero a1 c2 hw1.1).resolve_right hc2
      have hb1 : b1 = 0 := (gf8_mul_eq_zero b1 c2 hw2.1).resolve_right hc2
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
    · exact unique8_of_c0_zero_c1_ne_zero c1 c2 hc1 w1 w2 hw1 hw2
  · exact unique8_of_c0_ne_zero c0 c1 c2 hc0 w1 w2 hw1 hw2

/-- MAIN THEOREM (Universal Algebraic Proof): ER(8) is C4-free. -/
theorem er8_c4_free (u v w1 w2 : PG2_8)
    (huv : u ≠ v)
    (hu1 : er8Adj u w1) (hv1 : er8Adj v w1)
    (hu2 : er8Adj u w2) (hv2 : er8Adj v w2) :
    w1 = w2 := by
  have hc := cross8_ne_zero u v huv
  have hw1 := bac_cab_zero_8 u v w1 hu1.2 hv1.2
  have hw2 := bac_cab_zero_8 u v w2 hu2.2 hv2.2
  exact pg2_8_unique_of_cross_zero (cross8 u v).1 (cross8 u v).2.1 (cross8 u v).2.2 hc w1 w2 hw1 hw2

/-! ### Explicit orthogonal line u^perp (9 points per vertex), graph invariants, and 17-vertex witness -/

def allPG2_8 : List PG2_8 :=
  (allGF8.flatMap fun y => allGF8.map fun z => ⟨1, y, z, Or.inl rfl⟩) ++
  (allGF8.map fun z => ⟨0, 1, z, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) ++
  [⟨0, 0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩]

def pg8EqB (u v : PG2_8) : Bool :=
  (u.x0.val == v.x0.val) && (u.x1.val == v.x1.val) && (u.x2.val == v.x2.val)

def isAbsolute8 (u : PG2_8) : Bool :=
  (dot8 u u).val == 0

def er8AdjB (u v : PG2_8) : Bool :=
  !pg8EqB u v && ((dot8 u v).val == 0)

theorem er8AdjB_iff (u v : PG2_8) : er8AdjB u v = true ↔ er8Adj u v := by
  unfold er8AdjB pg8EqB er8Adj
  cases u with | mk u0 u1 u2 uc =>
  cases v with | mk v0 v1 v2 vc =>
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
             beq_eq_false_iff_ne, beq_iff_eq, ne_eq, PG2_8.mk.injEq]
  constructor
  · rintro ⟨hne, hdot⟩
    refine ⟨?_, Fin.ext hdot⟩
    rintro ⟨h0, h1, h2⟩
    rcases hne with (h | h) | h
    · exact h (congrArg Fin.val h0)
    · exact h (congrArg Fin.val h1)
    · exact h (congrArg Fin.val h2)
  · rintro ⟨hne, hdot⟩
    refine ⟨?_, congrArg Fin.val hdot⟩
    by_cases h0 : u0.val = v0.val
    · by_cases h1 : u1.val = v1.val
      · by_cases h2 : u2.val = v2.val
        · exact absurd ⟨Fin.ext h0, Fin.ext h1, Fin.ext h2⟩ hne
        · exact Or.inr h2
      · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl h0)

/-- Explicit 9-point parameterization of the orthogonal polar line u^perp in PG(2, 8). -/
def er8OrthLine (u : PG2_8) : List PG2_8 :=
  if u.x2.val != 0 then
    let inv2 := gf8Inv u.x2
    (allGF8.map fun y => ⟨1, y, gf8Mul (gf8Add u.x0 (gf8Mul u.x1 y)) inv2, Or.inl rfl⟩) ++
    [⟨0, 1, gf8Mul u.x1 inv2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩]
  else if u.x1.val != 0 then
    let inv1 := gf8Inv u.x1
    (allGF8.map fun z => ⟨1, gf8Mul u.x0 inv1, z, Or.inl rfl⟩) ++
    [⟨0, 0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩]
  else
    (allGF8.map fun z => ⟨0, 1, z, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) ++
    [⟨0, 0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩]

def er8AbsCount : Nat := (allPG2_8.filter isAbsolute8).length
def er8DirectedEdges : Nat := er8AbsCount * 8 + (allPG2_8.length - er8AbsCount) * 9
def er8EdgeCount : Nat := er8DirectedEdges / 2

theorem er8_vertex_count : allPG2_8.length = 73 := rfl
theorem er8_abs_count : er8AbsCount = 9 := rfl
theorem er8_orth_line_verified :
    allPG2_8.all (fun u =>
      (er8OrthLine u).length == 9 &&
      (er8OrthLine u).all (fun v => (dot8 u v).val == 0)) = true := rfl
theorem er8_directed_edges : er8DirectedEdges = 648 := rfl
theorem er8_edge_count : er8EdgeCount = 324 := rfl

/-- Characteristic-2 Frobenius identity on PG(2, 8): u . u = 0 iff u0 + u1 + u2 = 0. -/
theorem er8_frobenius_abs_line (u : PG2_8) :
    dot8 u u = 0 ↔ gf8Add (gf8Add u.x0 u.x1) u.x2 = 0 := by
  have h := forall3_gf8
    (fun a b c =>
      (gf8Add (gf8Add (gf8Mul a a) (gf8Mul b b)) (gf8Mul c c) == 0) ==
      (gf8Add (gf8Add a b) c == 0)) rfl u.x0 u.x1 u.x2
  rw [beq_iff_eq] at h
  unfold dot8
  constructor
  · intro hd; exact beq_iff_eq.mp (h.symm.trans (beq_iff_eq.mpr hd))
  · intro hl; exact beq_iff_eq.mp (h.trans (beq_iff_eq.mpr hl))

/-- Certified 17-vertex independent set in ER(8), witnessing alpha(ER(8)) >= 17. -/
def er8IndepWitness17 : List PG2_8 :=
  [ ⟨0, 1, 4, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
    ⟨0, 1, 6, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
    ⟨1, 0, 1, Or.inl rfl⟩,
    ⟨1, 0, 2, Or.inl rfl⟩,
    ⟨1, 0, 3, Or.inl rfl⟩,
    ⟨1, 1, 0, Or.inl rfl⟩,
    ⟨1, 2, 2, Or.inl rfl⟩,
    ⟨1, 2, 3, Or.inl rfl⟩,
    ⟨1, 2, 4, Or.inl rfl⟩,
    ⟨1, 4, 2, Or.inl rfl⟩,
    ⟨1, 4, 3, Or.inl rfl⟩,
    ⟨1, 5, 2, Or.inl rfl⟩,
    ⟨1, 5, 7, Or.inl rfl⟩,
    ⟨1, 6, 0, Or.inl rfl⟩,
    ⟨1, 6, 7, Or.inl rfl⟩,
    ⟨1, 7, 4, Or.inl rfl⟩,
    ⟨1, 7, 7, Or.inl rfl⟩ ]

def isIndepSet8 (S : List PG2_8) : Bool :=
  S.all (fun u => S.all (fun v => !er8AdjB u v))

theorem er8_witness17_len : er8IndepWitness17.length = 17 := rfl
theorem er8_witness17_nodup : er8IndepWitness17.Nodup := by decide
theorem er8_witness17_indep : isIndepSet8 er8IndepWitness17 = true := rfl

#print axioms er8_c4_free
#print axioms er8_orth_line_verified
#print axioms er8_edge_count
#print axioms er8_witness17_indep

end ErPolarityGf8
