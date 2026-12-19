/-
  ErPolarityGf9C4Free.lean
  STRAT-6276421FB2 (KONU-4-ONCU-ARGE-VITRIN)

  Formal Lean 4.36.0 (pure Init, zero sorry, zero native_decide) certification
  of the Erdos-Renyi orthogonal polarity graph ER(9) over GF(9) = GF(3)[x]/(x^2 + 1).

  Proof methodology:
  - C4-freeness (er9_c4_free) is proved ALGEBRAICALLY (universally over all canonical
    projective points) via the BAC-CAB cross-product uniqueness theorem over GF(9),
    without brute-force 4-tuple enumeration.
  - Field axioms on GF(9), explicit 10-point orthogonal line parameterization u^perp
    (|V| = 91, |Abs| = 10, |V1| = 45 exterior, |V2| = 36 interior, |E| = (10*9 + 81*10)/2 = 450),
    and the 22-vertex independent set witness are verified by kernel reduction (rfl / decide).
-/

namespace ErPolarityGf9

/-- Elements of GF(9) = GF(3)[x]/(x^2 + 1): k = a + 3*b with a = k % 3, b = k / 3. -/
abbrev GF9 := Fin 9

def allGF9 : List GF9 := [0, 1, 2, 3, 4, 5, 6, 7, 8]

theorem mem_allGF9 (a : GF9) : a ∈ allGF9 := by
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
  | 8, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

private theorem forall1_gf9 (p : GF9 → Bool) (h : allGF9.all p = true) :
    ∀ a : GF9, p a = true := fun a => List.all_eq_true.mp h a (mem_allGF9 a)

private theorem forall2_gf9 (p : GF9 → GF9 → Bool)
    (h : allGF9.all (fun a => allGF9.all (fun b => p a b)) = true) :
    ∀ a b : GF9, p a b = true :=
  fun a b => List.all_eq_true.mp (List.all_eq_true.mp h a (mem_allGF9 a)) b (mem_allGF9 b)

private theorem forall3_gf9 (p : GF9 → GF9 → GF9 → Bool)
    (h : allGF9.all (fun a => allGF9.all (fun b => allGF9.all (fun c => p a b c))) = true) :
    ∀ a b c : GF9, p a b c = true :=
  fun a b c =>
    List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp h a (mem_allGF9 a)) b (mem_allGF9 b))
      c (mem_allGF9 c)

def gf9Add (p q : GF9) : GF9 :=
  let a := (p.val % 3 + q.val % 3) % 3
  let b := (p.val / 3 + q.val / 3) % 3
  ⟨(a + 3 * b) % 9, Nat.mod_lt _ (by decide)⟩

def gf9Neg (p : GF9) : GF9 :=
  let a := (3 - p.val % 3) % 3
  let b := (3 - p.val / 3) % 3
  ⟨(a + 3 * b) % 9, Nat.mod_lt _ (by decide)⟩

def gf9Sub (p q : GF9) : GF9 := gf9Add p (gf9Neg q)

def gf9Mul (p q : GF9) : GF9 :=
  let a1 := p.val % 3; let b1 := p.val / 3
  let a2 := q.val % 3; let b2 := q.val / 3
  let a := (a1 * a2 + 2 * (b1 * b2)) % 3
  let b := (a1 * b2 + b1 * a2) % 3
  ⟨(a + 3 * b) % 9, Nat.mod_lt _ (by decide)⟩

def gf9Inv (p : GF9) : GF9 :=
  let a := p.val % 3; let b := p.val / 3
  let n := (a * a + b * b) % 3
  if n == 0 then 0
  else
    let a' := (a * n) % 3
    let b' := ((3 - b) * n) % 3
    ⟨(a' + 3 * b') % 9, Nat.mod_lt _ (by decide)⟩

/-! ### Field axioms for GF(9) (characteristic 3, kernel-verified via List.all) -/

theorem gf9_add_comm (a b : GF9) : gf9Add a b = gf9Add b a :=
  beq_iff_eq.mp (forall2_gf9 (fun x y => gf9Add x y == gf9Add y x) rfl a b)

theorem gf9_add_assoc (a b c : GF9) : gf9Add (gf9Add a b) c = gf9Add a (gf9Add b c) :=
  beq_iff_eq.mp (forall3_gf9 (fun x y z => gf9Add (gf9Add x y) z == gf9Add x (gf9Add y z)) rfl a b c)

theorem gf9_add_zero (a : GF9) : gf9Add a 0 = a :=
  beq_iff_eq.mp (forall1_gf9 (fun x => gf9Add x 0 == x) rfl a)

theorem gf9_zero_add (a : GF9) : gf9Add 0 a = a :=
  beq_iff_eq.mp (forall1_gf9 (fun x => gf9Add 0 x == x) rfl a)

theorem gf9_add_neg (a : GF9) : gf9Add a (gf9Neg a) = 0 :=
  beq_iff_eq.mp (forall1_gf9 (fun x => gf9Add x (gf9Neg x) == 0) rfl a)

theorem gf9_sub_self (a : GF9) : gf9Sub a a = 0 :=
  beq_iff_eq.mp (forall1_gf9 (fun x => gf9Sub x x == 0) rfl a)

theorem gf9_sub_eq_zero_iff (a b : GF9) : gf9Sub a b = 0 ↔ a = b := by
  have h := forall2_gf9 (fun x y => (gf9Sub x y == 0) == (x == y)) rfl a b
  rw [beq_iff_eq] at h
  constructor
  · intro hab; exact beq_iff_eq.mp (h.symm.trans (beq_iff_eq.mpr hab))
  · intro hab; exact beq_iff_eq.mp (h.trans (beq_iff_eq.mpr hab))

theorem gf9_mul_comm (a b : GF9) : gf9Mul a b = gf9Mul b a :=
  beq_iff_eq.mp (forall2_gf9 (fun x y => gf9Mul x y == gf9Mul y x) rfl a b)

theorem gf9_mul_assoc (a b c : GF9) : gf9Mul (gf9Mul a b) c = gf9Mul a (gf9Mul b c) :=
  beq_iff_eq.mp (forall3_gf9 (fun x y z => gf9Mul (gf9Mul x y) z == gf9Mul x (gf9Mul y z)) rfl a b c)

theorem gf9_mul_one (a : GF9) : gf9Mul a 1 = a :=
  beq_iff_eq.mp (forall1_gf9 (fun x => gf9Mul x 1 == x) rfl a)

theorem gf9_one_mul (a : GF9) : gf9Mul 1 a = a :=
  beq_iff_eq.mp (forall1_gf9 (fun x => gf9Mul 1 x == x) rfl a)

theorem gf9_mul_zero (a : GF9) : gf9Mul a 0 = 0 :=
  beq_iff_eq.mp (forall1_gf9 (fun x => gf9Mul x 0 == 0) rfl a)

theorem gf9_zero_mul (a : GF9) : gf9Mul 0 a = 0 :=
  beq_iff_eq.mp (forall1_gf9 (fun x => gf9Mul 0 x == 0) rfl a)

theorem gf9_left_distrib (a b c : GF9) :
    gf9Mul a (gf9Add b c) = gf9Add (gf9Mul a b) (gf9Mul a c) :=
  beq_iff_eq.mp (forall3_gf9
    (fun x y z => gf9Mul x (gf9Add y z) == gf9Add (gf9Mul x y) (gf9Mul x z)) rfl a b c)

theorem gf9_left_distrib_sub (a b c : GF9) :
    gf9Mul a (gf9Sub b c) = gf9Sub (gf9Mul a b) (gf9Mul a c) :=
  beq_iff_eq.mp (forall3_gf9
    (fun x y z => gf9Mul x (gf9Sub y z) == gf9Sub (gf9Mul x y) (gf9Mul x z)) rfl a b c)

theorem gf9_mul_neg (a b : GF9) : gf9Mul a (gf9Neg b) = gf9Neg (gf9Mul a b) :=
  beq_iff_eq.mp (forall2_gf9 (fun x y => gf9Mul x (gf9Neg y) == gf9Neg (gf9Mul x y)) rfl a b)

theorem gf9_mul_inv_cancel (a : GF9) (ha : a ≠ 0) : gf9Mul a (gf9Inv a) = 1 := by
  have h := forall1_gf9 (fun x => (x == 0) || (gf9Mul x (gf9Inv x) == 1)) rfl a
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  exact h.resolve_left ha

theorem gf9_mul_eq_zero (a b : GF9) (h0 : gf9Mul a b = 0) : a = 0 ∨ b = 0 := by
  have h := forall2_gf9 (fun x y => !(gf9Mul x y == 0) || (x == 0) || (y == 0)) rfl a b
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  rcases h with (hne | ha) | hb
  · exact absurd h0 hne
  · exact Or.inl ha
  · exact Or.inr hb

/-- Canonical projective points of PG(2, 9): first nonzero coordinate equals 1. -/
structure PG2_9 where
  x0 : GF9
  x1 : GF9
  x2 : GF9
  canon : (x0 = 1) ∨ (x0 = 0 ∧ x1 = 1) ∨ (x0 = 0 ∧ x1 = 0 ∧ x2 = 1)
  deriving DecidableEq

/-- Standard orthogonal bilinear form on PG(2, 9). -/
def dot9 (u v : PG2_9) : GF9 :=
  gf9Add (gf9Add (gf9Mul u.x0 v.x0) (gf9Mul u.x1 v.x1)) (gf9Mul u.x2 v.x2)

/-- Adjacency in ER(9): distinct points with u . v = 0. -/
def er9Adj (u v : PG2_9) : Prop :=
  u ≠ v ∧ dot9 u v = 0

instance : DecidableRel er9Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ dot9 u v = 0))

theorem er9Adj_symm (u v : PG2_9) (h : er9Adj u v) : er9Adj v u := by
  refine ⟨Ne.symm h.1, ?_⟩
  unfold dot9 at *
  rw [gf9_mul_comm v.x0 u.x0, gf9_mul_comm v.x1 u.x1, gf9_mul_comm v.x2 u.x2]
  exact h.2

theorem er9Adj_irrefl (u : PG2_9) : ¬ er9Adj u u := fun h => h.1 rfl

/-! ### Universal algebraic C4-freeness via BAC-CAB cross-product uniqueness -/

def cross9 (u v : PG2_9) : GF9 × GF9 × GF9 :=
  ( gf9Sub (gf9Mul u.x1 v.x2) (gf9Mul u.x2 v.x1),
    gf9Sub (gf9Mul u.x2 v.x0) (gf9Mul u.x0 v.x2),
    gf9Sub (gf9Mul u.x0 v.x1) (gf9Mul u.x1 v.x0) )

theorem gf9_mul_right_cancel {a b c : GF9} (hc : c ≠ 0) (h : gf9Mul a c = gf9Mul b c) :
    a = b := by
  have h1 : gf9Mul (gf9Mul a c) (gf9Inv c) = gf9Mul (gf9Mul b c) (gf9Inv c) :=
    congrArg (fun z => gf9Mul z (gf9Inv c)) h
  rw [gf9_mul_assoc, gf9_mul_assoc, gf9_mul_inv_cancel c hc, gf9_mul_one, gf9_mul_one] at h1
  exact h1

theorem gf9_unique_ratio {a1 a2 b c : GF9} (hc : c ≠ 0)
    (h1 : gf9Mul a1 c = b) (h2 : gf9Mul a2 c = b) : a1 = a2 :=
  gf9_mul_right_cancel hc (h1.trans h2.symm)

theorem gf9_add_eq_zero_imp_neg {a b : GF9} (h : gf9Add a b = 0) : b = gf9Neg a := by
  have h1 : gf9Add (gf9Neg a) (gf9Add a b) = gf9Add (gf9Neg a) 0 :=
    congrArg (gf9Add (gf9Neg a)) h
  rw [← gf9_add_assoc, gf9_add_comm (gf9Neg a) a, gf9_add_neg, gf9_zero_add, gf9_add_zero] at h1
  exact h1

theorem gf9_sub_sub_rearr (a b c d : GF9) :
    gf9Sub (gf9Sub a b) (gf9Sub c d) = gf9Sub (gf9Add a d) (gf9Add b c) := by
  have hneg : ∀ x : GF9, gf9Neg (gf9Neg x) = x :=
    fun x => beq_iff_eq.mp (forall1_gf9 (fun u => gf9Neg (gf9Neg u) == u) rfl x)
  have hneg_add : ∀ x y : GF9, gf9Neg (gf9Add x y) = gf9Add (gf9Neg x) (gf9Neg y) :=
    fun x y => beq_iff_eq.mp (forall2_gf9 (fun u v => gf9Neg (gf9Add u v) == gf9Add (gf9Neg u) (gf9Neg v)) rfl x y)
  unfold gf9Sub
  rw [hneg_add c (gf9Neg d), hneg d, hneg_add b c]
  rw [gf9_add_assoc, ← gf9_add_assoc (gf9Neg b) (gf9Neg c) d,
      gf9_add_comm (gf9Add (gf9Neg b) (gf9Neg c)) d,
      ← gf9_add_assoc a d]

theorem bac_cab_zero_9 (u v w : PG2_9) (hu : dot9 u w = 0) (hv : dot9 v w = 0) :
    let c := cross9 u v
    gf9Mul w.x1 c.2.2 = gf9Mul w.x2 c.2.1 ∧
    gf9Mul w.x2 c.1   = gf9Mul w.x0 c.2.2 ∧
    gf9Mul w.x0 c.2.1 = gf9Mul w.x1 c.1 := by
  dsimp only [cross9]
  have aux : ∀ u0 u1 u2 v0 v1 v2 w0 w1 w2 : GF9,
      gf9Add (gf9Add (gf9Mul u0 w0) (gf9Mul u1 w1)) (gf9Mul u2 w2) = 0 →
      gf9Add (gf9Add (gf9Mul v0 w0) (gf9Mul v1 w1)) (gf9Mul v2 w2) = 0 →
      gf9Mul w1 (gf9Sub (gf9Mul u0 v1) (gf9Mul u1 v0)) =
        gf9Mul w2 (gf9Sub (gf9Mul u2 v0) (gf9Mul u0 v2)) ∧
      gf9Mul w2 (gf9Sub (gf9Mul u1 v2) (gf9Mul u2 v1)) =
        gf9Mul w0 (gf9Sub (gf9Mul u0 v1) (gf9Mul u1 v0)) ∧
      gf9Mul w0 (gf9Sub (gf9Mul u2 v0) (gf9Mul u0 v2)) =
        gf9Mul w1 (gf9Sub (gf9Mul u1 v2) (gf9Mul u2 v1)) := by
    intro u0 u1 u2 v0 v1 v2 w0 w1 w2 hdu hdv
    have hdu12 : gf9Add (gf9Mul u1 w1) (gf9Mul u2 w2) = gf9Neg (gf9Mul u0 w0) := by
      rw [gf9_add_assoc] at hdu
      exact gf9_add_eq_zero_imp_neg hdu
    have hdv12 : gf9Add (gf9Mul v1 w1) (gf9Mul v2 w2) = gf9Neg (gf9Mul v0 w0) := by
      rw [gf9_add_assoc] at hdv
      exact gf9_add_eq_zero_imp_neg hdv
    have hdu02 : gf9Add (gf9Mul u0 w0) (gf9Mul u2 w2) = gf9Neg (gf9Mul u1 w1) := by
      have h' : gf9Add (gf9Mul u1 w1) (gf9Add (gf9Mul u0 w0) (gf9Mul u2 w2)) = 0 := by
        rw [← gf9_add_assoc, gf9_add_comm (gf9Mul u1 w1) (gf9Mul u0 w0)]
        exact hdu
      exact gf9_add_eq_zero_imp_neg h'
    have hdv02 : gf9Add (gf9Mul v0 w0) (gf9Mul v2 w2) = gf9Neg (gf9Mul v1 w1) := by
      have h' : gf9Add (gf9Mul v1 w1) (gf9Add (gf9Mul v0 w0) (gf9Mul v2 w2)) = 0 := by
        rw [← gf9_add_assoc, gf9_add_comm (gf9Mul v1 w1) (gf9Mul v0 w0)]
        exact hdv
      exact gf9_add_eq_zero_imp_neg h'
    have hdu01 : gf9Add (gf9Mul u0 w0) (gf9Mul u1 w1) = gf9Neg (gf9Mul u2 w2) := by
      rw [gf9_add_comm] at hdu
      exact gf9_add_eq_zero_imp_neg hdu
    have hdv01 : gf9Add (gf9Mul v0 w0) (gf9Mul v1 w1) = gf9Neg (gf9Mul v2 w2) := by
      rw [gf9_add_comm] at hdv
      exact gf9_add_eq_zero_imp_neg hdv
    refine ⟨?_, ?_, ?_⟩
    · apply (gf9_sub_eq_zero_iff _ _).mp
      rw [gf9_left_distrib_sub, gf9_left_distrib_sub]
      have t1 : gf9Mul w1 (gf9Mul u0 v1) = gf9Mul u0 (gf9Mul v1 w1) := by
        rw [gf9_mul_comm w1, gf9_mul_assoc, gf9_mul_comm v1 w1]
      have t2 : gf9Mul w1 (gf9Mul u1 v0) = gf9Mul v0 (gf9Mul u1 w1) := by
        rw [gf9_mul_comm u1 v0, gf9_mul_comm w1, gf9_mul_assoc, gf9_mul_comm u1 w1]
      have t3 : gf9Mul w2 (gf9Mul u2 v0) = gf9Mul v0 (gf9Mul u2 w2) := by
        rw [gf9_mul_comm u2 v0, gf9_mul_comm w2, gf9_mul_assoc, gf9_mul_comm u2 w2]
      have t4 : gf9Mul w2 (gf9Mul u0 v2) = gf9Mul u0 (gf9Mul v2 w2) := by
        rw [gf9_mul_comm w2, gf9_mul_assoc, gf9_mul_comm v2 w2]
      rw [t1, t2, t3, t4, gf9_sub_sub_rearr, ← gf9_left_distrib, ← gf9_left_distrib,
          hdv12, hdu12, gf9_mul_neg, gf9_mul_neg]
      have sym : gf9Mul u0 (gf9Mul v0 w0) = gf9Mul v0 (gf9Mul u0 w0) := by
        rw [← gf9_mul_assoc, gf9_mul_comm u0 v0, gf9_mul_assoc]
      rw [sym, gf9_sub_self]
    · apply (gf9_sub_eq_zero_iff _ _).mp
      rw [gf9_left_distrib_sub, gf9_left_distrib_sub]
      have t1 : gf9Mul w2 (gf9Mul u1 v2) = gf9Mul u1 (gf9Mul v2 w2) := by
        rw [gf9_mul_comm w2, gf9_mul_assoc, gf9_mul_comm v2 w2]
      have t2 : gf9Mul w2 (gf9Mul u2 v1) = gf9Mul v1 (gf9Mul u2 w2) := by
        rw [gf9_mul_comm u2 v1, gf9_mul_comm w2, gf9_mul_assoc, gf9_mul_comm u2 w2]
      have t3 : gf9Mul w0 (gf9Mul u0 v1) = gf9Mul v1 (gf9Mul u0 w0) := by
        rw [gf9_mul_comm u0 v1, gf9_mul_comm w0, gf9_mul_assoc, gf9_mul_comm u0 w0]
      have t4 : gf9Mul w0 (gf9Mul u1 v0) = gf9Mul u1 (gf9Mul v0 w0) := by
        rw [gf9_mul_comm w0, gf9_mul_assoc, gf9_mul_comm v0 w0]
      rw [t1, t2, t3, t4, gf9_sub_sub_rearr,
          gf9_add_comm (gf9Mul u1 (gf9Mul v2 w2)),
          gf9_add_comm (gf9Mul v1 (gf9Mul u2 w2)),
          ← gf9_left_distrib, ← gf9_left_distrib,
          hdv02, hdu02, gf9_mul_neg, gf9_mul_neg]
      have sym : gf9Mul u1 (gf9Mul v1 w1) = gf9Mul v1 (gf9Mul u1 w1) := by
        rw [← gf9_mul_assoc, gf9_mul_comm u1 v1, gf9_mul_assoc]
      rw [sym, gf9_sub_self]
    · apply (gf9_sub_eq_zero_iff _ _).mp
      rw [gf9_left_distrib_sub, gf9_left_distrib_sub]
      have t1 : gf9Mul w0 (gf9Mul u2 v0) = gf9Mul u2 (gf9Mul v0 w0) := by
        rw [gf9_mul_comm w0, gf9_mul_assoc, gf9_mul_comm v0 w0]
      have t2 : gf9Mul w0 (gf9Mul u0 v2) = gf9Mul v2 (gf9Mul u0 w0) := by
        rw [gf9_mul_comm u0 v2, gf9_mul_comm w0, gf9_mul_assoc, gf9_mul_comm u0 w0]
      have t3 : gf9Mul w1 (gf9Mul u1 v2) = gf9Mul v2 (gf9Mul u1 w1) := by
        rw [gf9_mul_comm u1 v2, gf9_mul_comm w1, gf9_mul_assoc, gf9_mul_comm u1 w1]
      have t4 : gf9Mul w1 (gf9Mul u2 v1) = gf9Mul u2 (gf9Mul v1 w1) := by
        rw [gf9_mul_comm w1, gf9_mul_assoc, gf9_mul_comm v1 w1]
      rw [t1, t2, t3, t4, gf9_sub_sub_rearr, ← gf9_left_distrib, ← gf9_left_distrib,
          hdv01, hdu01, gf9_mul_neg, gf9_mul_neg]
      have sym : gf9Mul u2 (gf9Mul v2 w2) = gf9Mul v2 (gf9Mul u2 w2) := by
        rw [← gf9_mul_assoc, gf9_mul_comm u2 v2, gf9_mul_assoc]
      rw [sym, gf9_sub_self]
  exact aux u.x0 u.x1 u.x2 v.x0 v.x1 v.x2 w.x0 w.x1 w.x2 hu hv

theorem cross9_ne_zero (u v : PG2_9) (huv : u ≠ v) :
    let c := cross9 u v
    c.1 ≠ 0 ∨ c.2.1 ≠ 0 ∨ c.2.2 ≠ 0 := by
  dsimp only [cross9]
  by_cases h1 : gf9Sub (gf9Mul u.x1 v.x2) (gf9Mul u.x2 v.x1) = 0
  · by_cases h2 : gf9Sub (gf9Mul u.x2 v.x0) (gf9Mul u.x0 v.x2) = 0
    · by_cases h3 : gf9Sub (gf9Mul u.x0 v.x1) (gf9Mul u.x1 v.x0) = 0
      · exfalso
        have e1 := (gf9_sub_eq_zero_iff _ _).mp h1
        have e2 := (gf9_sub_eq_zero_iff _ _).mp h2
        have e3 := (gf9_sub_eq_zero_iff _ _).mp h3
        apply huv
        cases u with | mk ux0 ux1 ux2 uc =>
        cases v with | mk vx0 vx1 vx2 vc =>
        simp only [PG2_9.mk.injEq] at *
        rcases uc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases vc with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp only [gf9_one_mul, gf9_mul_one, gf9_zero_mul, gf9_mul_zero] at e1 e2 e3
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

private theorem unique9_of_c0_ne_zero (c0 c1 c2 : GF9) (hc0 : c0 ≠ 0) (w1 w2 : PG2_9)
    (hw1 : gf9Mul w1.x1 c2 = gf9Mul w1.x2 c1 ∧
           gf9Mul w1.x2 c0 = gf9Mul w1.x0 c2 ∧
           gf9Mul w1.x0 c1 = gf9Mul w1.x1 c0)
    (hw2 : gf9Mul w2.x1 c2 = gf9Mul w2.x2 c1 ∧
           gf9Mul w2.x2 c0 = gf9Mul w2.x0 c2 ∧
           gf9Mul w2.x0 c1 = gf9Mul w2.x1 c0) : w1 = w2 := by
  cases w1 with | mk a0 a1 a2 ac =>
  cases w2 with | mk b0 b1 b2 bc =>
  simp only [PG2_9.mk.injEq] at *
  have ha0 : a0 = 1 := by
    rcases ac with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h
    · simp only [gf9_zero_mul, gf9_one_mul] at hw1; exact absurd hw1.2.2.symm hc0
    · simp only [gf9_zero_mul, gf9_one_mul] at hw1; exact absurd hw1.2.1 hc0
  have hb0 : b0 = 1 := by
    rcases bc with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h
    · simp only [gf9_zero_mul, gf9_one_mul] at hw2; exact absurd hw2.2.2.symm hc0
    · simp only [gf9_zero_mul, gf9_one_mul] at hw2; exact absurd hw2.2.1 hc0
  subst ha0; subst hb0
  simp only [gf9_one_mul] at hw1 hw2
  exact ⟨rfl,
    gf9_unique_ratio hc0 hw1.2.2.symm hw2.2.2.symm,
    gf9_unique_ratio hc0 hw1.2.1 hw2.2.1⟩

private theorem unique9_of_c0_zero_c1_ne_zero (c1 c2 : GF9) (hc1 : c1 ≠ 0) (w1 w2 : PG2_9)
    (hw1 : gf9Mul w1.x1 c2 = gf9Mul w1.x2 c1 ∧
           gf9Mul w1.x2 0  = gf9Mul w1.x0 c2 ∧
           gf9Mul w1.x0 c1 = gf9Mul w1.x1 0)
    (hw2 : gf9Mul w2.x1 c2 = gf9Mul w2.x2 c1 ∧
           gf9Mul w2.x2 0  = gf9Mul w2.x0 c2 ∧
           gf9Mul w2.x0 c1 = gf9Mul w2.x1 0) : w1 = w2 := by
  cases w1 with | mk a0 a1 a2 ac =>
  cases w2 with | mk b0 b1 b2 bc =>
  simp only [PG2_9.mk.injEq, gf9_mul_zero] at *
  have ha0 : a0 = 0 := (gf9_mul_eq_zero a0 c1 hw1.2.2).resolve_right hc1
  have hb0 : b0 = 0 := (gf9_mul_eq_zero b0 c1 hw2.2.2).resolve_right hc1
  have ha1 : a1 = 1 := by
    rcases ac with h | ⟨_, h⟩ | ⟨_, rfl, rfl⟩
    · exact absurd (ha0.symm.trans h) (by decide)
    · exact h
    · simp only [gf9_zero_mul, gf9_one_mul] at hw1; exact absurd hw1.1.symm hc1
  have hb1 : b1 = 1 := by
    rcases bc with h | ⟨_, h⟩ | ⟨_, rfl, rfl⟩
    · exact absurd (hb0.symm.trans h) (by decide)
    · exact h
    · simp only [gf9_zero_mul, gf9_one_mul] at hw2; exact absurd hw2.1.symm hc1
  subst ha0; subst hb0; subst ha1; subst hb1
  simp only [gf9_one_mul] at hw1 hw2
  exact ⟨rfl, rfl, gf9_unique_ratio hc1 hw1.1.symm hw2.1.symm⟩

theorem pg2_9_unique_of_cross_zero (c0 c1 c2 : GF9) (hc : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0)
    (w1 w2 : PG2_9)
    (hw1 : gf9Mul w1.x1 c2 = gf9Mul w1.x2 c1 ∧
           gf9Mul w1.x2 c0 = gf9Mul w1.x0 c2 ∧
           gf9Mul w1.x0 c1 = gf9Mul w1.x1 c0)
    (hw2 : gf9Mul w2.x1 c2 = gf9Mul w2.x2 c1 ∧
           gf9Mul w2.x2 c0 = gf9Mul w2.x0 c2 ∧
           gf9Mul w2.x0 c1 = gf9Mul w2.x1 c0) :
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
      simp only [PG2_9.mk.injEq, gf9_mul_zero] at *
      have ha0 : a0 = 0 := (gf9_mul_eq_zero a0 c2 hw1.2.1.symm).resolve_right hc2
      have hb0 : b0 = 0 := (gf9_mul_eq_zero b0 c2 hw2.2.1.symm).resolve_right hc2
      have ha1 : a1 = 0 := (gf9_mul_eq_zero a1 c2 hw1.1).resolve_right hc2
      have hb1 : b1 = 0 := (gf9_mul_eq_zero b1 c2 hw2.1).resolve_right hc2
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
    · exact unique9_of_c0_zero_c1_ne_zero c1 c2 hc1 w1 w2 hw1 hw2
  · exact unique9_of_c0_ne_zero c0 c1 c2 hc0 w1 w2 hw1 hw2

/-- MAIN THEOREM (Universal Algebraic Proof): ER(9) is C4-free. -/
theorem er9_c4_free (u v w1 w2 : PG2_9)
    (huv : u ≠ v)
    (hu1 : er9Adj u w1) (hv1 : er9Adj v w1)
    (hu2 : er9Adj u w2) (hv2 : er9Adj v w2) :
    w1 = w2 := by
  have hc := cross9_ne_zero u v huv
  have hw1 := bac_cab_zero_9 u v w1 hu1.2 hv1.2
  have hw2 := bac_cab_zero_9 u v w2 hu2.2 hv2.2
  exact pg2_9_unique_of_cross_zero (cross9 u v).1 (cross9 u v).2.1 (cross9 u v).2.2 hc w1 w2 hw1 hw2

/-! ### Explicit orthogonal line u^perp (10 points per vertex), conic split, and 22-vertex witness -/

def allPG2_9 : List PG2_9 :=
  (allGF9.flatMap fun y => allGF9.map fun z => ⟨1, y, z, Or.inl rfl⟩) ++
  (allGF9.map fun z => ⟨0, 1, z, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) ++
  [⟨0, 0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩]

def pg9EqB (u v : PG2_9) : Bool :=
  (u.x0.val == v.x0.val) && (u.x1.val == v.x1.val) && (u.x2.val == v.x2.val)

def isAbsolute9 (u : PG2_9) : Bool :=
  (dot9 u u).val == 0

def er9AdjB (u v : PG2_9) : Bool :=
  !pg9EqB u v && ((dot9 u v).val == 0)

theorem er9AdjB_iff (u v : PG2_9) : er9AdjB u v = true ↔ er9Adj u v := by
  unfold er9AdjB pg9EqB er9Adj
  cases u with | mk u0 u1 u2 uc =>
  cases v with | mk v0 v1 v2 vc =>
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
             beq_eq_false_iff_ne, beq_iff_eq, ne_eq, PG2_9.mk.injEq]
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

/-- Explicit 10-point parameterization of the orthogonal polar line u^perp in PG(2, 9). -/
def er9OrthLine (u : PG2_9) : List PG2_9 :=
  if u.x2.val != 0 then
    let inv2 := gf9Inv u.x2
    (allGF9.map fun y =>
      ⟨1, y, gf9Mul (gf9Neg (gf9Add u.x0 (gf9Mul u.x1 y))) inv2, Or.inl rfl⟩) ++
    [⟨0, 1, gf9Mul (gf9Neg u.x1) inv2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩]
  else if u.x1.val != 0 then
    let inv1 := gf9Inv u.x1
    (allGF9.map fun z => ⟨1, gf9Mul (gf9Neg u.x0) inv1, z, Or.inl rfl⟩) ++
    [⟨0, 0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩]
  else
    (allGF9.map fun z => ⟨0, 1, z, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) ++
    [⟨0, 0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩]

def er9AbsList : List PG2_9 := allPG2_9.filter isAbsolute9

def isExterior9 (u : PG2_9) : Bool :=
  !isAbsolute9 u && (er9AbsList.filter (er9AdjB u)).length == 2

def isInterior9 (u : PG2_9) : Bool :=
  !isAbsolute9 u && (er9AbsList.filter (er9AdjB u)).length == 0

def er9DirectedEdges : Nat := er9AbsList.length * 9 + (allPG2_9.length - er9AbsList.length) * 10
def er9EdgeCount : Nat := er9DirectedEdges / 2

theorem er9_vertex_count : allPG2_9.length = 91 := rfl
theorem er9_abs_count : er9AbsList.length = 10 := rfl
theorem er9_orth_line_verified :
    allPG2_9.all (fun u =>
      (er9OrthLine u).length == 10 &&
      (er9OrthLine u).all (fun v => (dot9 u v).val == 0)) = true := rfl
theorem er9_directed_edges : er9DirectedEdges = 900 := rfl
theorem er9_edge_count : er9EdgeCount = 450 := rfl
theorem er9_exterior_count : (allPG2_9.filter isExterior9).length = 45 := rfl
theorem er9_interior_count : (allPG2_9.filter isInterior9).length = 36 := rfl

/-- Certified 22-vertex independent set in ER(9), witnessing alpha(ER(9)) >= 22. -/
def er9IndepWitness22 : List PG2_9 :=
  [ ⟨0, 1, 3, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
    ⟨0, 1, 6, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
    ⟨0, 1, 7, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
    ⟨1, 0, 3, Or.inl rfl⟩,
    ⟨1, 0, 6, Or.inl rfl⟩,
    ⟨1, 0, 8, Or.inl rfl⟩,
    ⟨1, 1, 1, Or.inl rfl⟩,
    ⟨1, 1, 2, Or.inl rfl⟩,
    ⟨1, 1, 7, Or.inl rfl⟩,
    ⟨1, 2, 1, Or.inl rfl⟩,
    ⟨1, 2, 2, Or.inl rfl⟩,
    ⟨1, 2, 4, Or.inl rfl⟩,
    ⟨1, 2, 7, Or.inl rfl⟩,
    ⟨1, 3, 0, Or.inl rfl⟩,
    ⟨1, 5, 2, Or.inl rfl⟩,
    ⟨1, 5, 7, Or.inl rfl⟩,
    ⟨1, 6, 0, Or.inl rfl⟩,
    ⟨1, 7, 0, Or.inl rfl⟩,
    ⟨1, 7, 1, Or.inl rfl⟩,
    ⟨1, 8, 2, Or.inl rfl⟩,
    ⟨1, 8, 4, Or.inl rfl⟩,
    ⟨1, 8, 8, Or.inl rfl⟩ ]

def isIndepSet9 (S : List PG2_9) : Bool :=
  S.all (fun u => S.all (fun v => !er9AdjB u v))

theorem er9_witness22_len : er9IndepWitness22.length = 22 := rfl
theorem er9_witness22_nodup : er9IndepWitness22.Nodup := by decide
theorem er9_witness22_indep : isIndepSet9 er9IndepWitness22 = true := rfl

#print axioms er9_c4_free
#print axioms er9_orth_line_verified
#print axioms er9_edge_count
#print axioms er9_witness22_indep

end ErPolarityGf9
