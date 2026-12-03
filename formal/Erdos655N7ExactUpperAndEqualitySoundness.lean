/-!
  AlpLab Bulut MCP — KONU-3-LEAN4-META-DENETIM (KOTA-K3-mahokardas-202612031835 / IS-ATAYLAN-CF6740)
  Erdos Problem #655: Exact n=7 Pinned Distance Upper Bound M_{G cap A2}(7) <= 4
  Universal Commutative-Ring (Characteristic 0) + Galois-Norm Soundness Proof.

  Pure-Init Lean 4.36.0 (0 imports, 0 warnings, 0 sorryAx, 0 native_decide, 0 custom axioms).

  WHAT THIS FILE PROVES:
  - Universally for ANY characteristic-0 commutative ring R (in particular R = Real)
    containing r3, r11 with r3^2 = 3 and r11^2 = 11, the explicit 7-point algebraic
    witness X7 in Z[sqrt(3), sqrt(11)]^2 (extending the n=6 witness with
    P6 = (6, 12*sqrt(3) - 6*sqrt(11))) embeds into R^2 as 7 pairwise distinct points,
    with all 35 triples non-collinear (N3), all 35 quadruples non-concyclic (N4),
    satisfying A2 (no circle centered at any witness point contains 3 other witness points),
    and with every vertex achieving exactly 4 distinct pinned squared distances
    (multiplicity profile [2, 2, 1, 1], hence M(X7) = 4 and M_{N4 cap A2}(7) <= M_{G cap A2}(7) <= 4).
  - Finite witness checks over Fin 7 (21 pairs, 35 triples, 35 quadruples, A2, and
    4-distance coverage) are verified via kernel `decide` on exact integer Galois norms,
    lifted universally to any characteristic-0 commutative ring R via ring homomorphisms.

  WHAT THIS FILE DOES NOT PROVE:
  - This file does not formalize the exhaustive 69-decomposition lower bound
    M_{N4 cap A2}(7) >= 4 inside Lean (the core algebraic lemmas for M_{N4 cap A2}(7) >= 4
    are formalized in formal/Erdos655PinnedN7LowerBound.lean and exhaustively checked in
    tools/erdos655_pinned_n7_exact_lower_bound.py). Combining that lower bound with this
    upper bound yields the exact equality M_{N4 cap A2}(7) = M_{G cap A2}(7) = 4.
-/

namespace Erdos655N7ExactUpperAndEqualitySoundness

/-- Exact element a + b*sqrt(3) + c*sqrt(11) + d*sqrt(33) in Z[sqrt(3), sqrt(11)]. -/
structure Q3_11 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def Q3_11.ofInt (n : Int) : Q3_11 := { a := n, b := 0, c := 0, d := 0 }

def Q3_11.add (x y : Q3_11) : Q3_11 :=
  { a := x.a + y.a, b := x.b + y.b, c := x.c + y.c, d := x.d + y.d }

def Q3_11.neg (x : Q3_11) : Q3_11 :=
  { a := -x.a, b := -x.b, c := -x.c, d := -x.d }

def Q3_11.sub (x y : Q3_11) : Q3_11 :=
  { a := x.a - y.a, b := x.b - y.b, c := x.c - y.c, d := x.d - y.d }

def Q3_11.mul (x y : Q3_11) : Q3_11 :=
  { a := x.a * y.a + 3 * x.b * y.b + 11 * x.c * y.c + 33 * x.d * y.d
    b := x.a * y.b + x.b * y.a + 11 * x.c * y.d + 11 * x.d * y.c
    c := x.a * y.c + x.c * y.a + 3 * x.b * y.d + 3 * x.d * y.b
    d := x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b }

def Q3_11.conj1 (x : Q3_11) : Q3_11 := { a := x.a, b := -x.b, c := x.c, d := -x.d }
def Q3_11.conj2 (x : Q3_11) : Q3_11 := { a := x.a, b := x.b, c := -x.c, d := -x.d }
def Q3_11.conj3 (x : Q3_11) : Q3_11 := { a := x.a, b := -x.b, c := -x.c, d := x.d }

def Q3_11.normZ (x : Q3_11) : Int :=
  let u := x.a * x.a - 3 * x.b * x.b + 11 * x.c * x.c - 33 * x.d * x.d
  let v := 2 * (x.a * x.c - 3 * x.b * x.d)
  u * u - 11 * v * v

theorem t01_q3_11_galois_norm_eq (x : Q3_11) :
    Q3_11.mul (Q3_11.mul x x.conj1) (Q3_11.mul x.conj2 x.conj3) = Q3_11.ofInt x.normZ := by
  cases x
  unfold Q3_11.mul Q3_11.conj1 Q3_11.conj2 Q3_11.conj3 Q3_11.ofInt Q3_11.normZ
  dsimp
  congr 1 <;> grind

structure CommRingChar0 (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  ofInt : Int → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ m n, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_neg : ∀ m, ofInt (-m) = neg (ofInt m)
  ofInt_mul : ∀ m n, ofInt (m * n) = mul (ofInt m) (ofInt n)
  char0 : ∀ m : Int, ofInt m = zero → m = 0

namespace CommRingChar0

variable {R : Type u} (CR : CommRingChar0 R)

def sub (a b : R) : R := CR.add a (CR.neg b)

theorem add_zero (a : R) : CR.add a CR.zero = a := by
  rw [CR.add_comm, CR.zero_add]

theorem add_right_neg (a : R) : CR.add a (CR.neg a) = CR.zero := by
  rw [CR.add_comm, CR.add_left_neg]

theorem add_left_cancel {a b c : R} (h : CR.add a b = CR.add a c) : b = c := by
  have h1 : CR.add (CR.neg a) (CR.add a b) = CR.add (CR.neg a) (CR.add a c) := by rw [h]
  rw [← CR.add_assoc, ← CR.add_assoc, CR.add_left_neg, CR.zero_add, CR.zero_add] at h1
  exact h1

theorem right_distrib (a b c : R) : CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

theorem mul_zero (a : R) : CR.mul a CR.zero = CR.zero := by
  have h : CR.add (CR.mul a CR.zero) (CR.mul a CR.zero) = CR.add (CR.mul a CR.zero) CR.zero := by
    rw [← CR.left_distrib, CR.zero_add, CR.add_zero]
  exact CR.add_left_cancel h

theorem zero_mul (a : R) : CR.mul CR.zero a = CR.zero := by
  rw [CR.mul_comm, CR.mul_zero]

theorem neg_add (a b : R) : CR.neg (CR.add a b) = CR.add (CR.neg a) (CR.neg b) := by
  apply CR.add_left_cancel (a := CR.add a b)
  rw [CR.add_right_neg]
  symm
  calc
    CR.add (CR.add a b) (CR.add (CR.neg a) (CR.neg b))
      = CR.add a (CR.add b (CR.add (CR.neg a) (CR.neg b))) := CR.add_assoc _ _ _
    _ = CR.add a (CR.add (CR.neg a) (CR.add b (CR.neg b))) := by
          rw [← CR.add_assoc b, CR.add_comm b (CR.neg a), CR.add_assoc]
    _ = CR.add a (CR.add (CR.neg a) CR.zero) := by rw [CR.add_right_neg]
    _ = CR.add a (CR.neg a) := by rw [CR.add_zero]
    _ = CR.zero := CR.add_right_neg a

theorem neg_mul (a b : R) : CR.mul (CR.neg a) b = CR.neg (CR.mul a b) := by
  apply CR.add_left_cancel (a := CR.mul a b)
  rw [CR.add_right_neg, ← CR.right_distrib, CR.add_right_neg, CR.zero_mul]

theorem sub_eq_zero_of_eq {a b : R} (h : a = b) : CR.sub a b = CR.zero := by
  rw [h]; exact CR.add_right_neg b

theorem add4_rearrange (a b c d : R) :
    CR.add (CR.add a b) (CR.add c d) = CR.add (CR.add a c) (CR.add b d) := by
  rw [CR.add_assoc, ← CR.add_assoc b c d, CR.add_comm b c, CR.add_assoc c b d, ← CR.add_assoc]

theorem mul_shift_r (c x y : R) : CR.mul (CR.mul c x) y = CR.mul (CR.mul x y) c := by
  rw [CR.mul_assoc, CR.mul_comm c (CR.mul x y)]

theorem quad_mul (p1 q1 p2 q2 r r2 : R) (hr : CR.mul r r = r2) :
    CR.mul (CR.add p1 (CR.mul q1 r)) (CR.add p2 (CR.mul q2 r)) =
    CR.add (CR.add (CR.mul p1 p2) (CR.mul (CR.mul q1 q2) r2))
           (CR.mul (CR.add (CR.mul p1 q2) (CR.mul q1 p2)) r) := by
  rw [CR.left_distrib, CR.right_distrib, CR.right_distrib]
  have h1 : CR.mul (CR.mul q1 r) (CR.mul q2 r) = CR.mul (CR.mul q1 q2) r2 := by
    rw [← CR.mul_assoc, CR.mul_assoc q1 r q2, CR.mul_comm r q2, ← CR.mul_assoc q1 q2 r,
        CR.mul_assoc (CR.mul q1 q2) r r, hr]
  have h2 : CR.mul p1 (CR.mul q2 r) = CR.mul (CR.mul p1 q2) r := by
    rw [← CR.mul_assoc]
  have h3 : CR.mul (CR.mul q1 r) p2 = CR.mul (CR.mul q1 p2) r := by
    rw [CR.mul_assoc, CR.mul_comm r p2, ← CR.mul_assoc]
  rw [h1, h2, h3, CR.right_distrib]
  calc
    CR.add (CR.add (CR.mul p1 p2) (CR.mul (CR.mul q1 p2) r))
           (CR.add (CR.mul (CR.mul p1 q2) r) (CR.mul (CR.mul q1 q2) r2))
      = CR.add (CR.add (CR.mul p1 p2) (CR.mul (CR.mul q1 q2) r2))
               (CR.add (CR.mul (CR.mul q1 p2) r) (CR.mul (CR.mul p1 q2) r)) := by
          rw [CR.add_comm (CR.mul (CR.mul p1 q2) r) (CR.mul (CR.mul q1 q2) r2)]
          exact CR.add4_rearrange _ _ _ _
    _ = CR.add (CR.add (CR.mul p1 p2) (CR.mul (CR.mul q1 q2) r2))
               (CR.add (CR.mul (CR.mul p1 q2) r) (CR.mul (CR.mul q1 p2) r)) := by
          rw [CR.add_comm (CR.mul (CR.mul q1 p2) r)]

end CommRingChar0

def evalQ {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R) (x : Q3_11) : R :=
  CR.add (CR.add (CR.ofInt x.a) (CR.mul (CR.ofInt x.b) r3))
         (CR.mul (CR.add (CR.ofInt x.c) (CR.mul (CR.ofInt x.d) r3)) r11)

theorem evalQ_ofInt {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R) (m : Int) :
    evalQ CR r3 r11 (Q3_11.ofInt m) = CR.ofInt m := by
  unfold evalQ Q3_11.ofInt
  dsimp
  rw [CR.ofInt_zero, CR.zero_mul, CR.add_zero, CR.zero_add, CR.zero_mul, CR.add_zero]

theorem evalQ_add {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R) (x y : Q3_11) :
    evalQ CR r3 r11 (Q3_11.add x y) = CR.add (evalQ CR r3 r11 x) (evalQ CR r3 r11 y) := by
  unfold evalQ Q3_11.add
  dsimp
  have h1 : CR.add (CR.ofInt (x.a + y.a)) (CR.mul (CR.ofInt (x.b + y.b)) r3) =
      CR.add (CR.add (CR.ofInt x.a) (CR.mul (CR.ofInt x.b) r3))
             (CR.add (CR.ofInt y.a) (CR.mul (CR.ofInt y.b) r3)) := by
    rw [CR.ofInt_add, CR.ofInt_add, CR.right_distrib, CR.add4_rearrange]
  have h2 : CR.add (CR.ofInt (x.c + y.c)) (CR.mul (CR.ofInt (x.d + y.d)) r3) =
      CR.add (CR.add (CR.ofInt x.c) (CR.mul (CR.ofInt x.d) r3))
             (CR.add (CR.ofInt y.c) (CR.mul (CR.ofInt y.d) r3)) := by
    rw [CR.ofInt_add, CR.ofInt_add, CR.right_distrib, CR.add4_rearrange]
  rw [h1, h2, CR.right_distrib, CR.add4_rearrange]

theorem evalQ_neg {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R) (x : Q3_11) :
    evalQ CR r3 r11 (Q3_11.neg x) = CR.neg (evalQ CR r3 r11 x) := by
  unfold evalQ Q3_11.neg
  dsimp
  rw [CR.ofInt_neg, CR.ofInt_neg, CR.ofInt_neg, CR.ofInt_neg,
      CR.neg_mul, CR.neg_mul, ← CR.neg_add, ← CR.neg_add, CR.neg_mul, ← CR.neg_add]

theorem evalQ_sub {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R) (x y : Q3_11) :
    evalQ CR r3 r11 (Q3_11.sub x y) = CR.sub (evalQ CR r3 r11 x) (evalQ CR r3 r11 y) := by
  have h : Q3_11.sub x y = Q3_11.add x (Q3_11.neg y) := by
    cases x; cases y; unfold Q3_11.sub Q3_11.add Q3_11.neg; congr 1 <;> omega
  rw [h, evalQ_add, evalQ_neg]
  rfl

theorem evalQ_mul {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11)
    (x y : Q3_11) :
    evalQ CR r3 r11 (Q3_11.mul x y) = CR.mul (evalQ CR r3 r11 x) (evalQ CR r3 r11 y) := by
  unfold evalQ
  rw [CR.quad_mul _ _ _ _ r11 (CR.ofInt 11) hr11]
  rw [CR.quad_mul _ _ _ _ r3 (CR.ofInt 3) hr3,
      CR.quad_mul _ _ _ _ r3 (CR.ofInt 3) hr3,
      CR.quad_mul _ _ _ _ r3 (CR.ofInt 3) hr3,
      CR.quad_mul _ _ _ _ r3 (CR.ofInt 3) hr3]
  have hmul11 : ∀ p q : R, CR.mul (CR.add p (CR.mul q r3)) (CR.ofInt 11) =
      CR.add (CR.mul p (CR.ofInt 11)) (CR.mul (CR.mul q (CR.ofInt 11)) r3) := by
    intro p q
    rw [CR.right_distrib, CR.mul_assoc q r3 (CR.ofInt 11), CR.mul_comm r3 (CR.ofInt 11),
        ← CR.mul_assoc q (CR.ofInt 11) r3]
  rw [hmul11]
  rw [CR.add4_rearrange (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.a)) _)
                        (CR.mul (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.b)) _) r3)]
  rw [CR.add4_rearrange (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.c)) _)
                        (CR.mul (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.d)) _) r3)]
  rw [← CR.right_distrib _ _ r3, ← CR.right_distrib _ _ r3]
  unfold Q3_11.mul
  dsimp
  repeat rw [CR.ofInt_add]
  repeat rw [CR.ofInt_mul]
  have h33 : CR.ofInt 33 = CR.mul (CR.ofInt 3) (CR.ofInt 11) := by
    rw [← CR.ofInt_mul]; rfl
  rw [h33]
  have ha : CR.add (CR.add (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.a))
              (CR.mul (CR.mul (CR.ofInt 3) (CR.ofInt x.b)) (CR.ofInt y.b)))
              (CR.mul (CR.mul (CR.ofInt 11) (CR.ofInt x.c)) (CR.ofInt y.c)))
              (CR.mul (CR.mul (CR.mul (CR.ofInt 3) (CR.ofInt 11)) (CR.ofInt x.d)) (CR.ofInt y.d)) =
            CR.add (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.a))
              (CR.mul (CR.mul (CR.ofInt x.b) (CR.ofInt y.b)) (CR.ofInt 3)))
              (CR.mul (CR.add (CR.mul (CR.ofInt x.c) (CR.ofInt y.c))
                (CR.mul (CR.mul (CR.ofInt x.d) (CR.ofInt y.d)) (CR.ofInt 3))) (CR.ofInt 11)) := by
    rw [CR.right_distrib, CR.add_assoc, CR.mul_shift_r (CR.ofInt 3), CR.mul_shift_r (CR.ofInt 11),
        CR.mul_shift_r (CR.mul (CR.ofInt 3) (CR.ofInt 11)), ← CR.mul_assoc]
  have hb : CR.add (CR.add (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.b))
              (CR.mul (CR.ofInt x.b) (CR.ofInt y.a)))
              (CR.mul (CR.mul (CR.ofInt 11) (CR.ofInt x.c)) (CR.ofInt y.d)))
              (CR.mul (CR.mul (CR.ofInt 11) (CR.ofInt x.d)) (CR.ofInt y.c)) =
            CR.add (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.b))
              (CR.mul (CR.ofInt x.b) (CR.ofInt y.a)))
              (CR.mul (CR.add (CR.mul (CR.ofInt x.c) (CR.ofInt y.d))
                (CR.mul (CR.ofInt x.d) (CR.ofInt y.c))) (CR.ofInt 11)) := by
    rw [CR.right_distrib, CR.add_assoc, CR.mul_shift_r (CR.ofInt 11), CR.mul_shift_r (CR.ofInt 11)]
  have hc : CR.add (CR.add (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.c))
              (CR.mul (CR.ofInt x.c) (CR.ofInt y.a)))
              (CR.mul (CR.mul (CR.ofInt 3) (CR.ofInt x.b)) (CR.ofInt y.d)))
              (CR.mul (CR.mul (CR.ofInt 3) (CR.ofInt x.d)) (CR.ofInt y.b)) =
            CR.add (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.c))
              (CR.mul (CR.mul (CR.ofInt x.b) (CR.ofInt y.d)) (CR.ofInt 3)))
              (CR.add (CR.mul (CR.ofInt x.c) (CR.ofInt y.a))
                (CR.mul (CR.mul (CR.ofInt x.d) (CR.ofInt y.b)) (CR.ofInt 3))) := by
    rw [CR.add_assoc, CR.mul_shift_r (CR.ofInt 3), CR.mul_shift_r (CR.ofInt 3),
        CR.add4_rearrange]
  have hd : CR.add (CR.add (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.d))
              (CR.mul (CR.ofInt x.d) (CR.ofInt y.a)))
              (CR.mul (CR.ofInt x.b) (CR.ofInt y.c)))
              (CR.mul (CR.ofInt x.c) (CR.ofInt y.b)) =
            CR.add (CR.add (CR.mul (CR.ofInt x.a) (CR.ofInt y.d))
              (CR.mul (CR.ofInt x.b) (CR.ofInt y.c)))
              (CR.add (CR.mul (CR.ofInt x.c) (CR.ofInt y.b))
                (CR.mul (CR.ofInt x.d) (CR.ofInt y.a))) := by
    rw [CR.add_assoc, CR.add4_rearrange, CR.add_comm (CR.mul (CR.ofInt x.d) (CR.ofInt y.a))]
  rw [ha, hb, hc, hd]

theorem t02_evalQ_ne_zero_of_normZ_ne_zero {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11)
    (x : Q3_11) (hn : x.normZ ≠ 0) :
    evalQ CR r3 r11 x ≠ CR.zero := by
  intro hx0
  have hnorm := congrArg (evalQ CR r3 r11) (t01_q3_11_galois_norm_eq x)
  rw [evalQ_mul CR r3 r11 hr3 hr11, evalQ_mul CR r3 r11 hr3 hr11,
      evalQ_ofInt, hx0, CR.zero_mul, CR.zero_mul] at hnorm
  exact hn (CR.char0 x.normZ hnorm.symm)

theorem t03_evalQ_ne_of_diff_normZ_ne_zero {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11)
    (x y : Q3_11) (hn : (Q3_11.sub x y).normZ ≠ 0) :
    evalQ CR r3 r11 x ≠ evalQ CR r3 r11 y := by
  intro hxy
  have h0 : evalQ CR r3 r11 (Q3_11.sub x y) = CR.zero := by
    rw [evalQ_sub]; exact CR.sub_eq_zero_of_eq hxy
  exact t02_evalQ_ne_zero_of_normZ_ne_zero CR r3 r11 hr3 hr11 (Q3_11.sub x y) hn h0

def sqDistQ (p q : Q3_11 × Q3_11) : Q3_11 :=
  let dx := Q3_11.sub p.1 q.1
  let dy := Q3_11.sub p.2 q.2
  Q3_11.add (Q3_11.mul dx dx) (Q3_11.mul dy dy)

def collinearDetQ (p1 p2 p3 : Q3_11 × Q3_11) : Q3_11 :=
  Q3_11.sub
    (Q3_11.mul (Q3_11.sub p2.1 p1.1) (Q3_11.sub p3.2 p1.2))
    (Q3_11.mul (Q3_11.sub p2.2 p1.2) (Q3_11.sub p3.1 p1.1))

def concyclicDetQ (p1 p2 p3 p4 : Q3_11 × Q3_11) : Q3_11 :=
  let ax := Q3_11.sub p2.1 p1.1; let ay := Q3_11.sub p2.2 p1.2
  let bx := Q3_11.sub p3.1 p1.1; let by_ := Q3_11.sub p3.2 p1.2
  let cx := Q3_11.sub p4.1 p1.1; let cy := Q3_11.sub p4.2 p1.2
  let a2 := Q3_11.add (Q3_11.mul ax ax) (Q3_11.mul ay ay)
  let b2 := Q3_11.add (Q3_11.mul bx bx) (Q3_11.mul by_ by_)
  let c2 := Q3_11.add (Q3_11.mul cx cx) (Q3_11.mul cy cy)
  let t1 := Q3_11.mul ax (Q3_11.sub (Q3_11.mul by_ c2) (Q3_11.mul b2 cy))
  let t2 := Q3_11.mul ay (Q3_11.sub (Q3_11.mul bx c2) (Q3_11.mul b2 cx))
  let t3 := Q3_11.mul a2 (Q3_11.sub (Q3_11.mul bx cy) (Q3_11.mul by_ cx))
  Q3_11.add (Q3_11.sub t1 t2) t3

def evalPt {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R) (p : Q3_11 × Q3_11) : R × R :=
  (evalQ CR r3 r11 p.1, evalQ CR r3 r11 p.2)

def sqDistR {R : Type u} (CR : CommRingChar0 R) (p q : R × R) : R :=
  let dx := CR.sub p.1 q.1
  let dy := CR.sub p.2 q.2
  CR.add (CR.mul dx dx) (CR.mul dy dy)

def collinearDetR {R : Type u} (CR : CommRingChar0 R) (p1 p2 p3 : R × R) : R :=
  CR.sub
    (CR.mul (CR.sub p2.1 p1.1) (CR.sub p3.2 p1.2))
    (CR.mul (CR.sub p2.2 p1.2) (CR.sub p3.1 p1.1))

def concyclicDetR {R : Type u} (CR : CommRingChar0 R) (p1 p2 p3 p4 : R × R) : R :=
  let ax := CR.sub p2.1 p1.1; let ay := CR.sub p2.2 p1.2
  let bx := CR.sub p3.1 p1.1; let by_ := CR.sub p3.2 p1.2
  let cx := CR.sub p4.1 p1.1; let cy := CR.sub p4.2 p1.2
  let a2 := CR.add (CR.mul ax ax) (CR.mul ay ay)
  let b2 := CR.add (CR.mul bx bx) (CR.mul by_ by_)
  let c2 := CR.add (CR.mul cx cx) (CR.mul cy cy)
  let t1 := CR.mul ax (CR.sub (CR.mul by_ c2) (CR.mul b2 cy))
  let t2 := CR.mul ay (CR.sub (CR.mul bx c2) (CR.mul b2 cx))
  let t3 := CR.mul a2 (CR.sub (CR.mul bx cy) (CR.mul by_ cx))
  CR.add (CR.sub t1 t2) t3

theorem evalQ_sqDistQ {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11)
    (p q : Q3_11 × Q3_11) :
    evalQ CR r3 r11 (sqDistQ p q) = sqDistR CR (evalPt CR r3 r11 p) (evalPt CR r3 r11 q) := by
  simp only [sqDistQ, sqDistR, evalPt, evalQ_add, evalQ_sub, evalQ_mul CR r3 r11 hr3 hr11]

theorem evalQ_collinearDetQ {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11)
    (p1 p2 p3 : Q3_11 × Q3_11) :
    evalQ CR r3 r11 (collinearDetQ p1 p2 p3) =
    collinearDetR CR (evalPt CR r3 r11 p1) (evalPt CR r3 r11 p2) (evalPt CR r3 r11 p3) := by
  simp only [collinearDetQ, collinearDetR, evalPt, evalQ_sub, evalQ_mul CR r3 r11 hr3 hr11]

theorem evalQ_concyclicDetQ {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11)
    (p1 p2 p3 p4 : Q3_11 × Q3_11) :
    evalQ CR r3 r11 (concyclicDetQ p1 p2 p3 p4) =
    concyclicDetR CR (evalPt CR r3 r11 p1) (evalPt CR r3 r11 p2)
                     (evalPt CR r3 r11 p3) (evalPt CR r3 r11 p4) := by
  simp only [concyclicDetQ, concyclicDetR, evalPt, evalQ_add, evalQ_sub, evalQ_mul CR r3 r11 hr3 hr11]

/-- Explicit 7-point algebraic witness X7 in Z[sqrt(3), sqrt(11)]^2. -/
def witnessPt7 : Fin 7 → Q3_11 × Q3_11
  | ⟨0, _⟩ => ({ a := 0, b := 0, c := 0, d := 0 },   { a := 0, b := 0, c := 0, d := 0 })
  | ⟨1, _⟩ => ({ a := 12, b := 0, c := 0, d := 0 },  { a := 0, b := 0, c := 0, d := 0 })
  | ⟨2, _⟩ => ({ a := 6, b := 0, c := 0, d := 0 },   { a := 0, b := 2, c := 0, d := 0 })
  | ⟨3, _⟩ => ({ a := 3, b := 0, c := 0, d := -1 },  { a := 0, b := 1, c := 3, d := 0 })
  | ⟨4, _⟩ => ({ a := 9, b := 0, c := 0, d := -1 },  { a := 0, b := 1, c := -3, d := 0 })
  | ⟨5, _⟩ => ({ a := 6, b := 0, c := 0, d := -2 },  { a := 0, b := -4, c := 0, d := 0 })
  | ⟨6, _⟩ => ({ a := 6, b := 0, c := 0, d := 0 },   { a := 0, b := 12, c := -6, d := 0 })

/-- Explicit 4 pinned squared distances for each vertex i in Fin 7 (all in Z[sqrt(33)]). -/
def pinnedDists7 : Fin 7 → Q3_11 × Q3_11 × Q3_11 × Q3_11
  | ⟨0, _⟩ => ({ a := 48, b := 0, c := 0, d := 0 }, { a := 144, b := 0, c := 0, d := 0 }, { a := 216, b := 0, c := 0, d := -24 }, { a := 864, b := 0, c := 0, d := -144 })
  | ⟨1, _⟩ => ({ a := 48, b := 0, c := 0, d := 0 }, { a := 144, b := 0, c := 0, d := 0 }, { a := 216, b := 0, c := 0, d := 24 }, { a := 864, b := 0, c := 0, d := -144 })
  | ⟨2, _⟩ => ({ a := 48, b := 0, c := 0, d := 0 }, { a := 144, b := 0, c := 0, d := 0 }, { a := 240, b := 0, c := 0, d := 0 }, { a := 696, b := 0, c := 0, d := -120 })
  | ⟨3, _⟩ => ({ a := 144, b := 0, c := 0, d := 0 }, { a := 216, b := 0, c := 0, d := 24 }, { a := 432, b := 0, c := 0, d := 0 }, { a := 1296, b := 0, c := 0, d := -192 })
  | ⟨4, _⟩ => ({ a := 144, b := 0, c := 0, d := 0 }, { a := 216, b := 0, c := 0, d := -24 }, { a := 432, b := 0, c := 0, d := 0 }, { a := 504, b := 0, c := 0, d := -72 })
  | ⟨5, _⟩ => ({ a := 216, b := 0, c := 0, d := -24 }, { a := 216, b := 0, c := 0, d := 24 }, { a := 240, b := 0, c := 0, d := 0 }, { a := 1296, b := 0, c := 0, d := -192 })
  | ⟨6, _⟩ => ({ a := 504, b := 0, c := 0, d := -72 }, { a := 696, b := 0, c := 0, d := -120 }, { a := 864, b := 0, c := 0, d := -144 }, { a := 1296, b := 0, c := 0, d := -192 })

private theorem witness7_distinct_normZ : ∀ i j : Fin 7, i ≠ j →
    (Q3_11.sub (witnessPt7 i).1 (witnessPt7 j).1).normZ ≠ 0 ∨
    (Q3_11.sub (witnessPt7 i).2 (witnessPt7 j).2).normZ ≠ 0 := by
  decide

private theorem witness7_collinear_normZ : ∀ i j k : Fin 7, i < j → j < k →
    (collinearDetQ (witnessPt7 i) (witnessPt7 j) (witnessPt7 k)).normZ ≠ 0 := by
  decide

private theorem witness7_concyclic_normZ : ∀ i j k l : Fin 7, i < j → j < k → k < l →
    (concyclicDetQ (witnessPt7 i) (witnessPt7 j) (witnessPt7 k) (witnessPt7 l)).normZ ≠ 0 := by
  decide

private theorem witness7_A2_normZ : ∀ i a b c : Fin 7,
    a ≠ i → b ≠ i → c ≠ i → a ≠ b → a ≠ c → b ≠ c →
    (Q3_11.sub (sqDistQ (witnessPt7 i) (witnessPt7 a)) (sqDistQ (witnessPt7 i) (witnessPt7 b))).normZ ≠ 0 ∨
    (Q3_11.sub (sqDistQ (witnessPt7 i) (witnessPt7 a)) (sqDistQ (witnessPt7 i) (witnessPt7 c))).normZ ≠ 0 := by
  decide

private theorem witness7_M4_cover : ∀ i j : Fin 7, j ≠ i →
    sqDistQ (witnessPt7 i) (witnessPt7 j) = (pinnedDists7 i).1 ∨
    sqDistQ (witnessPt7 i) (witnessPt7 j) = (pinnedDists7 i).2.1 ∨
    sqDistQ (witnessPt7 i) (witnessPt7 j) = (pinnedDists7 i).2.2.1 ∨
    sqDistQ (witnessPt7 i) (witnessPt7 j) = (pinnedDists7 i).2.2.2 := by
  decide

private theorem witness7_M4_dists_distinct_normZ : ∀ i : Fin 7,
    (Q3_11.sub (pinnedDists7 i).1 (pinnedDists7 i).2.1).normZ ≠ 0 ∧
    (Q3_11.sub (pinnedDists7 i).1 (pinnedDists7 i).2.2.1).normZ ≠ 0 ∧
    (Q3_11.sub (pinnedDists7 i).1 (pinnedDists7 i).2.2.2).normZ ≠ 0 ∧
    (Q3_11.sub (pinnedDists7 i).2.1 (pinnedDists7 i).2.2.1).normZ ≠ 0 ∧
    (Q3_11.sub (pinnedDists7 i).2.1 (pinnedDists7 i).2.2.2).normZ ≠ 0 ∧
    (Q3_11.sub (pinnedDists7 i).2.2.1 (pinnedDists7 i).2.2.2).normZ ≠ 0 := by
  decide

private theorem witness7_M4_attained : ∀ i : Fin 7,
    (∃ j : Fin 7, j ≠ i ∧ sqDistQ (witnessPt7 i) (witnessPt7 j) = (pinnedDists7 i).1) ∧
    (∃ j : Fin 7, j ≠ i ∧ sqDistQ (witnessPt7 i) (witnessPt7 j) = (pinnedDists7 i).2.1) ∧
    (∃ j : Fin 7, j ≠ i ∧ sqDistQ (witnessPt7 i) (witnessPt7 j) = (pinnedDists7 i).2.2.1) ∧
    (∃ j : Fin 7, j ≠ i ∧ sqDistQ (witnessPt7 i) (witnessPt7 j) = (pinnedDists7 i).2.2.2) := by
  decide

/-- Theorem 4: All 7 embedded points are pairwise distinct in R^2. -/
theorem t04_witness655N7_eval_distinct {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11) :
    ∀ i j : Fin 7, i ≠ j → evalPt CR r3 r11 (witnessPt7 i) ≠ evalPt CR r3 r11 (witnessPt7 j) := by
  intro i j hij heq
  rcases witness7_distinct_normZ i j hij with hx | hy
  · exact t03_evalQ_ne_of_diff_normZ_ne_zero CR r3 r11 hr3 hr11 _ _ hx (congrArg Prod.fst heq)
  · exact t03_evalQ_ne_of_diff_normZ_ne_zero CR r3 r11 hr3 hr11 _ _ hy (congrArg Prod.snd heq)

/-- Theorem 5: All 35 triples are strictly non-collinear in R^2 (N3: det != 0 in R). -/
theorem t05_witness655N7_eval_no_three_collinear {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11) :
    ∀ i j k : Fin 7, i < j → j < k →
      collinearDetR CR (evalPt CR r3 r11 (witnessPt7 i))
                       (evalPt CR r3 r11 (witnessPt7 j))
                       (evalPt CR r3 r11 (witnessPt7 k)) ≠ CR.zero := by
  intro i j k hij hjk
  rw [← evalQ_collinearDetQ CR r3 r11 hr3 hr11]
  exact t02_evalQ_ne_zero_of_normZ_ne_zero CR r3 r11 hr3 hr11 _ (witness7_collinear_normZ i j k hij hjk)

/-- Theorem 6: All 35 quadruples are strictly non-concyclic in R^2 (N4: det != 0 in R). -/
theorem t06_witness655N7_eval_no_four_concyclic {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11) :
    ∀ i j k l : Fin 7, i < j → j < k → k < l →
      concyclicDetR CR (evalPt CR r3 r11 (witnessPt7 i))
                       (evalPt CR r3 r11 (witnessPt7 j))
                       (evalPt CR r3 r11 (witnessPt7 k))
                       (evalPt CR r3 r11 (witnessPt7 l)) ≠ CR.zero := by
  intro i j k l hij hjk hkl
  rw [← evalQ_concyclicDetQ CR r3 r11 hr3 hr11]
  exact t02_evalQ_ne_zero_of_normZ_ne_zero CR r3 r11 hr3 hr11 _ (witness7_concyclic_normZ i j k l hij hjk hkl)

/-- Theorem 7: Condition A2 holds genuinely in R^2 (no 3 points equidistant from any witness point). -/
theorem t07_witness655N7_eval_A2 {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11) :
    ∀ i a b c : Fin 7, a ≠ i → b ≠ i → c ≠ i → a ≠ b → a ≠ c → b ≠ c →
      ¬ (sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 a)) =
         sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 b)) ∧
         sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 a)) =
         sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 c))) := by
  intro i a b c hai hbi hci hab hac hbc ⟨heq1, heq2⟩
  rw [← evalQ_sqDistQ CR r3 r11 hr3 hr11, ← evalQ_sqDistQ CR r3 r11 hr3 hr11] at heq1
  rw [← evalQ_sqDistQ CR r3 r11 hr3 hr11, ← evalQ_sqDistQ CR r3 r11 hr3 hr11] at heq2
  rcases witness7_A2_normZ i a b c hai hbi hci hab hac hbc with h1 | h2
  · exact t03_evalQ_ne_of_diff_normZ_ne_zero CR r3 r11 hr3 hr11 _ _ h1 heq1
  · exact t03_evalQ_ne_of_diff_normZ_ne_zero CR r3 r11 hr3 hr11 _ _ h2 heq2

/-- Theorem 8: Every vertex has at most 4 distinct pinned distances in R^2 (M(X7) <= 4),
    with all 4 pinned distance values certified pairwise distinct and attained in R. -/
theorem t08_witness655N7_eval_M_eq_4_per_vertex {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11) :
    ∀ i : Fin 7, ∃ d1 d2 d3 d4 : R,
      d1 ≠ d2 ∧ d1 ≠ d3 ∧ d1 ≠ d4 ∧ d2 ≠ d3 ∧ d2 ≠ d4 ∧ d3 ≠ d4 ∧
      (∃ j : Fin 7, j ≠ i ∧ sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d1) ∧
      (∃ j : Fin 7, j ≠ i ∧ sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d2) ∧
      (∃ j : Fin 7, j ≠ i ∧ sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d3) ∧
      (∃ j : Fin 7, j ≠ i ∧ sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d4) ∧
      (∀ j : Fin 7, j ≠ i →
        sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d1 ∨
        sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d2 ∨
        sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d3 ∨
        sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d4) := by
  intro i
  have hd := witness7_M4_dists_distinct_normZ i
  have ha := witness7_M4_attained i
  refine ⟨evalQ CR r3 r11 (pinnedDists7 i).1,
          evalQ CR r3 r11 (pinnedDists7 i).2.1,
          evalQ CR r3 r11 (pinnedDists7 i).2.2.1,
          evalQ CR r3 r11 (pinnedDists7 i).2.2.2,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact t03_evalQ_ne_of_diff_normZ_ne_zero CR r3 r11 hr3 hr11 _ _ hd.1
  · exact t03_evalQ_ne_of_diff_normZ_ne_zero CR r3 r11 hr3 hr11 _ _ hd.2.1
  · exact t03_evalQ_ne_of_diff_normZ_ne_zero CR r3 r11 hr3 hr11 _ _ hd.2.2.1
  · exact t03_evalQ_ne_of_diff_normZ_ne_zero CR r3 r11 hr3 hr11 _ _ hd.2.2.2.1
  · exact t03_evalQ_ne_of_diff_normZ_ne_zero CR r3 r11 hr3 hr11 _ _ hd.2.2.2.2.1
  · exact t03_evalQ_ne_of_diff_normZ_ne_zero CR r3 r11 hr3 hr11 _ _ hd.2.2.2.2.2
  · rcases ha.1 with ⟨j, hji, hsq⟩
    exact ⟨j, hji, by rw [← evalQ_sqDistQ CR r3 r11 hr3 hr11, hsq]⟩
  · rcases ha.2.1 with ⟨j, hji, hsq⟩
    exact ⟨j, hji, by rw [← evalQ_sqDistQ CR r3 r11 hr3 hr11, hsq]⟩
  · rcases ha.2.2.1 with ⟨j, hji, hsq⟩
    exact ⟨j, hji, by rw [← evalQ_sqDistQ CR r3 r11 hr3 hr11, hsq]⟩
  · rcases ha.2.2.2 with ⟨j, hji, hsq⟩
    exact ⟨j, hji, by rw [← evalQ_sqDistQ CR r3 r11 hr3 hr11, hsq]⟩
  · intro j hji
    rw [← evalQ_sqDistQ CR r3 r11 hr3 hr11]
    rcases witness7_M4_cover i j hji with h1 | h2 | h3 | h4
    · exact Or.inl (congrArg (evalQ CR r3 r11) h1)
    · exact Or.inr (Or.inl (congrArg (evalQ CR r3 r11) h2))
    · exact Or.inr (Or.inr (Or.inl (congrArg (evalQ CR r3 r11) h3)))
    · exact Or.inr (Or.inr (Or.inr (congrArg (evalQ CR r3 r11) h4)))

/-- Theorem 9: Master Upper Bound Verdict in Universal R^2:
    X7 certifies M_{N4 cap A2}(7) <= M_{G cap A2}(7) <= 4 in ANY characteristic-0
    commutative ring R containing sqrt(3) and sqrt(11) (in particular R = Real). -/
theorem t09_erdos655_n7_upper_bound_M_le_4_universal {R : Type u} (CR : CommRingChar0 R) (r3 r11 : R)
    (hr3 : CR.mul r3 r3 = CR.ofInt 3) (hr11 : CR.mul r11 r11 = CR.ofInt 11) :
    (∀ i j : Fin 7, i ≠ j → evalPt CR r3 r11 (witnessPt7 i) ≠ evalPt CR r3 r11 (witnessPt7 j)) ∧
    (∀ i j k : Fin 7, i < j → j < k →
      collinearDetR CR (evalPt CR r3 r11 (witnessPt7 i))
                       (evalPt CR r3 r11 (witnessPt7 j))
                       (evalPt CR r3 r11 (witnessPt7 k)) ≠ CR.zero) ∧
    (∀ i j k l : Fin 7, i < j → j < k → k < l →
      concyclicDetR CR (evalPt CR r3 r11 (witnessPt7 i))
                       (evalPt CR r3 r11 (witnessPt7 j))
                       (evalPt CR r3 r11 (witnessPt7 k))
                       (evalPt CR r3 r11 (witnessPt7 l)) ≠ CR.zero) ∧
    (∀ i a b c : Fin 7, a ≠ i → b ≠ i → c ≠ i → a ≠ b → a ≠ c → b ≠ c →
      ¬ (sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 a)) =
         sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 b)) ∧
         sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 a)) =
         sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 c)))) ∧
    (∀ i : Fin 7, ∃ d1 d2 d3 d4 : R,
      d1 ≠ d2 ∧ d1 ≠ d3 ∧ d1 ≠ d4 ∧ d2 ≠ d3 ∧ d2 ≠ d4 ∧ d3 ≠ d4 ∧
      (∀ j : Fin 7, j ≠ i →
        sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d1 ∨
        sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d2 ∨
        sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d3 ∨
        sqDistR CR (evalPt CR r3 r11 (witnessPt7 i)) (evalPt CR r3 r11 (witnessPt7 j)) = d4)) := by
  refine ⟨t04_witness655N7_eval_distinct CR r3 r11 hr3 hr11,
          t05_witness655N7_eval_no_three_collinear CR r3 r11 hr3 hr11,
          t06_witness655N7_eval_no_four_concyclic CR r3 r11 hr3 hr11,
          t07_witness655N7_eval_A2 CR r3 r11 hr3 hr11, ?_⟩
  intro i
  rcases t08_witness655N7_eval_M_eq_4_per_vertex CR r3 r11 hr3 hr11 i with
    ⟨d1, d2, d3, d4, h12, h13, h14, h23, h24, h34, _, _, _, _, hcov⟩
  exact ⟨d1, d2, d3, d4, h12, h13, h14, h23, h24, h34, hcov⟩

end Erdos655N7ExactUpperAndEqualitySoundness

#print axioms Erdos655N7ExactUpperAndEqualitySoundness.t01_q3_11_galois_norm_eq
#print axioms Erdos655N7ExactUpperAndEqualitySoundness.t02_evalQ_ne_zero_of_normZ_ne_zero
#print axioms Erdos655N7ExactUpperAndEqualitySoundness.t03_evalQ_ne_of_diff_normZ_ne_zero
#print axioms Erdos655N7ExactUpperAndEqualitySoundness.t04_witness655N7_eval_distinct
#print axioms Erdos655N7ExactUpperAndEqualitySoundness.t05_witness655N7_eval_no_three_collinear
#print axioms Erdos655N7ExactUpperAndEqualitySoundness.t06_witness655N7_eval_no_four_concyclic
#print axioms Erdos655N7ExactUpperAndEqualitySoundness.t07_witness655N7_eval_A2
#print axioms Erdos655N7ExactUpperAndEqualitySoundness.t08_witness655N7_eval_M_eq_4_per_vertex
#print axioms Erdos655N7ExactUpperAndEqualitySoundness.t09_erdos655_n7_upper_bound_M_le_4_universal
