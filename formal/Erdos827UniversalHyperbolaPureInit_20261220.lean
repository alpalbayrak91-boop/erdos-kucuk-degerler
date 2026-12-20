/-!
# Pure-Init Zero-Axiom Cassini-Fibonacci Hyperbola Orbit & Universal Integrality of 2*R^2(S_m)

Companion Pure-Init Lean 4.36.0 / 4.37.x module (zero external imports, zero `sorry`,
zero `decide`, zero `native_decide`, zero `Classical.choice` and zero `Quot.sound` (at most `[propext]`) under `#print axioms`) for Erdos Problem 827
(`YAYIN-EL-PR-EKD-FLEX-OM-DERIN-3B8A606E-R3`).
-/

namespace Erdos827UniversalHyperbolaPureInit

/-- Standard natural-number Fibonacci sequence `fib 0 = 0`, `fib 1 = 1`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Cassini-Fibonacci lattice orbit `cassiniPt 0 = (1, 0)`, `cassiniPt (m + 1) = (x + y, x + 2*y)`. -/
def cassiniPt : Nat → Nat × Nat
  | 0 => (1, 0)
  | m + 1 => ((cassiniPt m).1 + (cassiniPt m).2, (cassiniPt m).1 + 2 * (cassiniPt m).2)

private theorem two_mul_eq (n : Nat) : 2 * n = n + n := by
  have h1 : 2 * n = (1 + 1) * n := rfl
  rw [h1, Nat.add_mul, Nat.one_mul]

private theorem three_mul_eq (n : Nat) : 3 * n = n + n + n := by
  have h1 : 3 * n = (2 + 1) * n := rfl
  rw [h1, Nat.add_mul, two_mul_eq, Nat.one_mul]

private theorem add_swap_right (a b c : Nat) : a + b + c = a + c + b := by
  rw [Nat.add_assoc a b c, Nat.add_comm b c, ← Nat.add_assoc a c b]

private theorem add_assoc_swap4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [← Nat.add_assoc (a + b) c d, Nat.add_assoc a b c, Nat.add_comm b c,
      ← Nat.add_assoc a c b, Nat.add_assoc (a + c) b d]

private theorem hyperbola_step_poly (x y : Nat) :
    ((x + y) * (x + y) + (x + y) * (x + 2 * y)) + y * y =
      (x + 2 * y) * (x + 2 * y) + (x * x + x * y) := by
  rw [two_mul_eq y, ← Nat.add_assoc x y y]
  have h_xy2 : (x + y) * (x + y) = (x * x + x * y) + (x * y + y * y) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm y x]
  have h_xy_xyy : (x + y) * (x + y + y) = (x + y) * (x + y) + (x * y + y * y) := by
    rw [Nat.mul_add (x + y) (x + y) y, Nat.add_mul x y y]
  have h_xyy2 : (x + y + y) * (x + y + y) =
      ((x + y) * (x + y) + (x * y + y * y)) + ((x * y + y * y) + y * y) := by
    rw [Nat.add_mul (x + y) y (x + y + y), h_xy_xyy,
        Nat.mul_add y (x + y) y, Nat.mul_add y x y, Nat.mul_comm y x]
  rw [h_xy_xyy, h_xyy2, h_xy2]
  let A := x * x + x * y
  let B := x * y + y * y
  let C := y * y
  change ((A + B) + ((A + B) + B)) + C = (((A + B) + B) + (B + C)) + A
  rw [Nat.add_comm (A + B) ((A + B) + B),
      Nat.add_assoc ((A + B) + B) (A + B) C,
      Nat.add_assoc A B C,
      Nat.add_comm A (B + C),
      ← Nat.add_assoc ((A + B) + B) (B + C) A]

/-- **Theorem 1**: Every point `(x_m, y_m) = cassiniPt m` satisfies `x^2 + x*y = y^2 + 1`. -/
theorem cassiniPt_on_hyperbola_nat (m : Nat) :
    (cassiniPt m).1 * (cassiniPt m).1 + (cassiniPt m).1 * (cassiniPt m).2 =
      (cassiniPt m).2 * (cassiniPt m).2 + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    apply Nat.add_right_cancel (m := (cassiniPt m).2 * (cassiniPt m).2)
    have hpoly := hyperbola_step_poly (cassiniPt m).1 (cassiniPt m).2
    change (((cassiniPt m).1 + (cassiniPt m).2) * ((cassiniPt m).1 + (cassiniPt m).2) +
        ((cassiniPt m).1 + (cassiniPt m).2) * ((cassiniPt m).1 + 2 * (cassiniPt m).2)) +
        (cassiniPt m).2 * (cassiniPt m).2 =
      (((cassiniPt m).1 + 2 * (cassiniPt m).2) * ((cassiniPt m).1 + 2 * (cassiniPt m).2) + 1) +
        (cassiniPt m).2 * (cassiniPt m).2
    rw [hpoly, ih]
    rw [← Nat.add_assoc
        (((cassiniPt m).1 + 2 * (cassiniPt m).2) * ((cassiniPt m).1 + 2 * (cassiniPt m).2))
        ((cassiniPt m).2 * (cassiniPt m).2)
        1]
    exact add_swap_right
      (((cassiniPt m).1 + 2 * (cassiniPt m).2) * ((cassiniPt m).1 + 2 * (cassiniPt m).2))
      ((cassiniPt m).2 * (cassiniPt m).2)
      1

/-- **Theorem 2**: Exact Fibonacci coordinates `cassiniPt (m + 1) = (fib (2*m + 1), fib (2*m + 2))`. -/
theorem cassiniPt_succ_eq_fib (m : Nat) :
    cassiniPt (m + 1) = (fib (2 * m + 1), fib (2 * m + 2)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : cassiniPt (m + 2) =
        ((cassiniPt (m + 1)).1 + (cassiniPt (m + 1)).2,
         (cassiniPt (m + 1)).1 + 2 * (cassiniPt (m + 1)).2) := rfl
    rw [hstep, ih]
    have h2m : 2 * (m + 1) = 2 * m + 2 := Nat.mul_add 2 m 1
    have hf1 : fib (2 * (m + 1) + 1) = fib (2 * m + 1) + fib (2 * m + 2) := by
      rw [h2m]
      have hidx : (2 * m + 2) + 1 = (2 * m + 1) + 2 := rfl
      rw [hidx]
      change fib ((2 * m + 1) + 1) + fib (2 * m + 1) = fib (2 * m + 1) + fib (2 * m + 2)
      exact Nat.add_comm (fib (2 * m + 2)) (fib (2 * m + 1))
    have hf2 : fib (2 * (m + 1) + 2) = fib (2 * m + 1) + 2 * fib (2 * m + 2) := by
      rw [h2m]
      change fib ((2 * m + 2) + 1) + fib (2 * m + 2) = fib (2 * m + 1) + 2 * fib (2 * m + 2)
      have hidx : (2 * m + 2) + 1 = (2 * m + 1) + 2 := rfl
      rw [hidx]
      change (fib (2 * m + 2) + fib (2 * m + 1)) + fib (2 * m + 2) =
        fib (2 * m + 1) + 2 * fib (2 * m + 2)
      rw [two_mul_eq (fib (2 * m + 2)), Nat.add_comm (fib (2 * m + 2)) (fib (2 * m + 1)),
          Nat.add_assoc]
    rw [hf1, hf2]

/-- **Theorem 3**: Subtractive-free Cayley-Hamilton law `Q_{m+2} + Q_m = 3 * Q_{m+1}`. -/
theorem cassiniPt_cayley_hamilton_nat (m : Nat) :
    (cassiniPt (m + 2)).1 + (cassiniPt m).1 = 3 * (cassiniPt (m + 1)).1 ∧
    (cassiniPt (m + 2)).2 + (cassiniPt m).2 = 3 * (cassiniPt (m + 1)).2 := by
  let x := (cassiniPt m).1
  let y := (cassiniPt m).2
  constructor
  · change ((x + y) + (x + 2 * y)) + x = 3 * (x + y)
    rw [two_mul_eq y, three_mul_eq (x + y), ← Nat.add_assoc x y y]
    rw [← Nat.add_assoc (x + y) (x + y) y,
        Nat.add_assoc ((x + y) + (x + y)) y x,
        Nat.add_comm y x]
  · change ((x + y) + 2 * (x + 2 * y)) + y = 3 * (x + 2 * y)
    rw [three_mul_eq (x + 2 * y), two_mul_eq (x + 2 * y), two_mul_eq y]
    let Y2 := y + y
    change ((x + y) + ((x + Y2) + (x + Y2))) + y = ((x + Y2) + (x + Y2)) + (x + Y2)
    rw [Nat.add_comm (x + y) ((x + Y2) + (x + Y2)),
        Nat.add_assoc ((x + Y2) + (x + Y2)) (x + y) y,
        Nat.add_assoc x y y]

/-- **Theorem 4**: Consecutive determinant law `x_m * y_{m+1} = x_{m+1} * y_m + 1`. -/
theorem cassiniPt_consec_cross_det (m : Nat) :
    (cassiniPt m).1 * (cassiniPt (m + 1)).2 = (cassiniPt (m + 1)).1 * (cassiniPt m).2 + 1 := by
  have hhyp := cassiniPt_on_hyperbola_nat m
  let x := (cassiniPt m).1
  let y := (cassiniPt m).2
  change x * (x + 2 * y) = (x + y) * y + 1
  rw [two_mul_eq y, Nat.mul_add x x (y + y), Nat.mul_add x y y,
      ← Nat.add_assoc (x * x) (x * y) (x * y), Nat.add_mul x y y]
  change (x * x + x * y) + x * y = (x * y + y * y) + 1
  rw [hhyp, add_swap_right (y * y) 1 (x * y), Nat.add_comm (y * y) (x * y)]

/-- **Theorem 5**: Subtractive-free step-4 Fibonacci recurrence `fib (k + 4) + fib k = 3 * fib (k + 2)`. -/
theorem fib_add_four_nat (k : Nat) :
    fib (k + 4) + fib k = 3 * fib (k + 2) := by
  have h4 : fib (k + 4) = fib (k + 3) + fib (k + 2) := rfl
  have h3 : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
  have h2 : fib (k + 2) = fib (k + 1) + fib k := rfl
  rw [h4, h3, three_mul_eq (fib (k + 2))]
  rw [Nat.add_assoc (fib (k + 2)) (fib (k + 1)) (fib (k + 2)),
      Nat.add_comm (fib (k + 1)) (fib (k + 2)),
      ← Nat.add_assoc (fib (k + 2)) (fib (k + 2)) (fib (k + 1)),
      Nat.add_assoc (fib (k + 2) + fib (k + 2)) (fib (k + 1)) (fib k),
      ← h2]

/-- **Theorem 6**: Period-3 Fibonacci parity cycle (`fib (3*k)` is even, `fib (3*k+1)` & `fib (3*k+2)` odd). -/
theorem fib_mod3_parity_cycle (k : Nat) :
    (∃ a : Nat, fib (3 * k) = 2 * a) ∧
    (∃ b : Nat, fib (3 * k + 1) = 2 * b + 1) ∧
    (∃ c : Nat, fib (3 * k + 2) = 2 * c + 1) := by
  induction k with
  | zero => exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  | succ k ih =>
    rcases ih with ⟨⟨_, _⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    have h3k : 3 * (k + 1) = 3 * k + 3 := Nat.mul_add 3 k 1
    have hev : fib (3 * (k + 1)) = 2 * (c + b + 1) := by
      rw [h3k]
      change fib (3 * k + 2) + fib (3 * k + 1) = 2 * (c + b + 1)
      rw [hc, hb, two_mul_eq (c + b + 1), two_mul_eq c, two_mul_eq b]
      rw [add_assoc_swap4 (c + c) 1 (b + b) 1,
          add_assoc_swap4 c c b b,
          add_assoc_swap4 (c + b) (c + b) 1 1]
    have hod1 : fib (3 * (k + 1) + 1) = 2 * ((c + b + 1) + c) + 1 := by
      have hstep : fib (3 * (k + 1) + 1) = fib (3 * (k + 1)) + fib (3 * k + 2) := by
        rw [h3k]; rfl
      rw [hstep, hev, hc, Nat.mul_add 2 (c + b + 1) c, ← Nat.add_assoc]
    have hod2 : fib (3 * (k + 1) + 2) = 2 * (((c + b + 1) + c) + (c + b + 1)) + 1 := by
      have hstep : fib (3 * (k + 1) + 2) = fib (3 * (k + 1) + 1) + fib (3 * (k + 1)) := by
        rw [h3k]; rfl
      rw [hstep, hod1, hev, Nat.mul_add 2 ((c + b + 1) + c) (c + b + 1),
          add_swap_right (2 * ((c + b + 1) + c)) 1 (2 * (c + b + 1))]
    exact ⟨⟨c + b + 1, hev⟩, ⟨(c + b + 1) + c, hod1⟩, ⟨((c + b + 1) + c) + (c + b + 1), hod2⟩⟩

/-- Constructive residue-3 trichotomy on `Nat` (zero axioms). -/
theorem nat_mod3_trichotomy (m : Nat) :
    (∃ k : Nat, m = 3 * k) ∨ (∃ k : Nat, m = 3 * k + 1) ∨ (∃ k : Nat, m = 3 * k + 2) := by
  induction m with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ m ih =>
    rcases ih with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr (Or.inl ⟨k, congrArg (· + 1) hk⟩)
    · exact Or.inr (Or.inr ⟨k, congrArg (· + 1) hk⟩)
    · refine Or.inl ⟨k + 1, ?_⟩
      rw [hk, Nat.mul_add 3 k 1]

/-- **Theorem 7 (Universal Integrality of `a(m) = 2 * R^2(S_m)`)**:
    For every `m : Nat`, the triple `(4*m + 1, 4*m + 3, 4*m + 5)` covers all three residue
    classes modulo `3`, so `5 * F_{4m+1} * F_{4m+3} * F_{4m+5}` is universally even! -/
theorem two_r2_numerator_always_even (m : Nat) :
    ∃ a : Nat, 5 * fib (4 * m + 1) * fib (4 * m + 3) * fib (4 * m + 5) = 2 * a := by
  rcases nat_mod3_trichotomy m with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hidx : 4 * (3 * k) + 3 = 3 * (4 * k + 1) := by
      rw [← Nat.mul_assoc 4 3 k, Nat.mul_comm 4 3, Nat.mul_assoc 3 4 k, Nat.mul_add 3 (4 * k) 1]
    rcases (fib_mod3_parity_cycle (4 * k + 1)).1 with ⟨q, hq⟩
    refine ⟨5 * fib (4 * (3 * k) + 1) * q * fib (4 * (3 * k) + 5), ?_⟩
    rw [hidx, hq]
    calc
      5 * fib (4 * (3 * k) + 1) * (2 * q) * fib (4 * (3 * k) + 5)
        = (5 * fib (4 * (3 * k) + 1) * (2 * q)) * fib (4 * (3 * k) + 5) := rfl
      _ = (2 * (5 * fib (4 * (3 * k) + 1) * q)) * fib (4 * (3 * k) + 5) := by
        rw [← Nat.mul_assoc (5 * fib (4 * (3 * k) + 1)) 2 q,
            Nat.mul_comm (5 * fib (4 * (3 * k) + 1)) 2,
            Nat.mul_assoc 2 (5 * fib (4 * (3 * k) + 1)) q]
      _ = 2 * (5 * fib (4 * (3 * k) + 1) * q * fib (4 * (3 * k) + 5)) := by
        rw [Nat.mul_assoc 2 (5 * fib (4 * (3 * k) + 1) * q) (fib (4 * (3 * k) + 5))]
  · have hidx : 4 * (3 * k + 1) + 5 = 3 * (4 * k + 3) := by
      rw [Nat.mul_add 4 (3 * k) 1, ← Nat.mul_assoc 4 3 k, Nat.mul_comm 4 3,
          Nat.mul_assoc 3 4 k, Nat.add_assoc (3 * (4 * k)) 4 5, Nat.mul_add 3 (4 * k) 3]
    rcases (fib_mod3_parity_cycle (4 * k + 3)).1 with ⟨q, hq⟩
    refine ⟨5 * fib (4 * (3 * k + 1) + 1) * fib (4 * (3 * k + 1) + 3) * q, ?_⟩
    rw [hidx, hq]
    rw [← Nat.mul_assoc (5 * fib (4 * (3 * k + 1) + 1) * fib (4 * (3 * k + 1) + 3)) 2 q,
        Nat.mul_comm (5 * fib (4 * (3 * k + 1) + 1) * fib (4 * (3 * k + 1) + 3)) 2,
        Nat.mul_assoc 2 (5 * fib (4 * (3 * k + 1) + 1) * fib (4 * (3 * k + 1) + 3)) q]
  · have hidx : 4 * (3 * k + 2) + 1 = 3 * (4 * k + 3) := by
      rw [Nat.mul_add 4 (3 * k) 2, ← Nat.mul_assoc 4 3 k, Nat.mul_comm 4 3,
          Nat.mul_assoc 3 4 k, Nat.add_assoc (3 * (4 * k)) 8 1, Nat.mul_add 3 (4 * k) 3]
    rcases (fib_mod3_parity_cycle (4 * k + 3)).1 with ⟨q, hq⟩
    refine ⟨5 * q * fib (4 * (3 * k + 2) + 3) * fib (4 * (3 * k + 2) + 5), ?_⟩
    rw [hidx, hq]
    calc
      5 * (2 * q) * fib (4 * (3 * k + 2) + 3) * fib (4 * (3 * k + 2) + 5)
        = ((2 * (5 * q)) * fib (4 * (3 * k + 2) + 3)) * fib (4 * (3 * k + 2) + 5) := by
        rw [← Nat.mul_assoc 5 2 q, Nat.mul_comm 5 2, Nat.mul_assoc 2 5 q]
      _ = 2 * (5 * q * fib (4 * (3 * k + 2) + 3) * fib (4 * (3 * k + 2) + 5)) := by
        rw [Nat.mul_assoc 2 (5 * q) (fib (4 * (3 * k + 2) + 3)),
            Nat.mul_assoc 2 (5 * q * fib (4 * (3 * k + 2) + 3)) (fib (4 * (3 * k + 2) + 5))]

/-- Doubled candidate OEIS numerator `4 * R^2(S_m) = 2 * a(m) = 5 * F_{4m+1} * F_{4m+3} * F_{4m+5}`. -/
def cassiniFourR2 (m : Nat) : Nat :=
  5 * fib (4 * m + 1) * fib (4 * m + 3) * fib (4 * m + 5)

/-- **Theorem 8**: Exact zero-axiom kernel verification of `2 * a(0..9) = 4 * R^2(S_{0..9})`
    for `a(0..9) = [25, 5525, 1762645, 567454025, 182717664805, 58834515345125,
    18944531187357625, 6100080207566323445, 1964206882303472492725, 632468516021498949728105]`
    (`OEIS-42210-8F85F5-1`, zero `decide`). -/
theorem cassiniTwoR2_first_ten_doubled :
    [cassiniFourR2 0, cassiniFourR2 1, cassiniFourR2 2, cassiniFourR2 3, cassiniFourR2 4,
     cassiniFourR2 5, cassiniFourR2 6, cassiniFourR2 7, cassiniFourR2 8, cassiniFourR2 9] =
    [2 * 25, 2 * 5525, 2 * 1762645, 2 * 567454025, 2 * 182717664805,
     2 * 58834515345125, 2 * 18944531187357625, 2 * 6100080207566323445,
     2 * 1964206882303472492725, 2 * 632468516021498949728105] := by
  have f0 : fib 0 = 0 := rfl
  have f1 : fib 1 = 1 := rfl
  have f2 : fib 2 = 1 := by change fib 1 + fib 0 = 1; rw [f1, f0]
  have f3 : fib 3 = 2 := by change fib 2 + fib 1 = 2; rw [f2, f1]
  have f4 : fib 4 = 3 := by change fib 3 + fib 2 = 3; rw [f3, f2]
  have f5 : fib 5 = 5 := by change fib 4 + fib 3 = 5; rw [f4, f3]
  have f6 : fib 6 = 8 := by change fib 5 + fib 4 = 8; rw [f5, f4]
  have f7 : fib 7 = 13 := by change fib 6 + fib 5 = 13; rw [f6, f5]
  have f8 : fib 8 = 21 := by change fib 7 + fib 6 = 21; rw [f7, f6]
  have f9 : fib 9 = 34 := by change fib 8 + fib 7 = 34; rw [f8, f7]
  have f10 : fib 10 = 55 := by change fib 9 + fib 8 = 55; rw [f9, f8]
  have f11 : fib 11 = 89 := by change fib 10 + fib 9 = 89; rw [f10, f9]
  have f12 : fib 12 = 144 := by change fib 11 + fib 10 = 144; rw [f11, f10]
  have f13 : fib 13 = 233 := by change fib 12 + fib 11 = 233; rw [f12, f11]
  have f14 : fib 14 = 377 := by change fib 13 + fib 12 = 377; rw [f13, f12]
  have f15 : fib 15 = 610 := by change fib 14 + fib 13 = 610; rw [f14, f13]
  have f16 : fib 16 = 987 := by change fib 15 + fib 14 = 987; rw [f15, f14]
  have f17 : fib 17 = 1597 := by change fib 16 + fib 15 = 1597; rw [f16, f15]
  have f18 : fib 18 = 2584 := by change fib 17 + fib 16 = 2584; rw [f17, f16]
  have f19 : fib 19 = 4181 := by change fib 18 + fib 17 = 4181; rw [f18, f17]
  have f20 : fib 20 = 6765 := by change fib 19 + fib 18 = 6765; rw [f19, f18]
  have f21 : fib 21 = 10946 := by change fib 20 + fib 19 = 10946; rw [f20, f19]
  have f22 : fib 22 = 17711 := by change fib 21 + fib 20 = 17711; rw [f21, f20]
  have f23 : fib 23 = 28657 := by change fib 22 + fib 21 = 28657; rw [f22, f21]
  have f24 : fib 24 = 46368 := by change fib 23 + fib 22 = 46368; rw [f23, f22]
  have f25 : fib 25 = 75025 := by change fib 24 + fib 23 = 75025; rw [f24, f23]
  have f26 : fib 26 = 121393 := by change fib 25 + fib 24 = 121393; rw [f25, f24]
  have f27 : fib 27 = 196418 := by change fib 26 + fib 25 = 196418; rw [f26, f25]
  have f28 : fib 28 = 317811 := by change fib 27 + fib 26 = 317811; rw [f27, f26]
  have f29 : fib 29 = 514229 := by change fib 28 + fib 27 = 514229; rw [f28, f27]
  have f30 : fib 30 = 832040 := by change fib 29 + fib 28 = 832040; rw [f29, f28]
  have f31 : fib 31 = 1346269 := by change fib 30 + fib 29 = 1346269; rw [f30, f29]
  have f32 : fib 32 = 2178309 := by change fib 31 + fib 30 = 2178309; rw [f31, f30]
  have f33 : fib 33 = 3524578 := by change fib 32 + fib 31 = 3524578; rw [f32, f31]
  have f34 : fib 34 = 5702887 := by change fib 33 + fib 32 = 5702887; rw [f33, f32]
  have f35 : fib 35 = 9227465 := by change fib 34 + fib 33 = 9227465; rw [f34, f33]
  have f36 : fib 36 = 14930352 := by change fib 35 + fib 34 = 14930352; rw [f35, f34]
  have f37 : fib 37 = 24157817 := by change fib 36 + fib 35 = 24157817; rw [f36, f35]
  have f38 : fib 38 = 39088169 := by change fib 37 + fib 36 = 39088169; rw [f37, f36]
  have f39 : fib 39 = 63245986 := by change fib 38 + fib 37 = 63245986; rw [f38, f37]
  have f40 : fib 40 = 102334155 := by change fib 39 + fib 38 = 102334155; rw [f39, f38]
  have f41 : fib 41 = 165580141 := by change fib 40 + fib 39 = 165580141; rw [f40, f39]
  unfold cassiniFourR2
  change [5 * fib 1 * fib 3 * fib 5, 5 * fib 5 * fib 7 * fib 9, 5 * fib 9 * fib 11 * fib 13, 5 * fib 13 * fib 15 * fib 17, 5 * fib 17 * fib 19 * fib 21, 5 * fib 21 * fib 23 * fib 25, 5 * fib 25 * fib 27 * fib 29, 5 * fib 29 * fib 31 * fib 33, 5 * fib 33 * fib 35 * fib 37, 5 * fib 37 * fib 39 * fib 41] = _
  rw [f1, f3, f5, f7, f9, f11, f13, f15, f17, f19, f21, f23, f25, f27, f29, f31, f33, f35, f37, f39, f41]

end Erdos827UniversalHyperbolaPureInit
